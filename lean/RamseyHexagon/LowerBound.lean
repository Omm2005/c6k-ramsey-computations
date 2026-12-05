import RamseyHexagon.Defs
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Interval.Finset.Nat

/-!
# Lemma 2.5: the lower bound `R(C₆ᵏ) ≥ 2k + 5`

Split the vertex set of `K_{2k+4}` into two sets of size `k + 2`, colour the edges inside each
set red and the edges between the sets blue. Neither colour contains a copy of `C₆ᵏ`.
-/

namespace RamseyHexagon

open SimpleGraph

namespace LowerBoundAux

/-- The red graph: two vertices are joined iff they lie on the same side, where the sides are
`{i < k + 2}` and `{i ≥ k + 2}`. -/
private def redG (k : ℕ) : SimpleGraph (Fin (2 * k + 4)) where
  Adj i j := i ≠ j ∧ (i.val < k + 2 ↔ j.val < k + 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem red_side {k : ℕ} {i j : Fin (2 * k + 4)} (h : (redG k).Adj i j) :
    (i.val < k + 2 ↔ j.val < k + 2) := h.2

theorem blue_side {k : ℕ} {i j : Fin (2 * k + 4)} (h : (redG k)ᶜ.Adj i j) :
    (i.val < k + 2 ↔ ¬j.val < k + 2) := by
  rw [compl_adj] at h
  have : ¬(i.val < k + 2 ↔ j.val < k + 2) := fun hs => h.2 ⟨h.1, hs⟩
  tauto

/-- Each side has at most `k + 2` vertices: an injective map from `A` into one side forces
`#A ≤ k + 2`. -/
theorem card_le_of_side {α : Type*} {k : ℕ} (A : Finset α) (g : α → Fin (2 * k + 4))
    (hg : Set.InjOn g A) (P : Prop) (hP : ∀ a ∈ A, ((g a).val < k + 2 ↔ P)) :
    A.card ≤ k + 2 := by
  have hinj : Set.InjOn (fun a => (g a).val) A := fun a ha b hb hab =>
    hg ha hb (Fin.ext hab)
  by_cases hp : P
  · have := Finset.card_le_card_of_injOn (fun a => (g a).val) (t := Finset.range (k + 2))
      (fun a ha => by simpa using (hP a ha).2 hp) hinj
    simpa using this
  · have := Finset.card_le_card_of_injOn (fun a => (g a).val)
      (t := Finset.Ico (k + 2) (2 * k + 4))
      (fun a ha => by
        have h1 := (g a).isLt
        have h2 : ¬(g a).val < k + 2 := fun h => hp ((hP a ha).1 h)
        simp only [Finset.coe_Ico, Set.mem_Ico]
        omega) hinj
    simp only [Nat.card_Ico] at this
    omega

theorem c_adj {k : ℕ} {i j : Fin 6} (h : (cycleGraph 6).Adj i j) :
    (C6k k).Adj (.inl i) (.inl j) := h

theorem c01 {k : ℕ} : (C6k k).Adj (.inl 0) (.inl 1) := c_adj (by rw [cycleGraph_adj]; decide)
theorem c12 {k : ℕ} : (C6k k).Adj (.inl 1) (.inl 2) := c_adj (by rw [cycleGraph_adj]; decide)
theorem c23 {k : ℕ} : (C6k k).Adj (.inl 2) (.inl 3) := c_adj (by rw [cycleGraph_adj]; decide)
theorem c05 {k : ℕ} : (C6k k).Adj (.inl 0) (.inl 5) := c_adj (by rw [cycleGraph_adj]; decide)
theorem c54 {k : ℕ} : (C6k k).Adj (.inl 5) (.inl 4) := c_adj (by rw [cycleGraph_adj]; decide)
theorem c0r {k : ℕ} (j : Fin k) : (C6k k).Adj (.inl 0) (.inr j) := rfl

/-- No red copy: red edges preserve the side, and every vertex of `C₆ᵏ` is joined to the
centre by a path, so all `k + 6` vertices land in one side of size `k + 2`. -/
theorem no_red (k : ℕ) : ¬C6k k ⊑ redG k := by
  rintro ⟨f⟩
  have hs : ∀ {a b}, (C6k k).Adj a b → ((f a).val < k + 2 ↔ (f b).val < k + 2) :=
    fun h => red_side (f.toHom.map_adj h)
  have key : ∀ a ∈ (Finset.univ : Finset (Fin 6 ⊕ Fin k)),
      ((f a).val < k + 2 ↔ (f (.inl 0)).val < k + 2) := by
    rintro (i | j) -
    · fin_cases i
      · exact Iff.rfl
      · exact (hs c01).symm
      · exact ((hs c01).trans (hs c12)).symm
      · exact ((hs c01).trans ((hs c12).trans (hs c23))).symm
      · exact ((hs c05).trans (hs c54)).symm
      · exact (hs c05).symm
    · exact (hs (c0r j)).symm
  have := card_le_of_side Finset.univ f (f.injective.injOn) _ key
  simp at this
  omega

/-- No blue copy: blue edges switch sides, so `f(inl 1)`, `f(inl 3)`, `f(inl 5)` and the `k`
leaves all lie on the side opposite to the centre: `k + 3` vertices in a side of size `k + 2`. -/
theorem no_blue (k : ℕ) : ¬C6k k ⊑ (redG k)ᶜ := by
  rintro ⟨f⟩
  have hs : ∀ {a b}, (C6k k).Adj a b → ((f a).val < k + 2 ↔ ¬(f b).val < k + 2) :=
    fun h => blue_side (f.toHom.map_adj h)
  let A : Finset (Fin 6 ⊕ Fin k) := ({1, 3, 5} : Finset (Fin 6)).disjSum Finset.univ
  have key : ∀ a ∈ A, ((f a).val < k + 2 ↔ ¬(f (.inl 0)).val < k + 2) := by
    intro a ha
    simp only [A, Finset.mem_disjSum, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_univ, true_and] at ha
    rcases ha with ⟨i, hi, rfl⟩ | ⟨j, rfl⟩
    · rcases hi with rfl | rfl | rfl
      · have := hs c01; tauto
      · have h1 := hs c01; have h2 := hs c12; have h3 := hs c23; tauto
      · have := hs c05; tauto
    · have := hs (c0r j); tauto
  have := card_le_of_side A f (f.injective.injOn) _ key
  simp only [A, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin] at this
  rw [Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
    Finset.card_singleton] at this
  omega

end LowerBoundAux

/-- Lemma 2.5 ([Low–Kapbasov, Theorem 3.6]): some red/blue colouring of `K_{2k+4}` has no
monochromatic copy of `C₆ᵏ`. -/
theorem lemma_2_5 (k : ℕ) : ¬RamseyProp (C6k k) (2 * k + 4) := by
  intro h
  rcases h (LowerBoundAux.redG k) with h | h
  · exact LowerBoundAux.no_red k h
  · exact LowerBoundAux.no_blue k h

end RamseyHexagon
