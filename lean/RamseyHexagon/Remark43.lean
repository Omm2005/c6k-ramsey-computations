import RamseyHexagon.Copy
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Remark 4.3 (the range of `k`)

Two facts from the paper about the range of `k`:

* After Lemma 3.1: "By the handshake lemma such colourings exist only for even `k`."
  A colouring of `K_{2k+5}` is *balanced* if every vertex has red degree `k + 2`; a
  `(k+2)`-regular graph on `2k+5` vertices has degree sum `(2k+5)(k+2)`, which is even only
  when `k` is even (`even_of_balanced`).
* Remark 4.3 (`rem:range`): Lemma 4.1 is false for `k = 2`. With red graph `K₇ ∪ K₂` on nine
  vertices, a vertex of `K₇` has red degree `6 ≥ k + 3`, yet there is neither a red nor a blue
  `C₆²` (`lemma_4_1_false_k2`).
-/

namespace RamseyHexagon

open SimpleGraph Finset

/-- Balanced colourings of K_{2k+5} exist only for even k (handshake lemma).

Paper, sentence after Lemma 3.1: "By the handshake lemma such colourings exist only for even
`k`"; and Remark 4.3: "For odd `k` no colouring of `K_{2k+5}` is balanced, since a
`(k+2)`-regular graph on `2k+5` vertices would have an odd degree sum." -/
theorem even_of_balanced {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hV : Fintype.card V = 2 * k + 5)
    (hbal : ∀ x, G.degree x = k + 2) : Even k := by
  have h := G.sum_degrees_eq_twice_card_edges
  simp only [hbal, Finset.sum_const, Finset.card_univ, hV, smul_eq_mul] at h
  have h2 : Even ((2 * k + 5) * (k + 2)) := ⟨#G.edgeFinset, by omega⟩
  rw [Nat.even_mul] at h2
  rcases h2 with h2 | h2
  · exact absurd h2 (by rw [Nat.not_even_iff_odd]; exact ⟨k + 2, by ring⟩)
  · rwa [Nat.even_add, iff_true_intro (even_two : Even 2), iff_true] at h2

namespace Remark43Aux

/-- The side of a vertex of `Fin 9`: the `K₇` part `{0, …, 6}` or the `K₂` part `{7, 8}`. -/
abbrev side (i : Fin 9) : Prop := i.val < 7

/-- The red graph `K₇ ∪ K₂` on `Fin 9`: two distinct vertices are red-adjacent iff they lie on
the same side. -/
def redGraph : SimpleGraph (Fin 9) where
  Adj i j := i ≠ j ∧ (side i ↔ side j)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel redGraph.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (i.val < 7 ↔ j.val < 7)))

theorem redGraph_degree_zero : 2 + 3 ≤ redGraph.degree 0 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  decide

/-- The cycle edges `inl i — inl (i + 1)` of `C₆²`. -/
theorem cyc_adj (i : Fin 6) : (C6k 2).Adj (.inl i) (.inl (i + 1)) := by
  change (cycleGraph 6).Adj i (i + 1)
  rw [cycleGraph_adj]
  fin_cases i <;> decide

/-- The pendant edges `inl 0 — inr j` of `C₆²`. -/
theorem leaf_adj (j : Fin 2) : (C6k 2).Adj (.inl 0) (.inr j) := rfl

/-- No red `C₆²`: it is connected, so it would need `8` vertices on one side, but the sides
have `7` and `2` vertices. -/
theorem not_red : ¬(C6k 2 ⊑ redGraph) := by
  rw [isContained_iff_exists_le_comap]
  rintro ⟨f, hf⟩
  have hadj : ∀ a b, (C6k 2).Adj a b → (side (f a) ↔ side (f b)) := fun a b h => (hf h).2
  have c : ∀ i : Fin 6, (side (f (.inl i)) ↔ side (f (.inl (i + 1)))) :=
    fun i => hadj _ _ (cyc_adj i)
  have hall : ∀ x, (side (f x) ↔ side (f (.inl 0))) := by
    have c0 := c 0; have c1 := c 1; have c2 := c 2; have c3 := c 3; have c4 := c 4
    simp only [Fin.isValue, Fin.reduceAdd] at c0 c1 c2 c3 c4
    rintro (i | j)
    · fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
        tauto
    · exact (hadj _ _ (leaf_adj j)).symm
  let t : Finset (Fin 9) := univ.filter (fun y => (side y ↔ side (f (.inl 0))))
  have hsub : ∀ x ∈ (univ : Finset (Fin 6 ⊕ Fin 2)), f x ∈ t := fun x _ => by
    simp only [t, mem_filter, mem_univ, true_and]
    exact hall x
  have hcard := Finset.card_le_card_of_injOn f hsub f.injective.injOn
  have ht : #t ≤ 7 := by
    simp only [t]
    by_cases h : (f (.inl 0)).val < 7 <;> simp only [h, iff_true, iff_false] <;> decide
  simp only [card_univ, Fintype.card_sum, Fintype.card_fin] at hcard
  omega

/-- No blue `C₆²`: blue edges join opposite sides, so the hexagon alternates sides and three of
its vertices land in the `2`-vertex side `{7, 8}`. -/
theorem not_blue : ¬(C6k 2 ⊑ redGraphᶜ) := by
  rw [isContained_iff_exists_le_comap]
  rintro ⟨f, hf⟩
  have hadj : ∀ a b, (C6k 2).Adj a b → ¬(side (f a) ↔ side (f b)) := fun a b h h' =>
    (compl_adj _ _ _).1 (hf h) |>.2 ⟨(compl_adj _ _ _).1 (hf h) |>.1, h'⟩
  have c : ∀ i : Fin 6, ¬(side (f (.inl i)) ↔ side (f (.inl (i + 1)))) :=
    fun i => hadj _ _ (cyc_adj i)
  have c0 := c 0; have c1 := c 1; have c2 := c 2; have c3 := c 3; have c4 := c 4
  simp only [Fin.isValue, Fin.reduceAdd] at c0 c1 c2 c3 c4
  have hne : ∀ i j : Fin 6, i ≠ j → (f (.inl i)).val ≠ (f (.inl j)).val := fun i j hij h =>
    hij (Sum.inl_injective (f.injective (Fin.ext h)))
  have h02 := hne 0 2 (by decide); have h04 := hne 0 4 (by decide)
  have h24 := hne 2 4 (by decide); have h13 := hne 1 3 (by decide)
  have h15 := hne 1 5 (by decide); have h35 := hne 3 5 (by decide)
  have b0 := (f (.inl 0)).isLt; have b1 := (f (.inl 1)).isLt; have b2 := (f (.inl 2)).isLt
  have b3 := (f (.inl 3)).isLt; have b4 := (f (.inl 4)).isLt; have b5 := (f (.inl 5)).isLt
  simp only [side] at c0 c1 c2 c3 c4
  by_cases h : (f (.inl 0)).val < 7
  · have : ¬(f (.inl 1)).val < 7 := by tauto
    have : ¬(f (.inl 3)).val < 7 := by tauto
    have : ¬(f (.inl 5)).val < 7 := by tauto
    omega
  · have : ¬(f (.inl 2)).val < 7 := by tauto
    have : ¬(f (.inl 4)).val < 7 := by tauto
    omega

end Remark43Aux

open Remark43Aux in
/-- Remark 4.3: Lemma 4.1 is false for k = 2. Red graph K₇ ∪ K₂ on nine vertices: a vertex of K₇
has red degree 6 ≥ k + 3 = 5, yet there is no red C₆² (it would need 8 vertices in one red
component) and no blue C₆² (the blue graph K_{7,2} has no hexagon).

Paper, Remark 4.3 (`rem:range`): "The lemma is false for `k=2`. Take the red graph `K_7 ∪ K_2`
on nine vertices and colour every other edge blue. Each vertex of `K_7` has red degree
`6 ≥ k+3`. Yet there is no red `C_6^2`, since it would need `8` vertices in one red component.
There is no blue `C_6^2` either, because the blue graph `K_{7,2}` has no hexagon." -/
theorem lemma_4_1_false_k2 :
    ∃ G : SimpleGraph (Fin 9), ∃ _ : DecidableRel G.Adj, ∃ v : Fin 9, 2 + 3 ≤ G.degree v ∧
      ¬(C6k 2 ⊑ G) ∧ ¬(C6k 2 ⊑ Gᶜ) :=
  ⟨redGraph, inferInstance, 0, redGraph_degree_zero, not_red, not_blue⟩

end RamseyHexagon
