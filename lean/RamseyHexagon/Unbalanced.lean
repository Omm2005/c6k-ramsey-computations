import RamseyHexagon.Zigzag
import RamseyHexagon.UnbalancedCases

/-!
# Lemma 4.1: unbalanced colourings (Steps 1–3, Remark 4.2 and conclusion)

* `Unbalanced.step2`: Step 2 (Lemma 2.3, `RamseyHexagon.lemma_2_3` in `Zigzag.lean`, applied
  with `L = A₀` and `M = B₀`).
* `remark_4_2`: Steps 3–7, in the strengthened form of Remark 4.2.
* `lemma_4_1`: Step 1, then Step 2, then Remark 4.2.
-/

namespace RamseyHexagon

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Unbalanced

omit [Fintype V] in
/-- Step 3 for one vertex (Observation 2.1 applied to the blue hexagon `C`): if `z` lies on a blue hexagon whose vertices avoid `W`, `z` is not
the centre of a blue `C₆ᵏ`, and `|W| = 2k - 1`, then `z` has at least `k` red neighbours
in `W`. -/
private lemma red_of_hex {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {z x1 x2 x3 x4 x5 : V} {W Y : Finset V} (hno : ¬HasC6kAt Gᶜ k z)
    (hh : IsHex Gᶜ z x1 x2 x3 x4 x5) (hz : z ∈ Y) (h1 : x1 ∈ Y) (h2 : x2 ∈ Y)
    (h3 : x3 ∈ Y) (h4 : x4 ∈ Y) (h5 : x5 ∈ Y) (hWY : Disjoint W Y) (hW : W.card + 1 = 2 * k) :
    k ≤ (W.filter (G.Adj z)).card := by
  have hsum := card_filter_add_card_filter_not (s := W) (G.Adj z)
  set T := W.filter (fun y => ¬G.Adj z y) with hTdef
  have hT : ∀ y ∈ T, Gᶜ.Adj z y := by
    intro y hy
    rw [mem_filter] at hy
    rw [compl_adj]
    refine ⟨?_, hy.2⟩
    rintro rfl
    exact Finset.disjoint_left.mp hWY hy.1 hz
  have hlt := card_lt_of_not_hasC6kAt hno hh T hT
  have hsub : T ⊆ T \ {x1, x2, x3, x4, x5} := by
    intro y hy
    have hyW : y ∈ W := (mem_filter.mp hy).1
    have hyY : y ∉ Y := Finset.disjoint_left.mp hWY hyW
    rw [mem_sdiff]
    refine ⟨hy, ?_⟩
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> contradiction
  have := card_le_card hsub
  omega

/-- Step 2 of the proof of Lemma 4.1. Let `A₀ ⊆ N_R(v)` with `|A₀| = k + 3` and
`B₀ = V \ (A₀ ∪ {v})`. Since `|A₀| = k + 3 ≥ 7` and `|B₀| = k + 1 ≥ 5`, Lemma 2.3 applies with
`L = A₀` and `M = B₀`. It gives a red zigzag `a₁ b₁ a₂ b₂ a₃` — then `v a₁ b₁ a₂ b₂ a₃` is a good
hexagon, so by (eq:good) `v` is the centre of a red `C₆ᵏ` — or a blue hexagon
`a₁ b₁ a₂ b₂ a₃ b₃` with `aᵢ ∈ A₀` and `bᵢ ∈ B₀`.

This is the only place where Lemma 2.3 is used. -/
theorem step2 (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 4 ≤ k)
    (hV : Fintype.card V = 2 * k + 5) (v : V) (A₀ : Finset V)
    (hA₀ : ∀ a ∈ A₀, G.Adj v a) (hA₀card : A₀.card = k + 3) :
    HasC6kAt G k v ∨ ∃ a1 b1 a2 b2 a3 b3 : V, IsHex Gᶜ a1 b1 a2 b2 a3 b3 ∧
      a1 ∈ A₀ ∧ a2 ∈ A₀ ∧ a3 ∈ A₀ ∧
      b1 ∉ insert v A₀ ∧ b2 ∉ insert v A₀ ∧ b3 ∉ insert v A₀ := by
  have hvnA : v ∉ A₀ := fun hv' => G.loopless.irrefl v (hA₀ v hv')
  set B₀ : Finset V := (insert v A₀)ᶜ with hB₀
  have hB : B₀.card = k + 1 := by
    rw [hB₀, card_compl, card_insert_of_notMem hvnA, hV, hA₀card]; omega
  have hvB : v ∉ B₀ := by simp [hB₀]
  have hAB : Disjoint A₀ B₀ :=
    Finset.disjoint_left.mpr (fun a ha hb => by simp [hB₀, ha] at hb)
  have nAB : ∀ a ∈ A₀, ∀ b ∈ B₀, a ≠ b := fun a ha b hb e =>
    Finset.disjoint_left.mp hAB ha (e ▸ hb)
  have nvA : ∀ a ∈ A₀, v ≠ a := fun a ha e => hvnA (e ▸ ha)
  have nvB : ∀ b ∈ B₀, v ≠ b := fun b hb e => hvB (e ▸ hb)
  have hBm : ∀ b ∈ B₀, b ∉ insert v A₀ := fun b hb => by simpa [hB₀] using hb
  -- Lemma 2.3 with `L = A₀` (`|A₀| = k + 3 ≥ 7`) and `M = B₀` (`|B₀| = k + 1 ≥ 5`).
  rcases lemma_2_3 G.Adj A₀ B₀ (by omega) (by omega) with
    ⟨a1, ha1, b1, hb1, a2, ha2, b2, hb2, a3, ha3, h12, h13, h23, hb12, e1, e2', e3, e4'⟩ |
    ⟨x1, hx1, x2, hx2, x3, hx3, u1, hu1, u2, hu2, u3, hu3, n12, n13, n23, m12, m13, m23,
      g1, g2, g3, g4, g5, g6⟩
  · -- A red zigzag `a₁ b₁ a₂ b₂ a₃` closes a good red hexagon `v a₁ b₁ a₂ b₂ a₃ v`.
    left
    have e2 : G.Adj b1 a2 := e2'.symm
    have e4 : G.Adj b2 a3 := e4'.symm
    have hex : IsHex G v a1 b1 a2 b2 a3 :=
      IsHex.mk' (nvA a1 ha1) (nvB b1 hb1) (nvA a2 ha2) (nvB b2 hb2) (nvA a3 ha3)
        (nAB a1 ha1 b1 hb1) h12 (nAB a1 ha1 b2 hb2) h13
        (nAB a2 ha2 b1 hb1).symm hb12 (nAB a3 ha3 b1 hb1).symm
        (nAB a2 ha2 b2 hb2) h23 (nAB a3 ha3 b2 hb2).symm
        (hA₀ a1 ha1) e1 e2 e3 e4 (hA₀ a3 ha3).symm
    have hgood : (({a1, b1, a2, b2, a3} : Finset V) ∩ A₀).card ≤ 3 := by
      have hsub : ({a1, b1, a2, b2, a3} : Finset V) ∩ A₀ ⊆ {a1, a2, a3} := by
        intro y hy
        simp only [mem_inter, mem_insert, mem_singleton] at hy ⊢
        rcases hy with ⟨rfl | rfl | rfl | rfl | rfl, hy⟩
        · exact Or.inl rfl
        · exact absurd rfl (nAB _ hy _ hb1)
        · exact Or.inr (Or.inl rfl)
        · exact absurd rfl (nAB _ hy _ hb2)
        · exact Or.inr (Or.inr rfl)
      exact (card_le_card hsub).trans card_le_three
    exact hasC6kAt_of_good hA₀ hA₀card.ge hex hgood
  · -- A blue hexagon `C = x₁ u₂ x₃ u₁ x₂ u₃` with three vertices in each of `A₀` and `B₀`.
    right
    have f1 : ¬G.Adj x1 u2 := g1
    have f2 : ¬G.Adj u2 x3 := fun h => g2 h.symm
    have f3 : ¬G.Adj x3 u1 := g3
    have f4 : ¬G.Adj u1 x2 := fun h => g4 h.symm
    have f5 : ¬G.Adj x2 u3 := g5
    have f6 : ¬G.Adj u3 x1 := fun h => g6 h.symm
    refine ⟨x1, u2, x3, u1, x2, u3, ?_, hx1, hx3, hx2, hBm u2 hu2, hBm u1 hu1, hBm u3 hu3⟩
    exact IsHex.mk' (nAB x1 hx1 u2 hu2) n13 (nAB x1 hx1 u1 hu1) n12 (nAB x1 hx1 u3 hu3)
      (nAB x3 hx3 u2 hu2).symm m12.symm (nAB x2 hx2 u2 hu2).symm m23
      (nAB x3 hx3 u1 hu1) n23.symm (nAB x3 hx3 u3 hu3)
      (nAB x2 hx2 u1 hu1).symm m13 (nAB x2 hx2 u3 hu3)
      ((compl_adj _ _ _).mpr ⟨nAB x1 hx1 u2 hu2, f1⟩)
      ((compl_adj _ _ _).mpr ⟨(nAB x3 hx3 u2 hu2).symm, f2⟩)
      ((compl_adj _ _ _).mpr ⟨nAB x3 hx3 u1 hu1, f3⟩)
      ((compl_adj _ _ _).mpr ⟨(nAB x2 hx2 u1 hu1).symm, f4⟩)
      ((compl_adj _ _ _).mpr ⟨nAB x2 hx2 u3 hu3, f5⟩)
      ((compl_adj _ _ _).mpr ⟨(nAB x1 hx1 u3 hu3).symm, f6⟩)

end Unbalanced

open Unbalanced in
/-- Remark 4.2 (Steps 3–7 of the proof of Lemma 4.1). Let `v` have red degree at least
`k + 3`, witnessed by `A₀ ⊆ N_R(v)` with `|A₀| = k + 3`, and let `C = a₁ b₁ a₂ b₂ a₃ b₃` be the
blue hexagon of Step 2 (`aᵢ ∈ A₀`, `bᵢ ∈ B₀ = V \ (A₀ ∪ {v})`). Then some vertex of `C` is the
centre of a blue `C₆ᵏ`, or `v` is the centre of a red `C₆ᵏ`.

Assuming neither, Step 3 gives the red degrees into `D ∪ {v}`, and `Core.core_false`
(Steps 4–7, Claims 1–3, cases `σ = 0, …, 3`) derives a contradiction. -/
theorem remark_4_2 (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 4 ≤ k)
    (hV : Fintype.card V = 2 * k + 5) (v : V) (A₀ : Finset V)
    (hA₀ : ∀ a ∈ A₀, G.Adj v a) (hA₀card : A₀.card = k + 3)
    {a1 b1 a2 b2 a3 b3 : V} (hC : IsHex Gᶜ a1 b1 a2 b2 a3 b3)
    (ha1 : a1 ∈ A₀) (ha2 : a2 ∈ A₀) (ha3 : a3 ∈ A₀)
    (hb1 : b1 ∉ insert v A₀) (hb2 : b2 ∉ insert v A₀) (hb3 : b3 ∉ insert v A₀) :
    HasC6kAt G k v ∨ ∃ z ∈ ({a1, b1, a2, b2, a3, b3} : Finset V), HasC6kAt Gᶜ k z := by
  by_contra hcon
  rw [not_or, not_exists] at hcon
  obtain ⟨hred, hblue'⟩ := hcon
  have hblue : ∀ z ∈ ({a1, b1, a2, b2, a3, b3} : Finset V), ¬HasC6kAt Gᶜ k z :=
    fun z hz hz' => hblue' z ⟨hz, hz'⟩
  obtain ⟨_, h12, _, h13, _, _, hb12, _, hb13, _, h23, _, _, hb23, _⟩ := hC.ne
  have hvnA : v ∉ A₀ := fun hv' => G.loopless.irrefl v (hA₀ v hv')
  set B₀ : Finset V := (insert v A₀)ᶜ with hB₀
  have hB : B₀.card = k + 1 := by
    rw [hB₀, card_compl, card_insert_of_notMem hvnA, hV, hA₀card]; omega
  have hvB : v ∉ B₀ := by simp [hB₀]
  have hAB : Disjoint A₀ B₀ :=
    Finset.disjoint_left.mpr (fun a ha hb => by simp [hB₀, ha] at hb)
  have hb1' : b1 ∈ B₀ := mem_compl.mpr hb1
  have hb2' : b2 ∈ B₀ := mem_compl.mpr hb2
  have hb3' : b3 ∈ B₀ := mem_compl.mpr hb3
  -- Step 2: `X = V(C) ∩ A₀`, `U = V(C) ∩ B₀`, `α = A₀ \ X`, `β = B₀ \ U`.
  have hX : ({a1, a2, a3} : Finset V) ⊆ A₀ := by
    simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨ha1, ha2, ha3⟩
  have hU : ({b1, b2, b3} : Finset V) ⊆ B₀ := by
    simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨hb1', hb2', hb3'⟩
  have cardX : ({a1, a2, a3} : Finset V).card = 3 :=
    card_eq_three.mpr ⟨a1, a2, a3, h12, h13, h23, rfl⟩
  have cardU : ({b1, b2, b3} : Finset V).card = 3 :=
    card_eq_three.mpr ⟨b1, b2, b3, hb12, hb13, hb23, rfl⟩
  have cardα : (A₀ \ {a1, a2, a3}).card = k := by
    rw [card_sdiff_of_subset hX, cardX, hA₀card]; omega
  have cardβ : (B₀ \ {b1, b2, b3}).card + 2 = k := by
    rw [card_sdiff_of_subset hU, cardU, hB]; omega
  have vX : v ∉ ({a1, a2, a3} : Finset V) := fun h' => hvnA (hX h')
  have vU : v ∉ ({b1, b2, b3} : Finset V) := fun h' => hvB (hU h')
  have vα : v ∉ A₀ \ {a1, a2, a3} := fun h' => hvnA (sdiff_subset h')
  have vβ : v ∉ B₀ \ {b1, b2, b3} := fun h' => hvB (sdiff_subset h')
  have dXU : Disjoint ({a1, a2, a3} : Finset V) {b1, b2, b3} := hAB.mono hX hU
  have dXα : Disjoint ({a1, a2, a3} : Finset V) (A₀ \ {a1, a2, a3}) := disjoint_sdiff
  have dXβ : Disjoint ({a1, a2, a3} : Finset V) (B₀ \ {b1, b2, b3}) :=
    hAB.mono hX sdiff_subset
  have dUα : Disjoint ({b1, b2, b3} : Finset V) (A₀ \ {a1, a2, a3}) :=
    (hAB.mono sdiff_subset hU).symm
  have dUβ : Disjoint ({b1, b2, b3} : Finset V) (B₀ \ {b1, b2, b3}) := disjoint_sdiff
  have dαβ : Disjoint (A₀ \ {a1, a2, a3}) (B₀ \ {b1, b2, b3}) :=
    hAB.mono sdiff_subset sdiff_subset
  have hXα : ({a1, a2, a3} : Finset V) ∪ (A₀ \ {a1, a2, a3}) = A₀ :=
    union_sdiff_of_subset hX
  have vA : ∀ a ∈ ({a1, a2, a3} : Finset V) ∪ (A₀ \ {a1, a2, a3}), G.Adj v a := by
    rw [hXα]; exact hA₀
  -- Step 3: every vertex of `C` has at least `k` red neighbours in `D ∪ {v}`.
  have hW : (insert v ((A₀ \ {a1, a2, a3}) ∪ (B₀ \ {b1, b2, b3}))).card + 1 = 2 * k := by
    rw [card_insert_of_notMem (by simp only [mem_union, not_or]; exact ⟨vα, vβ⟩),
      card_union_of_disjoint dαβ, cardα]
    omega
  have hWY : Disjoint (insert v ((A₀ \ {a1, a2, a3}) ∪ (B₀ \ {b1, b2, b3})))
      (({a1, a2, a3} : Finset V) ∪ {b1, b2, b3}) := by
    rw [disjoint_insert_left, disjoint_union_left, disjoint_union_right,
      disjoint_union_right]
    refine ⟨?_, ⟨dXα.symm, dUα.symm⟩, ⟨dXβ.symm, dUβ.symm⟩⟩
    simp only [mem_union, not_or]; exact ⟨vX, vU⟩
  have red : ∀ z ∈ ({a1, a2, a3} : Finset V) ∪ {b1, b2, b3},
      k ≤ ((insert v ((A₀ \ {a1, a2, a3}) ∪ (B₀ \ {b1, b2, b3}))).filter
        (G.Adj z)).card := by
    intro z hz
    simp only [mem_union, mem_insert, mem_singleton] at hz
    rcases hz with (rfl | rfl | rfl) | (rfl | rfl | rfl)
    · exact red_of_hex (hblue _ (by simp)) hC (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) hWY hW
    · exact red_of_hex (hblue _ (by simp)) hC.rotate.rotate (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) hWY hW
    · exact red_of_hex (hblue _ (by simp)) hC.rotate.rotate.rotate.rotate (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) hWY hW
    · exact red_of_hex (hblue _ (by simp)) hC.rotate (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) hWY hW
    · exact red_of_hex (hblue _ (by simp)) hC.rotate.rotate.rotate (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) hWY hW
    · exact red_of_hex (hblue _ (by simp)) hC.rotate.rotate.rotate.rotate.rotate (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp) hWY hW
  -- Steps 4–7.
  have hcore : Core G k v {a1, a2, a3} {b1, b2, b3} (A₀ \ {a1, a2, a3})
      (B₀ \ {b1, b2, b3}) :=
    { hk := hk, cardX := cardX, cardU := cardU, cardα := cardα, cardβ := cardβ,
      vX := vX, vU := vU, vα := vα, vβ := vβ, dXU := dXU, dXα := dXα, dXβ := dXβ,
      dUα := dUα, dUβ := dUβ, dαβ := dαβ, vA := vA, red := red
      noGood := fun y1 y2 y3 y4 y5 hy hc =>
        hred (hasC6kAt_of_good vA (by rw [hXα, hA₀card]) hy hc) }
  exact hcore.core_false hred

open Unbalanced in
/-- Lemma 4.1 (red case). Let `k ≥ 4`. If some vertex `v` of a colouring of `K_{2k+5}` has at
least `k + 3` red neighbours, then the colouring contains a monochromatic copy of `C₆ᵏ`.

Proof: Step 1 (choose `A₀ ⊆ N_R(v)` with `|A₀| = k + 3`), Step 2 (`Unbalanced.step2`), and
Steps 3–7 in the form of Remark 4.2 (`remark_4_2`). -/
theorem lemma_4_1 (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 4 ≤ k)
    (hV : Fintype.card V = 2 * k + 5) (v : V) (hv : k + 3 ≤ G.degree v) :
    ∃ x, HasC6kAt G k x ∨ HasC6kAt Gᶜ k x := by
  -- Step 1: `A₀ ⊆ N_R(v)` with `|A₀| = k + 3`.
  obtain ⟨A₀, hA₀N, hA₀⟩ := exists_subset_card_eq (s := G.neighborFinset v) (n := k + 3)
    (by rw [card_neighborFinset_eq_degree]; exact hv)
  have hvA : ∀ a ∈ A₀, G.Adj v a := fun a ha => (mem_neighborFinset _ _ _).mp (hA₀N ha)
  -- Step 2: a good hexagon or the blue hexagon `C`.
  rcases step2 G k hk hV v A₀ hvA hA₀ with hred |
    ⟨a1, b1, a2, b2, a3, b3, hC, ha1, ha2, ha3, hb1, hb2, hb3⟩
  · exact ⟨v, Or.inl hred⟩
  -- Steps 3–7: Remark 4.2.
  rcases remark_4_2 G k hk hV v A₀ hvA hA₀ hC ha1 ha2 ha3 hb1 hb2 hb3 with hred | ⟨z, -, hz⟩
  · exact ⟨v, Or.inl hred⟩
  · exact ⟨z, Or.inr hz⟩

end RamseyHexagon
