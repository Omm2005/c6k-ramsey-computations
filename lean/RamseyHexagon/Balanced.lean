import RamseyHexagon.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Push

/-!
# Lemma 3.1: balanced colourings

A colouring of `K_{2k+5}` is *balanced* if every vertex has exactly `k + 2` red (and hence
`k + 2` blue) neighbours. Here the colouring is given by its red graph `G` on a vertex type of
size `2k + 5`; the blue graph is `Gᶜ`.

The proof follows the paper. The colour symmetry ("exchanging the colours") is handled by
proving every auxiliary statement for an arbitrary graph `H` whose degrees and co-degrees are
all `d`, and applying it to both `H` and `Hᶜ` (using `Hᶜᶜ = H`). To keep these applications
free of `Decidable` instance mismatches, neighbourhoods and counts are wrapped in the
instance-free definitions `nA` and `cnt`.
-/

namespace RamseyHexagon

open SimpleGraph Finset

namespace Balanced

section Aux

variable {V : Type*} [Fintype V]

open Classical in
/-- The neighbourhood of `v` in `H`, as a finset (instance-free). -/
private noncomputable def nA (H : SimpleGraph V) (v : V) : Finset V :=
  univ.filter (H.Adj v)

open Classical in
/-- The number of `H`-neighbours of `y` inside `S` (instance-free). -/
private noncomputable def cnt (H : SimpleGraph V) (S : Finset V) (y : V) : ℕ :=
  #(S.filter (H.Adj y))

private theorem mem_nA {H : SimpleGraph V} {v y : V} : y ∈ nA H v ↔ H.Adj v y := by
  simp [nA]

/-- Assumption (2) of the paper for the colour `H`: there is no `H`-path `a x y z e` with
`a ≠ e` in `N_H(v)` and `x, y, z` in `N_{Hᶜ}(v)`. -/
private def NoPath (H : SimpleGraph V) (v : V) : Prop :=
  ∀ a x y z e, H.Adj v a → H.Adj v e → a ≠ e → Hᶜ.Adj v x → Hᶜ.Adj v y → Hᶜ.Adj v z →
    x ≠ z → H.Adj a x → H.Adj x y → H.Adj y z → H.Adj z e → False

open Classical in
/-- A path as in (2) gives a copy of `C₆ᵏ` centred at `v`. -/
private theorem noPath_of_not {H : SimpleGraph V} {k : ℕ} {v : V} (hdeg : #(nA H v) = k + 2)
    (hno : ¬HasC6kAt H k v) : NoPath H v := by
  intro a x y z e hva hve hae hvx hvy hvz hxz hax hxy hyz hze
  rw [compl_adj] at hvx hvy hvz
  apply hno
  have hne : ∀ {p q : V}, H.Adj v p → ¬H.Adj v q → p ≠ q := fun hp hq h => hq (h ▸ hp)
  have hex : IsHex H v a x y z e := IsHex.mk' hva.ne hvx.1 hvy.1 hvz.1 hve.ne
    (hne hva hvx.2) (hne hva hvy.2) (hne hva hvz.2) hae hxy.ne hxz (hne hve hvx.2).symm
    hyz.ne (hne hve hvy.2).symm hze.ne hva hax hxy hyz hze hve.symm
  refine hasC6kAt_of_hex hex (nA H v) (fun w hw => mem_nA.1 hw) ?_
  have h1 := card_sdiff_add_card_inter (nA H v) ({a, x, y, z, e} : Finset V)
  have h2 : nA H v ∩ ({a, x, y, z, e} : Finset V) ⊆ {a, e} := by
    intro w hw
    simp only [mem_inter, mem_insert, mem_singleton, mem_nA] at hw ⊢
    obtain ⟨hw1, rfl | rfl | rfl | rfl | rfl⟩ := hw
    · exact Or.inl rfl
    · exact absurd hw1 hvx.2
    · exact absurd hw1 hvy.2
    · exact absurd hw1 hvz.2
    · exact Or.inr rfl
  have h3 := (card_le_card h2).trans (card_le_two (a := a) (b := e))
  omega

open Classical in
/-- Equation (3): a blue neighbour `y` of `v` has all its `d` red neighbours in `A ∪ B`. -/
private theorem eq3 {H : SimpleGraph V} {d : ℕ} (hdeg : ∀ x, #(nA H x) = d) {v y : V}
    (hy : Hᶜ.Adj v y) : cnt H (nA H v) y + cnt H (nA Hᶜ v) y = d := by
  rw [← hdeg y]
  unfold cnt
  rw [← card_union_of_disjoint]
  · congr 1
    ext w
    simp only [mem_union, mem_filter, mem_nA, compl_adj]
    constructor
    · rintro (h | h) <;> exact h.2
    · intro h
      by_cases hvw : H.Adj v w
      · exact Or.inl ⟨hvw, h⟩
      · refine Or.inr ⟨⟨?_, hvw⟩, h⟩
        intro hvw'
        subst hvw'
        exact ((compl_adj _ _ _).1 hy).2 h.symm
  · rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [mem_filter, mem_nA, compl_adj] at hw hw'
    exact hw'.1.2 hw.1

open Classical in
/-- A vertex outside `S` is red or blue to each vertex of `S`. -/
private theorem cnt_add_cnt_compl (H : SimpleGraph V) {S : Finset V} {a : V} (ha : a ∉ S) :
    cnt H S a + cnt Hᶜ S a = #S := by
  unfold cnt
  rw [← card_union_of_disjoint]
  · congr 1
    ext w
    simp only [mem_union, mem_filter, compl_adj]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h
      by_cases haw : H.Adj a w
      · exact Or.inl ⟨h, haw⟩
      · refine Or.inr ⟨h, ?_, haw⟩
        intro haw'
        subst haw'
        exact ha h
  · rw [Finset.disjoint_left]
    intro w hw hw'
    simp only [mem_filter, compl_adj] at hw hw'
    exact hw'.2.2 hw.2

omit [Fintype V] in
open Classical in
private theorem cnt_le_erase (H : SimpleGraph V) (S : Finset V) (y : V) :
    cnt H S y ≤ #(S.erase y) := by
  unfold cnt
  apply card_le_card
  intro w hw
  rw [mem_filter] at hw
  exact mem_erase.2 ⟨hw.2.ne', hw.1⟩

omit [Fintype V] in
open Classical in
private theorem cnt_le_erase_erase (H : SimpleGraph V) (S : Finset V) {y x : V}
    (hx : ¬H.Adj y x) : cnt H S y ≤ #((S.erase y).erase x) := by
  unfold cnt
  apply card_le_card
  intro w hw
  rw [mem_filter] at hw
  refine mem_erase.2 ⟨?_, mem_erase.2 ⟨hw.2.ne', hw.1⟩⟩
  intro hwx
  subst hwx
  exact hx hw.2

omit [Fintype V] in
open Classical in
private theorem cnt_eq_of_complete {H : SimpleGraph V} {S : Finset V} {y : V}
    (hS : ∀ x ∈ S, x ≠ y → H.Adj y x) : cnt H S y = #(S.erase y) := by
  unfold cnt
  congr 1
  ext w
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2.ne', h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, hS w h2 h1⟩

open Classical in
/-- A non-full vertex of `B` has at least two red neighbours in `A`. -/
private theorem two_le_of_not_adj {H : SimpleGraph V} {d : ℕ} (hdeg : ∀ x, #(nA H x) = d)
    {v : V} (hB : #(nA Hᶜ v) = d) {x x' : V} (hx : x ∈ nA Hᶜ v) (hx' : x' ∈ nA Hᶜ v)
    (hne : x' ≠ x) (hna : ¬H.Adj x x') : 2 ≤ cnt H (nA H v) x := by
  have h1 := eq3 hdeg (mem_nA.1 hx)
  have h2 := cnt_le_erase_erase H (nA Hᶜ v) hna
  have h3 := card_erase_add_one hx
  have h4 := card_erase_add_one (mem_erase.2 ⟨hne, hx'⟩)
  omega

open Classical in
/-- No red path `x y z` inside `B` whose ends each have two red neighbours in `A`. -/
private theorem no_path_in_B {H : SimpleGraph V} {v : V} (hnp : NoPath H v) {x y z : V}
    (hx : x ∈ nA Hᶜ v) (hy : y ∈ nA Hᶜ v) (hz : z ∈ nA Hᶜ v) (hxy : H.Adj x y)
    (hyz : H.Adj y z) (hxz : x ≠ z) (h2x : 2 ≤ cnt H (nA H v) x)
    (h2z : 2 ≤ cnt H (nA H v) z) : False := by
  unfold cnt at h2x h2z
  obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < #((nA H v).filter (H.Adj x)))
  obtain ⟨e, he, hea⟩ := exists_mem_ne (by omega : 1 < #((nA H v).filter (H.Adj z))) a
  rw [mem_filter] at ha he
  exact hnp a x y z e (mem_nA.1 ha.1) (mem_nA.1 he.1) hea.symm (mem_nA.1 hx) (mem_nA.1 hy)
    (mem_nA.1 hz) hxz ha.2.symm hxy hyz he.2

open Classical in
/-- Claim 1: the red graph on `B` is complete or a matching. -/
private theorem claim1 {H : SimpleGraph V} {d : ℕ} (hdeg : ∀ x, #(nA H x) = d) {v : V}
    (hB : #(nA Hᶜ v) = d) (hnp : NoPath H v) :
    (∀ x ∈ nA Hᶜ v, ∀ z ∈ nA Hᶜ v, x ≠ z → H.Adj x z) ∨
      (∀ y ∈ nA Hᶜ v, cnt H (nA Hᶜ v) y ≤ 1) := by
  by_cases hfull : ∃ y ∈ nA Hᶜ v, ∀ x ∈ nA Hᶜ v, x ≠ y → H.Adj y x
  · obtain ⟨y, hy, hfy⟩ := hfull
    left
    intro x hx z hz hxz
    by_contra hadj
    have h2x := two_le_of_not_adj hdeg hB hx hz hxz.symm hadj
    have h2z := two_le_of_not_adj hdeg hB hz hx hxz (fun h => hadj h.symm)
    have hxy : x ≠ y := by
      intro h
      subst h
      exact hadj (hfy z hz hxz.symm)
    have hzy : z ≠ y := by
      intro h
      subst h
      exact hadj (hfy x hx hxz).symm
    exact no_path_in_B hnp hx hy hz (hfy x hx hxy).symm (hfy z hz hzy) hxz h2x h2z
  · right
    intro y hy
    by_contra hgt
    have hnf : ∀ x ∈ nA Hᶜ v, ∃ x' ∈ nA Hᶜ v, x' ≠ x ∧ ¬H.Adj x x' := by
      intro x hx
      by_contra hcon
      apply hfull
      refine ⟨x, hx, fun x' hx' hne => ?_⟩
      by_contra hna
      exact hcon ⟨x', hx', hne, hna⟩
    have h1 : 1 < cnt H (nA Hᶜ v) y := by omega
    unfold cnt at h1
    obtain ⟨x, hx, z, hz, hxz⟩ := one_lt_card.1 h1
    rw [mem_filter] at hx hz
    obtain ⟨x', hx', hne, hna⟩ := hnf x hx.1
    obtain ⟨z', hz', hne', hna'⟩ := hnf z hz.1
    exact no_path_in_B hnp hx.1 hy hz.1 hx.2.symm hz.2 hxz
      (two_le_of_not_adj hdeg hB hx.1 hx' hne hna)
      (two_le_of_not_adj hdeg hB hz.1 hz' hne' hna')

omit [Fintype V] in
open Classical in
/-- Double counting of the `H`-edges between two sets. -/
private theorem sum_cnt_cross (H : SimpleGraph V) (A B : Finset V) :
    ∑ y ∈ B, cnt H A y = ∑ a ∈ A, cnt H B a := by
  unfold cnt
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun y _ => ?_
  exact if_congr (H.adj_comm _ _) rfl rfl

/-- Summing red degrees over `B`. -/
private theorem sum_B {H : SimpleGraph V} {d : ℕ} (hdeg : ∀ x, #(nA H x) = d) {v : V}
    (hB : #(nA Hᶜ v) = d) :
    ∑ y ∈ nA Hᶜ v, cnt H (nA H v) y + ∑ y ∈ nA Hᶜ v, cnt H (nA Hᶜ v) y = d * d := by
  rw [← sum_add_distrib, sum_congr rfl (fun y hy => eq3 hdeg (mem_nA.1 hy)), sum_const, hB,
    smul_eq_mul]

/-- Every pair in `A × B` is red or blue. -/
private theorem sum_A {H : SimpleGraph V} {d : ℕ} {v : V} (hA : #(nA H v) = d)
    (hB : #(nA Hᶜ v) = d) :
    ∑ a ∈ nA H v, cnt H (nA Hᶜ v) a + ∑ a ∈ nA H v, cnt Hᶜ (nA Hᶜ v) a = d * d := by
  have h : ∀ a ∈ nA H v, cnt H (nA Hᶜ v) a + cnt Hᶜ (nA Hᶜ v) a = d := by
    intro a ha
    rw [cnt_add_cnt_compl H, hB]
    intro ha'
    exact ((compl_adj _ _ _).1 (mem_nA.1 ha')).2 (mem_nA.1 ha)
  rw [← sum_add_distrib, sum_congr rfl h, sum_const, hA, smul_eq_mul]

/-- Claim 2 (without halving): `sR + sB = d²`, where `sR` (resp. `sB`) is the sum over `B`
(resp. `A`) of the red (resp. blue) degrees inside `B` (resp. `A`). -/
private theorem claim2 {H : SimpleGraph V} {d : ℕ} (hdeg : ∀ x, #(nA H x) = d)
    (hco : ∀ x, #(nA Hᶜ x) = d) (v : V) :
    ∑ y ∈ nA Hᶜ v, cnt H (nA Hᶜ v) y + ∑ a ∈ nA H v, cnt Hᶜ (nA H v) a = d * d := by
  have h1 := sum_B hdeg (hco v)
  have h2 := sum_A (hdeg v) (hco v)
  have h3 := sum_B (H := Hᶜ) hco (v := v) (by rw [compl_compl]; exact hdeg v)
  rw [compl_compl] at h3
  have h4 := sum_cnt_cross H (nA H v) (nA Hᶜ v)
  generalize d * d = D at h1 h2 h3 ⊢
  omega

open Classical in
private theorem sum_complete {H : SimpleGraph V} {S : Finset V}
    (hS : ∀ x ∈ S, ∀ z ∈ S, x ≠ z → H.Adj x z) :
    ∑ y ∈ S, cnt H S y + #S = #S * #S := by
  have h : ∀ y ∈ S, cnt H S y + 1 = #S := by
    intro y hy
    rw [cnt_eq_of_complete (fun x hx hne => hS y hy x hx hne.symm), card_erase_add_one hy]
  have h2 : ∑ y ∈ S, (cnt H S y + 1) = #S * #S := by
    rw [sum_congr rfl h, sum_const, smul_eq_mul]
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h2
  exact h2

omit [Fintype V] in
private theorem sum_matching {S : Finset V} {f : V → ℕ} (h : ∀ y ∈ S, f y ≤ 1) :
    ∑ y ∈ S, f y ≤ #S := by
  have := sum_le_card_nsmul S f 1 h
  rwa [smul_eq_mul, mul_one] at this

omit [Fintype V] in
private theorem all_one_of_sum {S : Finset V} {f : V → ℕ} (hle : ∀ a ∈ S, f a ≤ 1)
    (hsum : ∑ a ∈ S, f a = #S) : ∀ a ∈ S, f a = 1 := by
  intro a ha
  by_contra hne
  have hlt : ∑ a ∈ S, f a < ∑ _a ∈ S, 1 :=
    sum_lt_sum hle ⟨a, ha, by have := hle a ha; omega⟩
  rw [sum_const, smul_eq_mul, mul_one] at hlt
  omega

open Classical in
/-- The final step: `B` red-complete and a perfect blue matching inside `A` force a path as
in (2). -/
private theorem final {H : SimpleGraph V} {d : ℕ} (hd : 3 ≤ d) (hdeg : ∀ x, #(nA H x) = d)
    (hco : ∀ x, #(nA Hᶜ x) = d) {v : V} (hnp : NoPath H v)
    (hc : ∀ x ∈ nA Hᶜ v, ∀ z ∈ nA Hᶜ v, x ≠ z → H.Adj x z)
    (hm : ∀ a ∈ nA H v, cnt Hᶜ (nA H v) a = 1) : False := by
  have hB := hco v
  -- every vertex of `B` has a red neighbour in `A`
  have hpos : ∀ y ∈ nA Hᶜ v, 1 ≤ cnt H (nA H v) y := by
    intro y hy
    have h1 := eq3 hdeg (mem_nA.1 hy)
    have h2 := cnt_le_erase H (nA Hᶜ v) y
    have h3 := card_erase_add_one hy
    omega
  -- every vertex of `A` has exactly one red neighbour in `B`
  have hone : ∀ a ∈ nA H v, cnt H (nA Hᶜ v) a = 1 := by
    intro a ha
    have h1 := eq3 (H := Hᶜ) hco (v := v) (y := a) (by rw [compl_compl]; exact mem_nA.1 ha)
    rw [compl_compl] at h1
    have h2 := hm a ha
    have h3 : cnt H (nA Hᶜ v) a + cnt Hᶜ (nA Hᶜ v) a = #(nA Hᶜ v) := by
      apply cnt_add_cnt_compl
      intro ha'
      exact ((compl_adj _ _ _).1 (mem_nA.1 ha')).2 (mem_nA.1 ha)
    omega
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.1 (by omega : 2 < #(nA Hᶜ v))
  have hax := hpos x hx
  have hez := hpos z hz
  unfold cnt at hax hez
  obtain ⟨a, ha⟩ := card_pos.1 hax
  obtain ⟨e, he⟩ := card_pos.1 hez
  rw [mem_filter] at ha he
  have hae : a ≠ e := by
    intro h
    subst h
    have h1 := hone a ha.1
    unfold cnt at h1
    exact hxz (card_le_one.1 h1.le x (mem_filter.2 ⟨hx, ha.2.symm⟩) z
      (mem_filter.2 ⟨hz, he.2.symm⟩))
  exact hnp a x y z e (mem_nA.1 ha.1) (mem_nA.1 he.1) hae (mem_nA.1 hx) (mem_nA.1 hy)
    (mem_nA.1 hz) hxz ha.2.symm (hc x hx y hy hxy) (hc y hy z hz hyz) he.2

/-- Assumption (2) for both colours is contradictory. -/
private theorem balanced_false {H : SimpleGraph V} {d : ℕ} (hd : 3 ≤ d)
    (hdeg : ∀ x, #(nA H x) = d) (hco : ∀ x, #(nA Hᶜ x) = d) {v : V} (hnp : NoPath H v)
    (hnp' : NoPath Hᶜ v) : False := by
  have hdeg' : ∀ x, #(nA Hᶜᶜ x) = d := by rw [compl_compl]; exact hdeg
  have c1 := claim1 hdeg (hco v) hnp
  have c1' := claim1 (H := Hᶜ) hco (hdeg' v) hnp'
  rw [compl_compl] at c1'
  have c2 := claim2 hdeg hco v
  have hA := hdeg v
  have hB := hco v
  have h3d : 3 * d ≤ d * d := Nat.mul_le_mul_right d hd
  rcases c1 with hcR | hmR <;> rcases c1' with hcB | hmB
  · -- both complete
    have h1 := sum_complete hcR
    have h2 := sum_complete hcB
    rw [hA] at h2
    rw [hB] at h1
    generalize d * d = D at h1 h2 c2 h3d
    omega
  · -- red complete on `B`, blue matching on `A`
    have h1 := sum_complete hcR
    rw [hB] at h1
    have h2 : ∑ a ∈ nA H v, cnt Hᶜ (nA H v) a = #(nA H v) := by
      rw [hA]
      generalize d * d = D at h1 c2 h3d
      omega
    exact final hd hdeg hco hnp hcR (all_one_of_sum hmB h2)
  · -- red matching on `B`, blue complete on `A`
    have h1 := sum_complete hcB
    rw [hA] at h1
    have h2 : ∑ y ∈ nA Hᶜ v, cnt H (nA Hᶜ v) y = #(nA Hᶜ v) := by
      rw [hB]
      generalize d * d = D at h1 c2 h3d
      omega
    have hm := all_one_of_sum hmR h2
    exact final (H := Hᶜ) hd hco hdeg' hnp' (by rw [compl_compl]; exact hcB)
      (by rw [compl_compl]; exact hm)
  · -- both matchings
    have h1 := sum_matching hmR
    have h2 := sum_matching hmB
    rw [hA] at h2
    rw [hB] at h1
    generalize d * d = D at c2 h3d
    omega

/-- Lemma 3.1 in instance-free form. -/
private theorem balanced_aux (H : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hdeg : ∀ x, #(nA H x) = k + 2) (hco : ∀ x, #(nA Hᶜ x) = k + 2) (v : V) :
    HasC6kAt H k v ∨ HasC6kAt Hᶜ k v := by
  by_contra h
  rw [not_or] at h
  exact balanced_false (by omega) hdeg hco (noPath_of_not (hdeg v) h.1)
    (noPath_of_not (hco v) h.2)

end Aux

end Balanced

variable {V : Type*} [Fintype V] [DecidableEq V]

open Balanced in
/-- Lemma 3.1. Let `k ≥ 1`. In a balanced colouring of `K_{2k+5}`, every vertex is the centre
of a monochromatic copy of `C₆ᵏ`. -/
theorem lemma_3_1 (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hk : 1 ≤ k)
    (hV : Fintype.card V = 2 * k + 5) (hbal : ∀ x, G.degree x = k + 2) (v : V) :
    HasC6kAt G k v ∨ HasC6kAt Gᶜ k v := by
  apply balanced_aux G k hk
  · intro x
    rw [← hbal x, ← card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp [mem_nA]
  · intro x
    have h : Gᶜ.degree x = k + 2 := by
      rw [degree_compl, hV, hbal]
      omega
    rw [← h, ← card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp [mem_nA]

end RamseyHexagon
