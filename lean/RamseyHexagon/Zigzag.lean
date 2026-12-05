import RamseyHexagon.Basic
import Mathlib.Data.Finset.Card

/-!
# The bipartite lemma: zigzags, matchings and blue hexagons

This file formalizes the "bipartite lemma" subsection of Section 2 of the paper.

A bipartite graph with parts `L` and `M` is encoded by a relation `r : α → β → Prop` on two
types, together with finite sets `L : Finset α` and `M : Finset β`. The vertices are tagged by
their side: `a ∈ L` and `b ∈ M` are different vertices of the bipartite graph even when
`α = β` and `a = b`, so `L` and `M` are disjoint as parts. (When the lemma is applied inside
`K_{2k+5}`, in `Unbalanced.step2`, `α = β = V` and the parts `A₀`, `B₀` are disjoint sets.) For a red/blue colouring of the complete bipartite graph with parts
`L` and `M`, `r` is the red graph and `¬r` the blue graph.

* `HasZigzag r L M`: a *zigzag* is a path `a₁ b₁ a₂ b₂ a₃` with `a₁, a₂, a₃ ∈ L` and
  `b₁, b₂ ∈ M`.
* `prop_P`: property (P) in the proof of Lemma 2.2.
* `lemma_2_2` (Lemma 2.2, `lem:matching`): if `|L| ≥ 7`, `|M| ≥ 5` and there is no zigzag,
  then there are `X ⊆ L`, `U ⊆ M` with `|X| = |U| = 3` such that the edges between `X` and `U`
  form a matching.
* `lemma_2_3` (Lemma 2.3, `lem:bip`): if `|L| ≥ 7` and `|M| ≥ 5`, every red/blue colouring of
  the complete bipartite graph with parts `L` and `M` contains a red zigzag or a blue hexagon.
-/

namespace RamseyHexagon

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- zigzag: a path a₁ b₁ a₂ b₂ a₃ with a₁,a₂,a₃ ∈ L distinct and b₁,b₂ ∈ M distinct. -/
def HasZigzag (r : α → β → Prop) (L : Finset α) (M : Finset β) : Prop :=
  ∃ a1 ∈ L, ∃ b1 ∈ M, ∃ a2 ∈ L, ∃ b2 ∈ M, ∃ a3 ∈ L,
    a1 ≠ a2 ∧ a1 ≠ a3 ∧ a2 ≠ a3 ∧ b1 ≠ b2 ∧ r a1 b1 ∧ r a2 b1 ∧ r a2 b2 ∧ r a3 b2

section Matching

variable (r : α → β → Prop) [∀ a b, Decidable (r a b)]

/-- If the only possible edges between `{x₁, x₂, x₃}` and `{u₁, u₂, u₃}` are the "diagonal"
pairs `xᵢuᵢ`, then every vertex of either triple has at most one neighbour in the other. -/
theorem matching_of_offdiag {x1 x2 x3 : α} {u1 u2 u3 : β}
    (h12 : ¬r x1 u2) (h13 : ¬r x1 u3) (h21 : ¬r x2 u1) (h23 : ¬r x2 u3)
    (h31 : ¬r x3 u1) (h32 : ¬r x3 u2) :
    (∀ x ∈ ({x1, x2, x3} : Finset α), (({u1, u2, u3} : Finset β).filter (r x)).card ≤ 1) ∧
    (∀ u ∈ ({u1, u2, u3} : Finset β),
      (({x1, x2, x3} : Finset α).filter (fun x => r x u)).card ≤ 1) := by
  constructor
  · intro x hx
    rw [Finset.card_le_one]
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rintro a ⟨ha, hra⟩ b ⟨hb, hrb⟩
    rcases hx with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl <;> first | rfl | contradiction
  · intro u hu
    rw [Finset.card_le_one]
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
    rintro a ⟨ha, hra⟩ b ⟨hb, hrb⟩
    rcases hu with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl <;> first | rfl | contradiction

/-- The conclusion of Lemma 2.2 from three distinct vertices `x₁, x₂, x₃ ∈ L` and three
distinct vertices `u₁, u₂, u₃ ∈ M` such that every edge between them is some `xᵢuᵢ`. -/
theorem lemma22_of_offdiag {L : Finset α} {M : Finset β} {x1 x2 x3 : α} {u1 u2 u3 : β}
    (hX : ({x1, x2, x3} : Finset α) ⊆ L) (hU : ({u1, u2, u3} : Finset β) ⊆ M)
    (hx12 : x1 ≠ x2) (hx13 : x1 ≠ x3) (hx23 : x2 ≠ x3)
    (hu12 : u1 ≠ u2) (hu13 : u1 ≠ u3) (hu23 : u2 ≠ u3)
    (h12 : ¬r x1 u2) (h13 : ¬r x1 u3) (h21 : ¬r x2 u1) (h23 : ¬r x2 u3)
    (h31 : ¬r x3 u1) (h32 : ¬r x3 u2) :
    ∃ X ⊆ L, ∃ U ⊆ M, X.card = 3 ∧ U.card = 3 ∧
      (∀ x ∈ X, (U.filter (r x)).card ≤ 1) ∧ (∀ u ∈ U, (X.filter (fun x => r x u)).card ≤ 1) :=
  ⟨{x1, x2, x3}, hX, {u1, u2, u3}, hU,
    Finset.card_eq_three.mpr ⟨_, _, _, hx12, hx13, hx23, rfl⟩,
    Finset.card_eq_three.mpr ⟨_, _, _, hu12, hu13, hu23, rfl⟩,
    matching_of_offdiag r h12 h13 h21 h23 h31 h32⟩

omit [DecidableEq β] in
/-- Property (P) in the proof of Lemma 2.2. Write `N(b)` for the neighbourhood of `b ∈ M` in
`L`, and call `b` *big* if `|N(b)| ≥ 2`. "If `b ≠ b'` are big vertices with a common neighbour
`a`, then `N(b) = N(b') = {a, s}` for some vertex `s`" (otherwise there is a zigzag
`a₁ b a b' a₃`). We record the conclusion as `N(b) = N(b')` and `|N(b)| = 2`. -/
theorem prop_P {L : Finset α} {M : Finset β} (hno : ¬HasZigzag r L M) {b b' : β}
    (hb : b ∈ M) (hb' : b' ∈ M) (hne : b ≠ b')
    (hbig : 2 ≤ (L.filter (fun a => r a b)).card) (hbig' : 2 ≤ (L.filter (fun a => r a b')).card)
    {a : α} (ha : a ∈ L.filter (fun a => r a b)) (ha' : a ∈ L.filter (fun a => r a b')) :
    L.filter (fun a => r a b) = L.filter (fun a => r a b') ∧
      (L.filter (fun a => r a b)).card = 2 := by
  have hc := Finset.card_erase_of_mem ha
  have hc' := Finset.card_erase_of_mem ha'
  have hP : ((L.filter (fun a => r a b)).erase a).Nonempty := by
    rw [← Finset.card_pos, hc]; omega
  have hQ : ((L.filter (fun a => r a b')).erase a).Nonempty := by
    rw [← Finset.card_pos, hc']; omega
  rcases fact_F hP hQ with ⟨a1, ha1, a3, ha3, h13⟩ | ⟨heq, hcard⟩
  · -- distinct representatives `a₁ ∈ N(b) \ {a}`, `a₃ ∈ N(b') \ {a}` give the zigzag `a₁ b a b' a₃`
    exfalso
    rw [Finset.mem_erase, Finset.mem_filter] at ha1 ha3
    rw [Finset.mem_filter] at ha ha'
    exact hno ⟨a1, ha1.2.1, b, hb, a, ha.1, b', hb', a3, ha3.2.1, ha1.1, h13, Ne.symm ha3.1, hne,
      ha1.2.2, ha.2, ha'.2, ha3.2.2⟩
  · -- otherwise `N(b) \ {a} = N(b') \ {a}` is a singleton
    refine ⟨?_, by omega⟩
    rw [← Finset.insert_erase ha, ← Finset.insert_erase ha', heq]

/-- **Lemma 2.2** (`lem:matching`). "Let `G` be a bipartite graph with parts `L` and `M`, where
`|L| ≥ 7` and `|M| ≥ 5`, and suppose that `G` contains no zigzag. Then there are `X ⊆ L` and
`U ⊆ M` with `|X| = |U| = 3` such that every vertex of `X ∪ U` has at most one neighbour in the
other set." The proof follows the paper's cases, with two small reorganisations:
* Case 1 (three small vertices): we choose `X` outside the at most three neighbours of `U`, so
  that there are no edges at all between `X` and `U` (simpler than the paper's count);
* Case 2 (at least three big vertices) is split as "two big vertices share a neighbour" (the
  paper's Case 2b argument, which only needs such a pair) versus "all big vertices have
  pairwise disjoint neighbourhoods" (then any three of them give the paper's Case 2a). This is
  equivalent to the paper's split. -/
theorem lemma_2_2 (r : α → β → Prop) [∀ a b, Decidable (r a b)] (L : Finset α) (M : Finset β)
    (hL : 7 ≤ L.card) (hM : 5 ≤ M.card) (hno : ¬HasZigzag r L M) :
    ∃ X ⊆ L, ∃ U ⊆ M, X.card = 3 ∧ U.card = 3 ∧
      (∀ x ∈ X, (U.filter (r x)).card ≤ 1) ∧ (∀ u ∈ U, (X.filter (fun x => r x u)).card ≤ 1) := by
  by_cases h1 : 3 ≤ (M.filter (fun b => (L.filter (fun a => r a b)).card ≤ 1)).card
  · /- Case 1: at least three vertices of `M` are small. -/
    obtain ⟨U, hUS, hU⟩ := Finset.exists_subset_card_eq h1
    obtain ⟨u1, u2, u3, hu12, hu13, hu23, rfl⟩ := Finset.card_eq_three.mp hU
    have hu : ∀ u ∈ ({u1, u2, u3} : Finset β), u ∈ M ∧ (L.filter (fun a => r a u)).card ≤ 1 :=
      fun u hu => Finset.mem_filter.mp (hUS hu)
    have c1 := (hu u1 (by simp)).2
    have c2 := (hu u2 (by simp)).2
    have c3 := (hu u3 (by simp)).2
    set T := L.filter (fun a => r a u1) ∪ L.filter (fun a => r a u2) ∪
      L.filter (fun a => r a u3) with hTdef
    have hT : T.card ≤ 3 := by
      have e1 := Finset.card_union_le (L.filter (fun a => r a u1) ∪ L.filter (fun a => r a u2))
        (L.filter (fun a => r a u3))
      have e2 := Finset.card_union_le (L.filter (fun a => r a u1)) (L.filter (fun a => r a u2))
      rw [hTdef]
      omega
    have hLT : 3 ≤ (L \ T).card := by
      have := Finset.le_card_sdiff T L
      omega
    obtain ⟨X, hXS, hX⟩ := Finset.exists_subset_card_eq hLT
    obtain ⟨x1, x2, x3, hx12, hx13, hx23, rfl⟩ := Finset.card_eq_three.mp hX
    have hnr : ∀ x ∈ ({x1, x2, x3} : Finset α), ∀ u ∈ ({u1, u2, u3} : Finset β), ¬r x u := by
      intro x hx u hu' hr
      have hxs := Finset.mem_sdiff.mp (hXS hx)
      apply hxs.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
      rw [hTdef]
      simp only [Finset.mem_union, Finset.mem_filter]
      rcases hu' with rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨hxs.1, hr⟩)
      · exact Or.inl (Or.inr ⟨hxs.1, hr⟩)
      · exact Or.inr ⟨hxs.1, hr⟩
    exact lemma22_of_offdiag r (hXS.trans Finset.sdiff_subset)
      (fun u hu' => (hu u hu').1) hx12 hx13 hx23 hu12 hu13 hu23
      (hnr _ (by simp) _ (by simp)) (hnr _ (by simp) _ (by simp))
      (hnr _ (by simp) _ (by simp)) (hnr _ (by simp) _ (by simp))
      (hnr _ (by simp) _ (by simp)) (hnr _ (by simp) _ (by simp))
  /- Case 2: at most two vertices of `M` are small, so at least three are big. -/
  have hBig : 3 ≤ (M.filter (fun b => ¬(L.filter (fun a => r a b)).card ≤ 1)).card := by
    have := Finset.card_filter_add_card_filter_not (s := M)
      (fun b => (L.filter (fun a => r a b)).card ≤ 1)
    omega
  have memBig : ∀ b ∈ M.filter (fun b => ¬(L.filter (fun a => r a b)).card ≤ 1),
      b ∈ M ∧ 2 ≤ (L.filter (fun a => r a b)).card := by
    intro b hb
    rw [Finset.mem_filter] at hb
    exact ⟨hb.1, by omega⟩
  by_cases h2 : ∃ b1 ∈ M.filter (fun b => ¬(L.filter (fun a => r a b)).card ≤ 1),
      ∃ b2 ∈ M.filter (fun b => ¬(L.filter (fun a => r a b)).card ≤ 1), b1 ≠ b2 ∧
      ∃ a, a ∈ L.filter (fun a => r a b1) ∧ a ∈ L.filter (fun a => r a b2)
  swap
  · /- Case 2a: the big vertices have pairwise disjoint neighbourhoods. -/
    have key : ∀ b ∈ M.filter (fun b => ¬(L.filter (fun a => r a b)).card ≤ 1),
        ∀ b' ∈ M.filter (fun b => ¬(L.filter (fun a => r a b)).card ≤ 1),
        b ≠ b' → ∀ a ∈ L, r a b → ¬r a b' :=
      fun b hb b' hb' hne a haL hab hab' =>
        h2 ⟨b, hb, b', hb', hne, a, Finset.mem_filter.mpr ⟨haL, hab⟩,
          Finset.mem_filter.mpr ⟨haL, hab'⟩⟩
    obtain ⟨B, hBS, hB⟩ := Finset.exists_subset_card_eq hBig
    obtain ⟨b1, b2, b3, hb12, hb13, hb23, rfl⟩ := Finset.card_eq_three.mp hB
    have hb1 : b1 ∈ M.filter (fun b => ¬(L.filter (fun a => r a b)).card ≤ 1) := hBS (by simp)
    have hb2 : b2 ∈ M.filter (fun b => ¬(L.filter (fun a => r a b)).card ≤ 1) := hBS (by simp)
    have hb3 : b3 ∈ M.filter (fun b => ¬(L.filter (fun a => r a b)).card ≤ 1) := hBS (by simp)
    have ne_of : ∀ b ∈ M.filter (fun b => ¬(L.filter (fun a => r a b)).card ≤ 1),
        (L.filter (fun a => r a b)).Nonempty := fun b hb => by
      rw [← Finset.card_pos]; have := (memBig b hb).2; omega
    -- choose `xᵢ ∈ N(bᵢ)`
    obtain ⟨x1, hx1⟩ := ne_of b1 hb1
    obtain ⟨x2, hx2⟩ := ne_of b2 hb2
    obtain ⟨x3, hx3⟩ := ne_of b3 hb3
    rw [Finset.mem_filter] at hx1 hx2 hx3
    have hx12 : x1 ≠ x2 := fun h => key b1 hb1 b2 hb2 hb12 x1 hx1.1 hx1.2 (h ▸ hx2.2)
    have hx13 : x1 ≠ x3 := fun h => key b1 hb1 b3 hb3 hb13 x1 hx1.1 hx1.2 (h ▸ hx3.2)
    have hx23 : x2 ≠ x3 := fun h => key b2 hb2 b3 hb3 hb23 x2 hx2.1 hx2.2 (h ▸ hx3.2)
    have hXL : ({x1, x2, x3} : Finset α) ⊆ L := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨hx1.1, hx2.1, hx3.1⟩
    exact lemma22_of_offdiag r hXL (hBS.trans (Finset.filter_subset _ _))
      hx12 hx13 hx23 hb12 hb13 hb23
      (key b1 hb1 b2 hb2 hb12 x1 hx1.1 hx1.2) (key b1 hb1 b3 hb3 hb13 x1 hx1.1 hx1.2)
      (key b2 hb2 b1 hb1 hb12.symm x2 hx2.1 hx2.2) (key b2 hb2 b3 hb3 hb23 x2 hx2.1 hx2.2)
      (key b3 hb3 b1 hb1 hb13.symm x3 hx3.1 hx3.2) (key b3 hb3 b2 hb2 hb23.symm x3 hx3.1 hx3.2)
  /- Case 2b: two big vertices `b₁, b₂` have a common neighbour, so `N(b₁) = N(b₂) = {s, t}`. -/
  obtain ⟨b1, hb1, b2, hb2, hb12, a, ha1, ha2⟩ := h2
  obtain ⟨hb1M, hb1big⟩ := memBig b1 hb1
  obtain ⟨hb2M, hb2big⟩ := memBig b2 hb2
  obtain ⟨hN12, hN1card⟩ := prop_P r hno hb1M hb2M hb12 hb1big hb2big ha1 ha2
  obtain ⟨s, t, hst, hN1⟩ := Finset.card_eq_two.mp hN1card
  have hN2 : L.filter (fun a => r a b2) = {s, t} := hN12 ▸ hN1
  have hsL : s ∈ L := (Finset.mem_filter.mp (hN1 ▸ (by simp : s ∈ ({s, t} : Finset α)))).1
  have htL : t ∈ L := (Finset.mem_filter.mp (hN1 ▸ (by simp : t ∈ ({s, t} : Finset α)))).1
  have hstL : ({s, t} : Finset α) ⊆ L := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hsL, htL⟩
  -- `L' = L \ {s, t}`, a set of `|L| - 2` elements, contains no neighbour of `b₁` or `b₂`
  have hL' : (L \ {s, t}).card = L.card - 2 := by
    rw [Finset.card_sdiff_of_subset hstL, Finset.card_pair_eq_two_iff.mpr hst]
  have hnb1 : ∀ x ∈ L \ {s, t}, ¬r x b1 := by
    intro x hx hr
    rw [Finset.mem_sdiff] at hx
    exact hx.2 (hN1 ▸ Finset.mem_filter.mpr ⟨hx.1, hr⟩)
  have hnb2 : ∀ x ∈ L \ {s, t}, ¬r x b2 := by
    intro x hx hr
    rw [Finset.mem_sdiff] at hx
    exact hx.2 (hN2 ▸ Finset.mem_filter.mpr ⟨hx.1, hr⟩)
  have hsub : ∀ w : β, L.filter (fun a => r a w) \ {s, t} ⊆ L \ {s, t} :=
    fun w => Finset.sdiff_subset_sdiff (Finset.filter_subset _ _) (le_refl _)
  -- at most one vertex of `W = M \ {b₁, b₂}` is not sparse
  have hW : 3 ≤ ((M.erase b1).erase b2).card := by
    have hb2' : b2 ∈ M.erase b1 := Finset.mem_erase.mpr ⟨hb12.symm, hb2M⟩
    rw [Finset.card_erase_of_mem hb2', Finset.card_erase_of_mem hb1M]
    omega
  have hmem : ∀ w ∈ (M.erase b1).erase b2, w ≠ b2 ∧ w ≠ b1 ∧ w ∈ M := by
    intro w hw
    rw [Finset.mem_erase, Finset.mem_erase] at hw
    exact ⟨hw.1, hw.2.1, hw.2.2⟩
  have hns : ∀ w ∈ (M.erase b1).erase b2, ∀ w' ∈ (M.erase b1).erase b2,
      ¬(L.filter (fun a => r a w) \ {s, t}).card ≤ L.card - 4 →
      ¬(L.filter (fun a => r a w') \ {s, t}).card ≤ L.card - 4 → w = w' := by
    intro w hw w' hw' hnw hnw'
    by_contra hww
    have hu := Finset.card_union_add_card_inter (L.filter (fun a => r a w) \ {s, t})
      (L.filter (fun a => r a w') \ {s, t})
    have hul := Finset.card_le_card (Finset.union_subset (hsub w) (hsub w'))
    obtain ⟨c, hc⟩ : ((L.filter (fun a => r a w) \ {s, t}) ∩
        (L.filter (fun a => r a w') \ {s, t})).Nonempty := by
      rw [← Finset.card_pos]; omega
    rw [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_sdiff] at hc
    have hcw := Finset.card_le_card (Finset.sdiff_subset (s := L.filter (fun a => r a w))
      (t := {s, t}))
    have hcw' := Finset.card_le_card (Finset.sdiff_subset (s := L.filter (fun a => r a w'))
      (t := {s, t}))
    have := (prop_P r hno (hmem w hw).2.2 (hmem w' hw').2.2 hww (by omega) (by omega)
      hc.1.1 hc.2.1).2
    omega
  have hnsc : ((M.erase b1).erase b2 |>.filter
      (fun w => ¬(L.filter (fun a => r a w) \ {s, t}).card ≤ L.card - 4)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro w hw w' hw'
    rw [Finset.mem_filter] at hw hw'
    exact hns w hw.1 w' hw'.1 hw.2 hw'.2
  obtain ⟨w, hw⟩ : ((M.erase b1).erase b2 |>.filter
      (fun w => (L.filter (fun a => r a w) \ {s, t}).card ≤ L.card - 4)).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.card_filter_add_card_filter_not (s := (M.erase b1).erase b2)
      (fun w => (L.filter (fun a => r a w) \ {s, t}).card ≤ L.card - 4)
    omega
  -- a sparse vertex `w`; put `U = {b₁, b₂, w}`
  rw [Finset.mem_filter] at hw
  obtain ⟨hwb2, hwb1, hwM⟩ := hmem w hw.1
  -- `D = L' \ N(w)` has at least two elements
  have hD : 2 ≤ ((L \ {s, t}) \ (L.filter (fun a => r a w) \ {s, t})).card := by
    rw [Finset.card_sdiff_of_subset (hsub w)]
    omega
  obtain ⟨Y, hYS, hY⟩ := Finset.exists_subset_card_eq hD
  obtain ⟨y1, y2, hy12, rfl⟩ := Finset.card_eq_two.mp hY
  have hy : ∀ y ∈ ({y1, y2} : Finset α), y ∈ L \ {s, t} ∧ ¬r y w := by
    intro y hy
    have h := Finset.mem_sdiff.mp (hYS hy)
    refine ⟨h.1, fun hr => h.2 (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp h.1).1, hr⟩, (Finset.mem_sdiff.mp h.1).2⟩)⟩
  obtain ⟨hy1L', hy1w⟩ := hy y1 (by simp)
  obtain ⟨hy2L', hy2w⟩ := hy y2 (by simp)
  -- a third vertex `z ∈ L' \ {y₁, y₂}`
  obtain ⟨z, hz⟩ : ((L \ {s, t}) \ {y1, y2}).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.le_card_sdiff ({y1, y2} : Finset α) (L \ {s, t})
    have := Finset.card_le_two (a := y1) (b := y2)
    omega
  rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  have hXL : ({y1, y2, z} : Finset α) ⊆ L := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨(Finset.mem_sdiff.mp hy1L').1, (Finset.mem_sdiff.mp hy2L').1,
      (Finset.mem_sdiff.mp hz.1).1⟩
  have hUM : ({b1, b2, w} : Finset β) ⊆ M := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hb1M, hb2M, hwM⟩
  exact lemma22_of_offdiag r hXL hUM hy12 (Ne.symm hz.2.1) (Ne.symm hz.2.2) hb12
    (Ne.symm hwb1) (Ne.symm hwb2) (hnb2 y1 hy1L') hy1w (hnb1 y2 hy2L') hy2w
    (hnb1 z hz.1) (hnb2 z hz.1)

end Matching

/-- The finite combinatorial core of "extending the matching to a perfect matching": a `3 × 3`
Boolean matrix `(aᵢⱼ)` in which every row and every column has at most one `true` entry has all
its `true` entries on the graph `{(i, σ i)}` of one of the six permutations `σ` of `{1, 2, 3}`.
Each disjunct lists the six entries off the graph of `σ`. Checked by `decide`. -/
theorem perm3_aux : ∀ a11 a12 a13 a21 a22 a23 a31 a32 a33 : Bool,
    (a11 && a12) = false → (a11 && a13) = false → (a12 && a13) = false →
    (a21 && a22) = false → (a21 && a23) = false → (a22 && a23) = false →
    (a31 && a32) = false → (a31 && a33) = false → (a32 && a33) = false →
    (a11 && a21) = false → (a11 && a31) = false → (a21 && a31) = false →
    (a12 && a22) = false → (a12 && a32) = false → (a22 && a32) = false →
    (a13 && a23) = false → (a13 && a33) = false → (a23 && a33) = false →
    -- σ = (1 2 3) ↦ (1 2 3)
    (a12 || a13 || a21 || a23 || a31 || a32) = false ∨
    -- σ = (1 2 3) ↦ (1 3 2)
    (a12 || a13 || a21 || a22 || a31 || a33) = false ∨
    -- σ = (1 2 3) ↦ (2 1 3)
    (a11 || a13 || a22 || a23 || a31 || a32) = false ∨
    -- σ = (1 2 3) ↦ (2 3 1)
    (a11 || a13 || a21 || a22 || a32 || a33) = false ∨
    -- σ = (1 2 3) ↦ (3 1 2)
    (a11 || a12 || a22 || a23 || a31 || a33) = false ∨
    -- σ = (1 2 3) ↦ (3 2 1)
    (a11 || a12 || a21 || a23 || a32 || a33) = false := by
  decide

private theorem and_false_of {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q → False) :
    (decide P && decide Q) = false := by
  by_cases hP : P
  · by_cases hQ : Q
    · exact (h hP hQ).elim
    · simp [hQ]
  · simp [hP]

/-- **Lemma 2.3** (`lem:bip`). "Let `L` and `M` be disjoint sets with `|L| ≥ 7` and `|M| ≥ 5`.
Every colouring of the complete bipartite graph with parts `L` and `M` contains a red zigzag or a
blue hexagon." Here the red graph is `r`; the blue hexagon is `x₁ u₂ x₃ u₁ x₂ u₃ x₁`, i.e. its six
vertices are distinct and none of its six edges is red. As in the paper, we apply Lemma 2.2 and
extend the red matching between `X` and `U` to a perfect matching `xᵢuᵢ`; the six edges of the
hexagon avoid this perfect matching. -/
theorem lemma_2_3 (r : α → β → Prop) [∀ a b, Decidable (r a b)] (L : Finset α) (M : Finset β)
    (hL : 7 ≤ L.card) (hM : 5 ≤ M.card) :
    HasZigzag r L M ∨
    ∃ x1 ∈ L, ∃ x2 ∈ L, ∃ x3 ∈ L, ∃ u1 ∈ M, ∃ u2 ∈ M, ∃ u3 ∈ M,
      x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧
      ¬r x1 u2 ∧ ¬r x3 u2 ∧ ¬r x3 u1 ∧ ¬r x2 u1 ∧ ¬r x2 u3 ∧ ¬r x1 u3 := by
  by_cases hz : HasZigzag r L M
  · exact Or.inl hz
  right
  obtain ⟨X, hXL, U, hUM, hX, hU, hrow, hcol⟩ := lemma_2_2 r L M hL hM hz
  obtain ⟨p1, p2, p3, hp12, hp13, hp23, rfl⟩ := Finset.card_eq_three.mp hX
  obtain ⟨q1, q2, q3, hq12, hq13, hq23, rfl⟩ := Finset.card_eq_three.mp hU
  have mp1 : p1 ∈ ({p1, p2, p3} : Finset α) := by simp
  have mp2 : p2 ∈ ({p1, p2, p3} : Finset α) := by simp
  have mp3 : p3 ∈ ({p1, p2, p3} : Finset α) := by simp
  have mq1 : q1 ∈ ({q1, q2, q3} : Finset β) := by simp
  have mq2 : q2 ∈ ({q1, q2, q3} : Finset β) := by simp
  have mq3 : q3 ∈ ({q1, q2, q3} : Finset β) := by simp
  -- every row and every column of the red adjacency matrix has at most one red entry
  have row : ∀ x ∈ ({p1, p2, p3} : Finset α), ∀ u ∈ ({q1, q2, q3} : Finset β),
      ∀ u' ∈ ({q1, q2, q3} : Finset β), u ≠ u' → r x u → r x u' → False :=
    fun x hx u hu u' hu' hne h h' => hne (Finset.card_le_one.mp (hrow x hx) u
      (Finset.mem_filter.mpr ⟨hu, h⟩) u' (Finset.mem_filter.mpr ⟨hu', h'⟩))
  have col : ∀ u ∈ ({q1, q2, q3} : Finset β), ∀ x ∈ ({p1, p2, p3} : Finset α),
      ∀ x' ∈ ({p1, p2, p3} : Finset α), x ≠ x' → r x u → r x' u → False :=
    fun u hu x hx x' hx' hne h h' => hne (Finset.card_le_one.mp (hcol u hu) x
      (Finset.mem_filter.mpr ⟨hx, h⟩) x' (Finset.mem_filter.mpr ⟨hx', h'⟩))
  have hp1 := hXL mp1
  have hp2 := hXL mp2
  have hp3 := hXL mp3
  have hq1 := hUM mq1
  have hq2 := hUM mq2
  have hq3 := hUM mq3
  rcases perm3_aux (decide (r p1 q1)) (decide (r p1 q2)) (decide (r p1 q3))
      (decide (r p2 q1)) (decide (r p2 q2)) (decide (r p2 q3))
      (decide (r p3 q1)) (decide (r p3 q2)) (decide (r p3 q3))
      (and_false_of (row p1 mp1 q1 mq1 q2 mq2 hq12)) (and_false_of (row p1 mp1 q1 mq1 q3 mq3 hq13))
      (and_false_of (row p1 mp1 q2 mq2 q3 mq3 hq23))
      (and_false_of (row p2 mp2 q1 mq1 q2 mq2 hq12)) (and_false_of (row p2 mp2 q1 mq1 q3 mq3 hq13))
      (and_false_of (row p2 mp2 q2 mq2 q3 mq3 hq23))
      (and_false_of (row p3 mp3 q1 mq1 q2 mq2 hq12)) (and_false_of (row p3 mp3 q1 mq1 q3 mq3 hq13))
      (and_false_of (row p3 mp3 q2 mq2 q3 mq3 hq23))
      (and_false_of (col q1 mq1 p1 mp1 p2 mp2 hp12)) (and_false_of (col q1 mq1 p1 mp1 p3 mp3 hp13))
      (and_false_of (col q1 mq1 p2 mp2 p3 mp3 hp23))
      (and_false_of (col q2 mq2 p1 mp1 p2 mp2 hp12)) (and_false_of (col q2 mq2 p1 mp1 p3 mp3 hp13))
      (and_false_of (col q2 mq2 p2 mp2 p3 mp3 hp23))
      (and_false_of (col q3 mq3 p1 mp1 p2 mp2 hp12)) (and_false_of (col q3 mq3 p1 mp1 p3 mp3 hp13))
      (and_false_of (col q3 mq3 p2 mp2 p3 mp3 hp23))
    with h | h | h | h | h | h <;>
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h <;>
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  -- in each case put `xᵢ = pᵢ` and `uᵢ = q_{σ i}`
  · exact ⟨p1, hp1, p2, hp2, p3, hp3, q1, hq1, q2, hq2, q3, hq3,
      hp12, hp13, hp23, hq12, hq13, hq23, by assumption, by assumption, by assumption,
      by assumption, by assumption, by assumption⟩
  · exact ⟨p1, hp1, p2, hp2, p3, hp3, q1, hq1, q3, hq3, q2, hq2,
      hp12, hp13, hp23, hq13, hq12, hq23.symm, by assumption, by assumption, by assumption,
      by assumption, by assumption, by assumption⟩
  · exact ⟨p1, hp1, p2, hp2, p3, hp3, q2, hq2, q1, hq1, q3, hq3,
      hp12, hp13, hp23, hq12.symm, hq23, hq13, by assumption, by assumption, by assumption,
      by assumption, by assumption, by assumption⟩
  · exact ⟨p1, hp1, p2, hp2, p3, hp3, q2, hq2, q3, hq3, q1, hq1,
      hp12, hp13, hp23, hq23, hq12.symm, hq13.symm, by assumption, by assumption, by assumption,
      by assumption, by assumption, by assumption⟩
  · exact ⟨p1, hp1, p2, hp2, p3, hp3, q3, hq3, q1, hq1, q2, hq2,
      hp12, hp13, hp23, hq13.symm, hq23.symm, hq12, by assumption, by assumption, by assumption,
      by assumption, by assumption, by assumption⟩
  · exact ⟨p1, hp1, p2, hp2, p3, hp3, q3, hq3, q2, hq2, q1, hq1,
      hp12, hp13, hp23, hq23.symm, hq13.symm, hq12.symm, by assumption, by assumption,
      by assumption, by assumption, by assumption, by assumption⟩

end RamseyHexagon
