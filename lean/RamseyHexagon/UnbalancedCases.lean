import RamseyHexagon.UnbalancedCore

/-!
# Lemma 4.1, Step 7: counting singletons

With `σ` the number of singletons in `U` (vertices `u ∈ U` with `|H u| = 1`), each value
`σ ∈ {0, 1, 2, 3}` contradicts the hypotheses `Core G k v X U α β`.

The case `σ = 2` is proved as in the paper (`sigma2`): items (T1), (T2) and the red hexagon
`C' = v x a w a' x'` give a red `C₆ᵏ` centred at `v` (Figure 4(i)). The alternative ending of
Remark 4.2, a blue `C₆ᵏ` centred in `β` (Figure 4(ii)), is kept as `sigma2_blue`.
-/

namespace RamseyHexagon

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Core

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {v : V} {X U α β : Finset V}

/-! ### Helper lemmas -/

omit [Fintype V] in
/-- Step 3: membership in `S z = N_R(z) ∩ D`. -/
private theorem mem_S' {z t : V} : t ∈ S G α β z ↔ (t ∈ α ∨ t ∈ β) ∧ G.Adj z t := by
  simp [S]

omit [Fintype V] [DecidableEq V] in
/-- Bookkeeping for distinctness of hexagon vertices (all cases of Step 7). -/
private theorem ne1 {s : Finset V} {a b : V} (ha : a ∈ s) (hb : b ∉ s) : a ≠ b :=
  fun e => hb (e ▸ ha)

omit [Fintype V] [DecidableEq V] in
/-- Bookkeeping for distinctness of hexagon vertices (all cases of Step 7). -/
private theorem ne2 {s : Finset V} {a b : V} (ha : a ∉ s) (hb : b ∈ s) : a ≠ b :=
  fun e => ha (e ▸ hb)

omit [Fintype V] in
/-- Step 1 (good hexagons): if each of `y₁, …, y₅` that lies in `A` is one of `a, b, c`,
then at most three of them lie in `A`, so the hexagon `v y₁ … y₅` is good. -/
private theorem good_aux {A : Finset V} {y1 y2 y3 y4 y5 a b c : V}
    (h1 : y1 ∈ A → y1 = a ∨ y1 = b ∨ y1 = c) (h2 : y2 ∈ A → y2 = a ∨ y2 = b ∨ y2 = c)
    (h3 : y3 ∈ A → y3 = a ∨ y3 = b ∨ y3 = c) (h4 : y4 ∈ A → y4 = a ∨ y4 = b ∨ y4 = c)
    (h5 : y5 ∈ A → y5 = a ∨ y5 = b ∨ y5 = c) :
    (({y1, y2, y3, y4, y5} : Finset V) ∩ A).card ≤ 3 := by
  refine (Finset.card_le_card (t := {a, b, c}) ?_).trans Finset.card_le_three
  intro y hy
  simp only [mem_inter, mem_insert, mem_singleton] at hy ⊢
  obtain ⟨rfl | rfl | rfl | rfl | rfl, hA⟩ := hy
  · exact h1 hA
  · exact h2 hA
  · exact h3 hA
  · exact h4 hA
  · exact h5 hA

omit [Fintype V] in
/-- Step 2: `U ⊆ B₀` is disjoint from `A₀ = X ∪ α`. -/
private theorem notMem_A_of_U (h : Core G k v X U α β) {u : V} (hu : u ∈ U) : u ∉ X ∪ α := by
  rw [mem_union, not_or]
  exact ⟨Finset.disjoint_right.mp h.dXU hu, Finset.disjoint_left.mp h.dUα hu⟩

omit [Fintype V] in
/-- Step 2: `β ⊆ B₀` is disjoint from `A₀ = X ∪ α`. -/
private theorem notMem_A_of_β (h : Core G k v X U α β) {p : V} (hp : p ∈ β) : p ∉ X ∪ α := by
  rw [mem_union, not_or]
  exact ⟨Finset.disjoint_right.mp h.dXβ hp, Finset.disjoint_right.mp h.dαβ hp⟩

omit [Fintype V] in
/-- Step 1: `v ∉ A₀`. -/
private theorem notMem_A_v (h : Core G k v X U α β) : v ∉ X ∪ α := by
  rw [mem_union, not_or]
  exact ⟨h.vX, h.vα⟩

omit [Fintype V] in
/-- Step 2: `|β| = k - 2 ≥ 2`, so every `p` has some `q ∈ β \ {p}` (used in the cases
`σ = 3` and `σ = 2`). -/
private theorem exists_ne_β (h : Core G k v X U α β) (p : V) : ∃ q ∈ β, q ≠ p := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp
    (by have := h.cardβ; have := h.hk; omega : 1 < β.card)
  by_cases hap : a = p
  · exact ⟨b, hb, fun e => hab (hap.trans e.symm)⟩
  · exact ⟨a, ha, hap⟩

/-- Step 7, case `σ = 1` and item (T1) of case `σ = 2`: a non-singleton `w` has no red
neighbour in `β` as soon as some other `u ∈ U` is a singleton (by Claim 2(a) and (R1)). -/
private theorem noβ_of_nonsingleton (h : Core G k v X U α β) {u w t : V} (hu : u ∈ U)
    (hs : (H G α u).card = 1) (hw : w ∈ U) (hwu : w ≠ u) (hns : (H G α w).card ≠ 1)
    (ht : t ∈ β) : ¬G.Adj w t := by
  intro hadj
  have htu : t ∈ S G α β u := (h.claim2a hu hs).1 ht
  have htw : t ∈ S G α β w := mem_S'.mpr ⟨Or.inr ht, hadj⟩
  exact hns (h.R1 hw hu hwu htw htu ht).2

omit [Fintype V] in
/-- Step 7, cases `σ = 1, 2`: if `z` has no red neighbour in `β`, then `S z ⊆ H z`
(so `H z = S z`). -/
private theorem S_subset_H {z : V} (hzβ : ∀ t ∈ β, ¬G.Adj z t) : S G α β z ⊆ H G α z := by
  intro t ht
  rw [mem_S'] at ht
  rw [H, Finset.mem_filter]
  rcases ht with ⟨hα | hβ, hadj⟩
  · exact ⟨hα, hadj⟩
  · exact absurd hadj (hzβ t hβ)

/-- Step 7, case `σ = 2` (after (T1), (T2)): a vertex `z` of the blue hexagon without red
neighbours in `β` has `|H z| ≥ k - 1`, i.e. misses at most one vertex of `α`. -/
private theorem miss_le_one (h : Core G k v X U α β) {z : V} (hz : z ∈ X ∪ U)
    (hzβ : ∀ t ∈ β, ¬G.Adj z t) : (α.filter (fun t => ¬G.Adj z t)).card ≤ 1 := by
  have h5 := (h.five hz).1
  have hc := Finset.card_le_card (S_subset_H (α := α) hzβ)
  rw [H] at hc
  have hsum := Finset.card_filter_add_card_filter_not (s := α) (G.Adj z)
  have := h.cardα
  omega

omit [Fintype V] [DecidableEq V] in
/-- Remark 4.2 (first item): if `z` misses at most one vertex `a₀` of `α`, it is red to
every other vertex of `α`. -/
private theorem adj_of_miss {z a0 a : V} (hm : (α.filter (fun t => ¬G.Adj z t)).card ≤ 1)
    (ha0 : a0 ∈ α) (hza0 : ¬G.Adj z a0) (ha : a ∈ α) (hne : a ≠ a0) : G.Adj z a := by
  by_contra hna
  exact hne (Finset.card_le_one.mp hm a (Finset.mem_filter.mpr ⟨ha, hna⟩) a0
    (Finset.mem_filter.mpr ⟨ha0, hza0⟩))

/-- Remark 4.2 (first item): if `z` has no red neighbour in `β` and misses `a₀ ∈ α`, then
`S z = α \ {a₀}` has `k - 1` elements, so `zv` is red by (eq:deg). -/
private theorem adj_v_of_miss (h : Core G k v X U α β) {z a0 : V} (hz : z ∈ X ∪ U)
    (hzβ : ∀ t ∈ β, ¬G.Adj z t) (ha0 : a0 ∈ α) (hza0 : ¬G.Adj z a0) : G.Adj z v := by
  have h5 := h.five hz
  refine h5.2.2 (le_antisymm ?_ h5.1)
  have hsub : S G α β z ⊆ α.erase a0 := by
    intro t ht
    have ht' := S_subset_H (α := α) hzβ ht
    rw [H, Finset.mem_filter] at ht'
    exact Finset.mem_erase.mpr ⟨fun e => hza0 (e ▸ ht'.2), ht'.1⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem ha0, h.cardα] at hc
  exact hc

/-- Step 7, case `σ = 2`, item (T2), and the third item of Remark 4.2: with two singletons
`u₁, u₂`, every edge between `A₀ = X ∪ α` and `β` is blue; otherwise `v a p u₁ q u₂` is a
good red hexagon. -/
private theorem blue_A_β (h : Core G k v X U α β) {u1 u2 a p : V} (hu1 : u1 ∈ U)
    (hu2 : u2 ∈ U) (h12 : u1 ≠ u2) (s1 : (H G α u1).card = 1) (s2 : (H G α u2).card = 1)
    (ha : a ∈ X ∪ α) (hp : p ∈ β) : ¬G.Adj a p := by
  intro hap
  obtain ⟨hβ1, -, hv1⟩ := h.claim2a hu1 s1
  obtain ⟨hβ2, -, hv2⟩ := h.claim2a hu2 s2
  obtain ⟨q, hq, hqp⟩ := h.exists_ne_β p
  have hu1p : G.Adj u1 p := (mem_S'.mp (hβ1 hp)).2
  have hu1q : G.Adj u1 q := (mem_S'.mp (hβ1 hq)).2
  have hu2q : G.Adj u2 q := (mem_S'.mp (hβ2 hq)).2
  have hvA := h.notMem_A_v
  have hpA := h.notMem_A_of_β hp
  have hqA := h.notMem_A_of_β hq
  have hu1A := h.notMem_A_of_U hu1
  have hu2A := h.notMem_A_of_U hu2
  have hpU : p ∉ U := Finset.disjoint_right.mp h.dUβ hp
  have hqU : q ∉ U := Finset.disjoint_right.mp h.dUβ hq
  refine h.noGood a p u1 q u2 (IsHex.mk' (ne2 hvA ha) (ne2 h.vβ hp) (ne2 h.vU hu1)
    (ne2 h.vβ hq) (ne2 h.vU hu2) (ne1 ha hpA) (ne1 ha hu1A) (ne1 ha hqA) (ne1 ha hu2A)
    (ne2 hpU hu1) hqp.symm (ne2 hpU hu2) (ne1 hu1 hqU) h12 (ne2 hqU hu2)
    (h.vA a ha) hap hu1p.symm hu1q hu2q.symm hv2) ?_
  exact good_aux (b := v) (c := v) (fun _ => Or.inl rfl) (fun hh => absurd hh hpA)
    (fun hh => absurd hh hu1A) (fun hh => absurd hh hqA) (fun hh => absurd hh hu2A)

/-- Remark 4.2, first item: `w a₀` is blue; otherwise `v x a w a₀ u₁` is a good red hexagon for a common
red neighbour `a ∈ α \ {a₀}` of `x` and `w`. -/
private theorem w_a0_blue (h : Core G k v X U α β) {u1 w a0 x : V} (hu1 : u1 ∈ U)
    (hu1v : G.Adj u1 v) (hw : w ∈ U) (hwu1 : w ≠ u1) (hwβ : ∀ t ∈ β, ¬G.Adj w t)
    (ha0 : a0 ∈ α) (hu1a0 : G.Adj u1 a0) (hx : x ∈ X) (hxβ : ∀ t ∈ β, ¬G.Adj x t) :
    ¬G.Adj w a0 := by
  intro hwa0
  have hmx := h.miss_le_one (mem_union_left _ hx) hxβ
  have hmw := h.miss_le_one (mem_union_right _ hw) hwβ
  obtain ⟨a, ha, haM⟩ : ∃ a ∈ α, a ∉ insert a0
      (α.filter (fun t => ¬G.Adj x t) ∪ α.filter (fun t => ¬G.Adj w t)) := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    have := Finset.card_insert_le a0
      (α.filter (fun t => ¬G.Adj x t) ∪ α.filter (fun t => ¬G.Adj w t))
    have := Finset.card_union_le (α.filter (fun t => ¬G.Adj x t))
      (α.filter (fun t => ¬G.Adj w t))
    have := h.cardα
    have := h.hk
    omega
  simp only [mem_insert, mem_union, mem_filter, not_or, not_and, not_not] at haM
  obtain ⟨haa0, hxa, hwa⟩ := haM
  have hxa := hxa ha
  have hwa := hwa ha
  have hxA : x ∈ X ∪ α := mem_union_left _ hx
  have haA : a ∈ X ∪ α := mem_union_right _ ha
  have ha0A : a0 ∈ X ∪ α := mem_union_right _ ha0
  have hvA := h.notMem_A_v
  have hwA := h.notMem_A_of_U hw
  have hu1A := h.notMem_A_of_U hu1
  have haX : a ∉ X := Finset.disjoint_right.mp h.dXα ha
  have ha0X : a0 ∉ X := Finset.disjoint_right.mp h.dXα ha0
  refine h.noGood x a w a0 u1 (IsHex.mk' (ne2 hvA hxA) (ne2 hvA haA) (ne2 h.vU hw)
    (ne2 hvA ha0A) (ne2 h.vU hu1) (ne1 hx haX) (ne1 hxA hwA) (ne1 hx ha0X) (ne1 hxA hu1A)
    (ne1 haA hwA) haa0 (ne1 haA hu1A) (ne2 hwA ha0A) hwu1 (ne1 ha0A hu1A)
    (h.vA x hxA) hxa hwa.symm hwa0 hu1a0.symm hu1v) ?_
  exact good_aux (fun _ => Or.inl rfl) (fun _ => Or.inr (Or.inl rfl))
    (fun hh => absurd hh hwA) (fun _ => Or.inr (Or.inr rfl)) (fun hh => absurd hh hu1A)

/-- Remark 4.2, second item: `x a₀` is blue for `x ∈ X`; otherwise `v u₁ a₀ x a w` is a good red hexagon
for a red neighbour `a ∈ α \ {a₀}` of `x`. -/
private theorem x_a0_blue (h : Core G k v X U α β) {u1 w a0 x : V} (hu1 : u1 ∈ U)
    (hu1v : G.Adj u1 v) (hw : w ∈ U) (hwu1 : w ≠ u1) (hwv : G.Adj w v)
    (hwP : ∀ a ∈ α, a ≠ a0 → G.Adj w a) (ha0 : a0 ∈ α) (hu1a0 : G.Adj u1 a0) (hx : x ∈ X)
    (hxβ : ∀ t ∈ β, ¬G.Adj x t) : ¬G.Adj x a0 := by
  intro hxa0
  have hmx := h.miss_le_one (mem_union_left _ hx) hxβ
  obtain ⟨a, ha, haM⟩ : ∃ a ∈ α, a ∉ insert a0 (α.filter (fun t => ¬G.Adj x t)) := by
    apply Finset.exists_mem_notMem_of_card_lt_card
    have := Finset.card_insert_le a0 (α.filter (fun t => ¬G.Adj x t))
    have := h.cardα
    have := h.hk
    omega
  simp only [mem_insert, mem_filter, not_or, not_and, not_not] at haM
  obtain ⟨haa0, hxa⟩ := haM
  have hxa := hxa ha
  have hxA : x ∈ X ∪ α := mem_union_left _ hx
  have haA : a ∈ X ∪ α := mem_union_right _ ha
  have ha0A : a0 ∈ X ∪ α := mem_union_right _ ha0
  have hvA := h.notMem_A_v
  have hwA := h.notMem_A_of_U hw
  have hu1A := h.notMem_A_of_U hu1
  have haX : a ∉ X := Finset.disjoint_right.mp h.dXα ha
  have ha0X : a0 ∉ X := Finset.disjoint_right.mp h.dXα ha0
  refine h.noGood u1 a0 x a w (IsHex.mk' (ne2 h.vU hu1) (ne2 hvA ha0A) (ne2 hvA hxA)
    (ne2 hvA haA) (ne2 h.vU hw) (ne2 hu1A ha0A) (ne2 hu1A hxA) (ne2 hu1A haA) hwu1.symm
    (ne2 ha0X hx) (Ne.symm haa0) (ne1 ha0A hwA) (ne1 hx haX) (ne1 hxA hwA) (ne1 haA hwA)
    hu1v.symm hu1a0 hxa0.symm hxa (hwP a ha haa0).symm hwv) ?_
  exact good_aux (fun hh => absurd hh hu1A) (fun _ => Or.inl rfl)
    (fun _ => Or.inr (Or.inl rfl)) (fun _ => Or.inr (Or.inr rfl)) (fun hh => absurd hh hwA)

/-! ### The four cases -/

/-- Step 7, case `σ = 0`: by Claim 3 the three sets `S u` are pairwise disjoint subsets of
`D`, each of size at least `k - 1`, so `3(k - 1) ≤ 2k - 2`, which is false. -/
theorem sigma0 (h : Core G k v X U α β) {u1 u2 u3 : V} (hU : U = {u1, u2, u3})
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3) (s1 : (H G α u1).card ≠ 1)
    (s2 : (H G α u2).card ≠ 1) (s3 : (H G α u3).card ≠ 1) : False := by
  have hu1 : u1 ∈ U := by rw [hU]; simp
  have hu2 : u2 ∈ U := by rw [hU]; simp
  have hu3 : u3 ∈ U := by rw [hU]; simp
  have d12 := h.claim3 hu1 hu2 h12 s1 s2
  have d13 := h.claim3 hu1 hu3 h13 s1 s3
  have d23 := h.claim3 hu2 hu3 h23 s2 s3
  have c1 := (h.five (mem_union_right X hu1)).1
  have c2 := (h.five (mem_union_right X hu2)).1
  have c3 := (h.five (mem_union_right X hu3)).1
  have hsub : S G α β u1 ∪ S G α β u2 ∪ S G α β u3 ⊆ α ∪ β := by
    intro t ht
    simp only [mem_union, mem_S'] at ht ⊢
    tauto
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d13, d23⟩),
    Finset.card_union_of_disjoint d12, Finset.card_union_of_disjoint h.dαβ, h.cardα] at hc
  have := h.cardβ
  have := h.hk
  omega

/-- Step 7, case `σ = 1`: `u` is the singleton, `w` and `w'` are not. Their sets `S w`,
`S w'` lie in `α` and are disjoint by Claim 3, so `2(k - 1) ≤ k`, which is false. -/
theorem sigma1 (h : Core G k v X U α β) {u w w' : V} (hU : U = {u, w, w'})
    (h12 : u ≠ w) (h13 : u ≠ w') (h23 : w ≠ w') (s1 : (H G α u).card = 1)
    (s2 : (H G α w).card ≠ 1) (s3 : (H G α w').card ≠ 1) : False := by
  have hu : u ∈ U := by rw [hU]; simp
  have hw : w ∈ U := by rw [hU]; simp
  have hw' : w' ∈ U := by rw [hU]; simp
  have d := h.claim3 hw hw' h23 s2 s3
  have c2 := (h.five (mem_union_right X hw)).1
  have c3 := (h.five (mem_union_right X hw')).1
  have hsub : S G α β w ∪ S G α β w' ⊆ α := by
    intro t ht
    rcases mem_union.mp ht with ht | ht
    · exact (Finset.mem_filter.mp (S_subset_H (α := α)
        (fun t ht => h.noβ_of_nonsingleton hu s1 hw h12.symm s2 ht) ht)).1
    · exact (Finset.mem_filter.mp (S_subset_H (α := α)
        (fun t ht => h.noβ_of_nonsingleton hu s1 hw' h13.symm s3 ht) ht)).1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint d, h.cardα] at hc
  have := h.hk
  omega

/-- Step 7, case `σ = 2`, item (T1): if `u₁ ∈ U` is a singleton and `w ∈ U \ {u₁}` is not,
then `S w ∩ β = ∅` (as in the case `σ = 1`). -/
theorem T1 (h : Core G k v X U α β) {u1 w : V} (hu1 : u1 ∈ U) (s1 : (H G α u1).card = 1)
    (hw : w ∈ U) (hwu1 : w ≠ u1) (s3 : (H G α w).card ≠ 1) : ∀ t ∈ β, ¬G.Adj w t :=
  fun _ ht => h.noβ_of_nonsingleton hu1 s1 hw hwu1 s3 ht

/-- Step 7, case `σ = 2`, item (T2): if `u₁, u₂ ∈ U` are distinct singletons, then
`S x ∩ β = ∅` for every `x ∈ X`; otherwise `v x p u₁ q u₂` is a good red hexagon. -/
theorem T2 (h : Core G k v X U α β) {u1 u2 : V} (hu1 : u1 ∈ U) (hu2 : u2 ∈ U)
    (h12 : u1 ≠ u2) (s1 : (H G α u1).card = 1) (s2 : (H G α u2).card = 1) :
    ∀ x ∈ X, ∀ t ∈ β, ¬G.Adj x t :=
  fun _ hx _ ht => h.blue_A_β hu1 hu2 h12 s1 s2 (mem_union_left _ hx) ht

-- The hypothesis `h23 : u2 ≠ w` is not needed by the proof.
-- `[Fintype V]` is needed to state the lemmas used but does not survive in the proof term.
set_option linter.unusedVariables false in
set_option linter.unusedSectionVars false in
/-- Step 7, case `σ = 2` (the paper's proof, Figure 4(i)): `u₁` and `u₂` are singletons, `w` is
not. By (T1), (T2) and (eq:deg), `H z = S z ⊆ α` and `|H z| ≥ k - 1` for `z ∈ X ∪ {w}`. For
distinct `x, x' ∈ X` the sets `H x ∩ H w` and `H x' ∩ H w` have at least `k - 2 ≥ 2`
elements, so Fact (F) gives distinct `a ∈ H x ∩ H w` and `a' ∈ H x' ∩ H w`. Then
`C' = v x a w a' x'` is a red hexagon, and `v` is red to the `k - 1` vertices of `A₀` off `C'`
and to `u₁` (Claim 2(a)). By Observation 2.1, `v` is the centre of a red `C₆ᵏ`, contradicting
`noRed`. -/
theorem sigma2 (h : Core G k v X U α β) (noRed : ¬HasC6kAt G k v) {u1 u2 w : V}
    (hU : U = {u1, u2, w})
    (h12 : u1 ≠ u2) (h13 : u1 ≠ w) (h23 : u2 ≠ w) (s1 : (H G α u1).card = 1)
    (s2 : (H G α u2).card = 1) (s3 : (H G α w).card ≠ 1) : False := by
  have hu1 : u1 ∈ U := by rw [hU]; simp
  have hu2 : u2 ∈ U := by rw [hU]; simp
  have hw : w ∈ U := by rw [hU]; simp
  have hu1v : G.Adj u1 v := (h.claim2a hu1 s1).2.2
  -- (T1) and (T2)
  have hwβ : ∀ t ∈ β, ¬G.Adj w t := h.T1 hu1 s1 hw h13.symm s3
  have hXβ : ∀ x ∈ X, ∀ t ∈ β, ¬G.Adj x t := h.T2 hu1 hu2 h12 s1 s2
  -- `|H z| ≥ k - 1` for `z ∈ X ∪ {w}`
  have bigH : ∀ z ∈ X ∪ U, (∀ t ∈ β, ¬G.Adj z t) → k - 1 ≤ (H G α z).card := by
    intro z hz hzβ
    have hm := h.miss_le_one hz hzβ
    have hsum := Finset.card_filter_add_card_filter_not (s := α) (G.Adj z)
    have := h.cardα
    rw [H]
    omega
  obtain ⟨x, x', x'', hxx', hxx'', hx'x'', hX⟩ := Finset.card_eq_three.mp h.cardX
  have hx : x ∈ X := by rw [hX]; simp
  have hx' : x' ∈ X := by rw [hX]; simp
  have hHw := bigH w (mem_union_right _ hw) hwβ
  have hHx := bigH x (mem_union_left _ hx) (hXβ x hx)
  have hHx' := bigH x' (mem_union_left _ hx') (hXβ x' hx')
  -- `|H z ∩ H w| ≥ 2(k - 1) - k = k - 2 ≥ 2`
  have inter2 : ∀ z, k - 1 ≤ (H G α z).card → 2 ≤ (H G α z ∩ H G α w).card := by
    intro z hz
    have h1 := Finset.card_union_add_card_inter (H G α z) (H G α w)
    have h2 : (H G α z ∪ H G α w).card ≤ α.card := Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have := h.cardα
    have := h.hk
    omega
  have i1 := inter2 x hHx
  have i2 := inter2 x' hHx'
  -- Fact (F)
  obtain ⟨a, ha, a', ha', haa'⟩ :
      ∃ a ∈ H G α x ∩ H G α w, ∃ a' ∈ H G α x' ∩ H G α w, a ≠ a' := by
    rcases fact_F (P := H G α x ∩ H G α w) (Q := H G α x' ∩ H G α w)
      (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) with hh | ⟨-, hc⟩
    · exact hh
    · omega
  simp only [H, mem_inter, mem_filter] at ha ha'
  obtain ⟨⟨haα, hxa⟩, -, hwa⟩ := ha
  obtain ⟨⟨ha'α, hx'a'⟩, -, hwa'⟩ := ha'
  -- the red hexagon `C' = v x a w a' x'`
  have hvA := h.notMem_A_v
  have hwA := h.notMem_A_of_U hw
  have hu1A := h.notMem_A_of_U hu1
  have hxA : x ∈ X ∪ α := mem_union_left _ hx
  have hx'A : x' ∈ X ∪ α := mem_union_left _ hx'
  have haA : a ∈ X ∪ α := mem_union_right _ haα
  have ha'A : a' ∈ X ∪ α := mem_union_right _ ha'α
  have haX : a ∉ X := Finset.disjoint_right.mp h.dXα haα
  have ha'X : a' ∉ X := Finset.disjoint_right.mp h.dXα ha'α
  have hex : IsHex G v x a w a' x' :=
    IsHex.mk' (ne2 hvA hxA) (ne2 hvA haA) (ne2 h.vU hw) (ne2 hvA ha'A) (ne2 hvA hx'A)
      (ne1 hx haX) (ne1 hxA hwA) (ne1 hx ha'X) hxx' (ne1 haA hwA) haa' (ne2 haX hx')
      (ne2 hwA ha'A) (ne2 hwA hx'A) (ne2 ha'X hx')
      (h.vA x hxA) hxa hwa.symm hwa' hx'a'.symm (h.vA x' hx'A).symm
  -- `v` is red to `A₀ ∪ {u₁}`, which has `k + 4` vertices, at most four of them on `C'`
  refine noRed (hasC6kAt_of_hex hex (insert u1 (X ∪ α)) ?_ ?_)
  · intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hu1v.symm
    · exact h.vA y hy
  · have hcard : (insert u1 (X ∪ α)).card = k + 4 := by
      rw [Finset.card_insert_of_notMem hu1A, Finset.card_union_of_disjoint h.dXα, h.cardX,
        h.cardα]
      omega
    have hsub : insert u1 (X ∪ α) ∩ {x, a, w, a', x'} ⊆ {x, a, a', x'} := by
      intro y hy
      simp only [mem_inter, mem_insert, mem_singleton] at hy ⊢
      obtain ⟨hy1, rfl | rfl | rfl | rfl | rfl⟩ := hy
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exfalso
        rcases hy1 with e | e
        · exact h13 e.symm
        · exact hwA e
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
    have h1 := Finset.card_sdiff_add_card_inter (insert u1 (X ∪ α))
      ({x, a, w, a', x'} : Finset V)
    have h2 := (Finset.card_le_card hsub).trans Finset.card_le_four
    omega

-- The hypothesis `h23 : u2 ≠ w` is not needed by the proof.
set_option linter.unusedVariables false in
/-- Remark 4.2, alternative ending of Step 7, case `σ = 2` (Figure 4(ii)): `u₁` and `u₂` are
singletons, `w` is not. With `H u₁ = {a₀}` and `P = α \ {a₀}`, the three items of
Remark 4.2 (`w a₀` blue, `X a₀` blue, `β P` blue) together with (T1) and (T2) make
`p x a₀ x' q w` a blue hexagon, and `p` is blue to `x''` and to `P`: a blue `C₆ᵏ` centred at
`p ∈ β`. This auxiliary form derives `False` from the hypothesis `noBlue`; the positive
statement is `sigma2_blue`. -/
theorem sigma2_blue_aux (h : Core G k v X U α β) (noBlue : ∀ p ∈ β, ¬HasC6kAt Gᶜ k p)
    {u1 u2 w : V} (hU : U = {u1, u2, w})
    (h12 : u1 ≠ u2) (h13 : u1 ≠ w) (h23 : u2 ≠ w) (s1 : (H G α u1).card = 1)
    (s2 : (H G α u2).card = 1) (s3 : (H G α w).card ≠ 1) : False := by
  have hu1 : u1 ∈ U := by rw [hU]; simp
  have hu2 : u2 ∈ U := by rw [hU]; simp
  have hw : w ∈ U := by rw [hU]; simp
  have hu1v : G.Adj u1 v := (h.claim2a hu1 s1).2.2
  -- `a₀`, the unique red neighbour of `u₁` in `α`
  obtain ⟨a0, hH⟩ := Finset.card_eq_one.mp s1
  have ha0H : a0 ∈ H G α u1 := by rw [hH]; exact Finset.mem_singleton_self a0
  rw [H, Finset.mem_filter] at ha0H
  obtain ⟨ha0, hu1a0⟩ := ha0H
  -- (T1), (T2) and the third item of Remark 4.2
  have hwβ : ∀ t ∈ β, ¬G.Adj w t := fun t ht =>
    h.noβ_of_nonsingleton hu1 s1 hw h13.symm s3 ht
  have hAβ : ∀ a ∈ X ∪ α, ∀ t ∈ β, ¬G.Adj a t := fun a ha t ht =>
    h.blue_A_β hu1 hu2 h12 s1 s2 ha ht
  have hXβ : ∀ x ∈ X, ∀ t ∈ β, ¬G.Adj x t := fun x hx => hAβ x (mem_union_left _ hx)
  obtain ⟨x, x', x'', hxx', hxx'', hx'x'', hX⟩ := Finset.card_eq_three.mp h.cardX
  have hx : x ∈ X := by rw [hX]; simp
  have hx' : x' ∈ X := by rw [hX]; simp
  have hx'' : x'' ∈ X := by rw [hX]; simp
  -- first item of Remark 4.2
  have hwa0 : ¬G.Adj w a0 :=
    h.w_a0_blue hu1 hu1v hw h13.symm hwβ ha0 hu1a0 hx (hXβ x hx)
  have hwv : G.Adj w v := h.adj_v_of_miss (mem_union_right _ hw) hwβ ha0 hwa0
  have hwP : ∀ a ∈ α, a ≠ a0 → G.Adj w a := fun a ha hne =>
    adj_of_miss (h.miss_le_one (mem_union_right _ hw) hwβ) ha0 hwa0 ha hne
  -- second item of Remark 4.2
  have hXa0 : ∀ y ∈ X, ¬G.Adj y a0 := fun y hy =>
    h.x_a0_blue hu1 hu1v hw h13.symm hwv hwP ha0 hu1a0 hy (hXβ y hy)
  -- the blue hexagon `p x a₀ x' q w` and the blue edges from `p` to `x''` and `P`
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp
    (by have := h.cardβ; have := h.hk; omega : 1 < β.card)
  have hpA := h.notMem_A_of_β hp
  have hqA := h.notMem_A_of_β hq
  have hwA := h.notMem_A_of_U hw
  have hxA : x ∈ X ∪ α := mem_union_left _ hx
  have hx'A : x' ∈ X ∪ α := mem_union_left _ hx'
  have hx''A : x'' ∈ X ∪ α := mem_union_left _ hx''
  have ha0A : a0 ∈ X ∪ α := mem_union_right _ ha0
  have ha0X : a0 ∉ X := Finset.disjoint_right.mp h.dXα ha0
  have hpU : p ∉ U := Finset.disjoint_right.mp h.dUβ hp
  have hqU : q ∉ U := Finset.disjoint_right.mp h.dUβ hq
  have hhex : IsHex Gᶜ p x a0 x' q w := by
    have n01 : p ≠ x := ne2 hpA hxA
    have n12 : x ≠ a0 := ne1 hx ha0X
    have n23 : a0 ≠ x' := ne2 ha0X hx'
    have n34 : x' ≠ q := ne1 hx'A hqA
    have n45 : q ≠ w := ne2 hqU hw
    have n05 : p ≠ w := ne2 hpU hw
    exact IsHex.mk' n01 (ne2 hpA ha0A) (ne2 hpA hx'A) hpq n05 n12 hxx' (ne1 hxA hqA)
      (ne1 hxA hwA) n23 (ne1 ha0A hqA) (ne1 ha0A hwA) n34 (ne1 hx'A hwA) n45
      ((compl_adj _ _ _).mpr ⟨n01, fun e => hXβ x hx p hp e.symm⟩)
      ((compl_adj _ _ _).mpr ⟨n12, hXa0 x hx⟩)
      ((compl_adj _ _ _).mpr ⟨n23, fun e => hXa0 x' hx' e.symm⟩)
      ((compl_adj _ _ _).mpr ⟨n34, hXβ x' hx' q hq⟩)
      ((compl_adj _ _ _).mpr ⟨n45, fun e => hwβ q hq e.symm⟩)
      ((compl_adj _ _ _).mpr ⟨n05.symm, hwβ p hp⟩)
  refine noBlue p hp (hasC6kAt_of_hex hhex (insert x'' (α.erase a0)) ?_ ?_)
  · intro y hy
    have hyA : y ∈ X ∪ α := by
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx''A
      · exact mem_union_right _ (Finset.mem_of_mem_erase hy)
    exact (compl_adj _ _ _).mpr ⟨ne2 hpA hyA, fun e => hAβ y hyA p hp e.symm⟩
  · have hx''α : x'' ∉ α.erase a0 := fun hh =>
      Finset.disjoint_left.mp h.dXα hx'' (Finset.mem_of_mem_erase hh)
    have hcard : (insert x'' (α.erase a0)).card = k := by
      rw [Finset.card_insert_of_notMem hx''α, Finset.card_erase_of_mem ha0, h.cardα]
      have := h.hk
      omega
    have hsub : insert x'' (α.erase a0) ⊆
        insert x'' (α.erase a0) \ ({x, a0, x', q, w} : Finset V) := by
      intro y hy
      refine Finset.mem_sdiff.mpr ⟨hy, ?_⟩
      simp only [mem_insert, mem_singleton, not_or]
      rcases Finset.mem_insert.mp hy with hyx | hy
      · rw [hyx]
        exact ⟨hxx''.symm, ne1 hx'' ha0X, hx'x''.symm, ne1 hx''A hqA, ne1 hx''A hwA⟩
      · obtain ⟨hne, hyα⟩ := Finset.mem_erase.mp hy
        have hyX : y ∉ X := Finset.disjoint_right.mp h.dXα hyα
        have hyA : y ∈ X ∪ α := mem_union_right _ hyα
        exact ⟨ne2 hyX hx, hne, ne2 hyX hx', ne1 hyA hqA, ne1 hyA hwA⟩
    have := Finset.card_le_card hsub
    omega

/-- Step 7, case `σ = 3`: by Claim 2(a), `v u₁ p u₂ q u₃` is a good red hexagon. -/
theorem sigma3 (h : Core G k v X U α β) {u1 u2 u3 : V} (hU : U = {u1, u2, u3})
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3) (s1 : (H G α u1).card = 1)
    (s2 : (H G α u2).card = 1) (s3 : (H G α u3).card = 1) : False := by
  have hu1 : u1 ∈ U := by rw [hU]; simp
  have hu2 : u2 ∈ U := by rw [hU]; simp
  have hu3 : u3 ∈ U := by rw [hU]; simp
  obtain ⟨hβ1, -, hv1⟩ := h.claim2a hu1 s1
  obtain ⟨hβ2, -, -⟩ := h.claim2a hu2 s2
  obtain ⟨hβ3, -, hv3⟩ := h.claim2a hu3 s3
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp
    (by have := h.cardβ; have := h.hk; omega : 1 < β.card)
  have hu1p : G.Adj u1 p := (mem_S'.mp (hβ1 hp)).2
  have hu2p : G.Adj u2 p := (mem_S'.mp (hβ2 hp)).2
  have hu2q : G.Adj u2 q := (mem_S'.mp (hβ2 hq)).2
  have hu3q : G.Adj u3 q := (mem_S'.mp (hβ3 hq)).2
  have hpA := h.notMem_A_of_β hp
  have hqA := h.notMem_A_of_β hq
  have hu1A := h.notMem_A_of_U hu1
  have hu2A := h.notMem_A_of_U hu2
  have hu3A := h.notMem_A_of_U hu3
  have hpU : p ∉ U := Finset.disjoint_right.mp h.dUβ hp
  have hqU : q ∉ U := Finset.disjoint_right.mp h.dUβ hq
  refine h.noGood u1 p u2 q u3 (IsHex.mk' (ne2 h.vU hu1) (ne2 h.vβ hp) (ne2 h.vU hu2)
    (ne2 h.vβ hq) (ne2 h.vU hu3) (ne1 hu1 hpU) h12 (ne1 hu1 hqU) h13 (ne2 hpU hu2) hpq
    (ne2 hpU hu3) (ne1 hu2 hqU) h23 (ne2 hqU hu3)
    hv1.symm hu1p hu2p.symm hu2q hu3q.symm hv3) ?_
  exact good_aux (a := v) (b := v) (c := v) (fun hh => absurd hh hu1A)
    (fun hh => absurd hh hpA) (fun hh => absurd hh hu2A) (fun hh => absurd hh hqA)
    (fun hh => absurd hh hu3A)

/-- **Remark 4.2, alternative ending of Step 7, case `σ = 2`** (Figure 4(ii)). In the core
configuration of Lemma 4.1 (no good hexagon; `v` may or may not be the centre of a red `C₆ᵏ`),
if `u₁, u₂ ∈ U` are singletons and `w` is not, then some `p ∈ β` is the centre of a blue
`C₆ᵏ`: with `H u₁ = {a₀}` and `P = α \ {a₀}`, the hexagon `p x a₀ x' q w p` is blue, and `p` is
blue to the third vertex `x''` of `X` and to the `k - 1` vertices of `P`. -/
theorem sigma2_blue (h : Core G k v X U α β) {u1 u2 w : V} (hU : U = {u1, u2, w})
    (h12 : u1 ≠ u2) (h13 : u1 ≠ w) (h23 : u2 ≠ w) (s1 : (H G α u1).card = 1)
    (s2 : (H G α u2).card = 1) (s3 : (H G α w).card ≠ 1) : ∃ p ∈ β, HasC6kAt Gᶜ k p := by
  by_contra hne
  exact h.sigma2_blue_aux (fun p hp hc => hne ⟨p, hp, hc⟩) hU h12 h13 h23 s1 s2 s3

/-- Step 7 (counting singletons): the core configuration of Lemma 4.1 is contradictory,
by the cases `σ = 0, 1, 2, 3` (`sigma0`, `sigma1`, `sigma2`, `sigma3`). The case `σ = 2` uses
that `v` is not the centre of a red `C₆ᵏ` (`noRed`). -/
theorem core_false (h : Core G k v X U α β) (noRed : ¬HasC6kAt G k v) : False := by
  obtain ⟨u1, u2, u3, h12, h13, h23, hU⟩ := Finset.card_eq_three.mp h.cardU
  by_cases s1 : (H G α u1).card = 1 <;> by_cases s2 : (H G α u2).card = 1 <;>
    by_cases s3 : (H G α u3).card = 1
  · exact h.sigma3 hU h12 h13 h23 s1 s2 s3
  · exact h.sigma2 noRed hU h12 h13 h23 s1 s2 s3
  · exact h.sigma2 noRed (u1 := u1) (u2 := u3) (w := u2)
      (by rw [hU]; ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) h13 h12 h23.symm s1 s3 s2
  · exact h.sigma1 hU h12 h13 h23 s1 s2 s3
  · exact h.sigma2 noRed (u1 := u2) (u2 := u3) (w := u1)
      (by rw [hU]; ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) h23 h12.symm
      h13.symm s2 s3 s1
  · exact h.sigma1 (u := u2) (w := u1) (w' := u3) (by rw [hU]; ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
      h12.symm h23 h13 s2 s1 s3
  · exact h.sigma1 (u := u3) (w := u1) (w' := u2)
      (by rw [hU]; ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto) h13.symm h23.symm h12
      s3 s1 s2
  · exact h.sigma0 hU h12 h13 h23 s1 s2 s3

end Core

end RamseyHexagon
