import RamseyHexagon.Basic

/-!
# Lemma 4.1, Steps 3–6: the core configuration and Claims 1–3

`Core G k v X U α β` records the situation reached after Steps 1–3 of the proof of Lemma 4.1:
the red graph is `G` and the blue graph is `Gᶜ`; `v` is red to every vertex of `A₀ = X ∪ α`;
Step 3 has been applied to a blue hexagon `C` on `X ∪ U` (with `X ⊆ A₀`, `U ⊆ B₀`), and only
its consequence, the field `red` (equation (5) of the paper), is kept; `D = α ∪ β`;
and there is no good hexagon.

Claims 1–3 and the cases `σ = 0, 1, 3` use only these facts. The case `σ = 2` of the paper's
proof (`Core.sigma2`) also uses that `v` is not the centre of a red `C₆ᵏ`; it takes this as an
explicit hypothesis, and so does `Core.core_false`. The alternative ending of Remark 4.2
(`Core.sigma2_blue`) does not need it.

For `z ∈ X ∪ U` we write `S z = N_R(z) ∩ D` and `H z = S z ∩ α = N_R(z) ∩ α`.
-/

namespace RamseyHexagon

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The hypotheses available after Steps 1–3 of the proof of Lemma 4.1 (see the
setup figure):
Step 1 gives `v` and `A₀ = X ∪ α ⊆ N_R(v)`, Step 2 the blue hexagon `C` with
`V(C) = X ∪ U`, and Step 3 the red degrees `red` into `D ∪ {v}`. -/
structure Core (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v : V)
    (X U α β : Finset V) : Prop where
  hk : 4 ≤ k
  cardX : X.card = 3
  cardU : U.card = 3
  cardα : α.card = k
  cardβ : β.card + 2 = k
  vX : v ∉ X
  vU : v ∉ U
  vα : v ∉ α
  vβ : v ∉ β
  dXU : Disjoint X U
  dXα : Disjoint X α
  dXβ : Disjoint X β
  dUα : Disjoint U α
  dUβ : Disjoint U β
  dαβ : Disjoint α β
  /-- `v` is red to every vertex of `A₀ = X ∪ α`. -/
  vA : ∀ a ∈ X ∪ α, G.Adj v a
  /-- Every vertex `z` of the blue hexagon has at least `k` red neighbours in `D ∪ {v}`
  (Observation 2.1 applied to the blue hexagon). -/
  red : ∀ z ∈ X ∪ U, k ≤ ((insert v (α ∪ β)).filter (G.Adj z)).card
  /-- There is no good hexagon: no red hexagon `v y₁ y₂ y₃ y₄ y₅ v` with at most three
  vertices in `A₀ = X ∪ α`. -/
  noGood : ∀ y1 y2 y3 y4 y5 : V, IsHex G v y1 y2 y3 y4 y5 →
    (({y1, y2, y3, y4, y5} : Finset V) ∩ (X ∪ α)).card ≤ 3 → False

namespace Core

/-- Step 3: `S z = N_R(z) ∩ D` where `D = α ∪ β`. -/
def S (G : SimpleGraph V) [DecidableRel G.Adj] (α β : Finset V) (z : V) : Finset V :=
  (α ∪ β).filter (G.Adj z)

/-- Step 3: `H z = S z ∩ α = N_R(z) ∩ α`. -/
def H (G : SimpleGraph V) [DecidableRel G.Adj] (α : Finset V) (z : V) : Finset V :=
  α.filter (G.Adj z)

variable {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {v : V} {X U α β : Finset V}

private theorem mem_S {z x : V} :
    x ∈ S G α β z ↔ (x ∈ α ∨ x ∈ β) ∧ G.Adj z x := by
  simp [S]

private theorem mem_H {z x : V} : x ∈ H G α z ↔ x ∈ α ∧ G.Adj z x := by
  simp [H]

/-- Step 3: `S z` is the disjoint union of `H z` and `N_R(z) ∩ β`. -/
private theorem card_S (h : Core G k v X U α β) (z : V) :
    (S G α β z).card = (H G α z).card + (β.filter (G.Adj z)).card := by
  unfold S H
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter h.dαβ

/-- Fact (F), see `RamseyHexagon.fact_F`. -/
private theorem factF {P Q : Finset V} (hP : P.Nonempty) (hQ : Q.Nonempty) :
    (∃ p ∈ P, ∃ q ∈ Q, p ≠ q) ∨ (P = Q ∧ P.card = 1) :=
  fact_F hP hQ

/-- Step 3, display (eq:deg): `|S z| ≥ k - 1`, `H z ≠ ∅`, and `|S z| = k - 1 → zv` red. -/
theorem five (h : Core G k v X U α β) {z : V} (hz : z ∈ X ∪ U) :
    k - 1 ≤ (S G α β z).card ∧ (H G α z).Nonempty ∧
      ((S G α β z).card = k - 1 → G.Adj z v) := by
  have hred := h.red z hz
  have hk := h.hk
  have hcS := card_S h z
  have hβ : (β.filter (G.Adj z)).card ≤ β.card := Finset.card_filter_le _ _
  have hcβ := h.cardβ
  have hins : (insert v (α ∪ β)).filter (G.Adj z) =
      if G.Adj z v then insert v (S G α β z) else S G α β z := by
    rw [Finset.filter_insert]; rfl
  rw [hins] at hred
  have h1 : k - 1 ≤ (S G α β z).card := by
    split_ifs at hred with hadj
    · have := Finset.card_insert_le v (S G α β z)
      omega
    · omega
  refine ⟨h1, ?_, ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.card_empty] at hcS
    omega
  · intro heq
    by_contra hadj
    rw [if_neg hadj] at hred
    omega

/-- Step 4, Claim 1 (exchange restriction). Let `u, w ∈ U` be distinct and
`t ∈ S u ∩ S w`. Then there are no distinct
`a ∈ H u \ {t}` and `a' ∈ H w \ {t}`. -/
theorem claim1 (h : Core G k v X U α β) {u w t a a' : V} (hu : u ∈ U) (hw : w ∈ U)
    (huw : u ≠ w) (htu : t ∈ S G α β u) (htw : t ∈ S G α β w) (ha : a ∈ H G α u)
    (ha' : a' ∈ H G α w) (hat : a ≠ t) (ha't : a' ≠ t) (haa' : a ≠ a') : False := by
  rw [mem_S] at htu htw
  rw [mem_H] at ha ha'
  have huα : u ∉ α := Finset.disjoint_left.mp h.dUα hu
  have hwα : w ∉ α := Finset.disjoint_left.mp h.dUα hw
  have huβ : u ∉ β := Finset.disjoint_left.mp h.dUβ hu
  have hwβ : w ∉ β := Finset.disjoint_left.mp h.dUβ hw
  have huX : u ∉ X := fun hx => Finset.disjoint_left.mp h.dXU hx hu
  have hwX : w ∉ X := fun hx => Finset.disjoint_left.mp h.dXU hx hw
  have hvα := h.vα
  have hvβ := h.vβ
  have hvU := h.vU
  have hex : IsHex G v a u t w a' := by
    refine IsHex.mk' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (h.vA a (Finset.mem_union_right _ ha.1)) ha.2.symm htu.2 htw.2.symm ha'.2
      (h.vA a' (Finset.mem_union_right _ ha'.1)).symm
    all_goals first | assumption | exact Ne.symm ‹_› | (rintro rfl; tauto)
  refine h.noGood a u t w a' hex ?_
  have hsub : ({a, u, t, w, a'} : Finset V) ∩ (X ∪ α) ⊆ {a, t, a'} := by
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_union] at hx ⊢
    rcases hx with ⟨rfl | rfl | rfl | rfl | rfl, hx2⟩ <;> tauto
  exact (Finset.card_le_card hsub).trans Finset.card_le_three

/-- Step 4, Claim 1 (R1): if `S u ∩ S w ∩ β ≠ ∅`, then `H u = H w` and `|H u| = 1`. -/
theorem R1 (h : Core G k v X U α β) {u w t : V} (hu : u ∈ U) (hw : w ∈ U) (huw : u ≠ w)
    (htu : t ∈ S G α β u) (htw : t ∈ S G α β w) (htβ : t ∈ β) :
    H G α u = H G α w ∧ (H G α u).card = 1 := by
  rcases factF (h.five (Finset.mem_union_right X hu)).2.1
      (h.five (Finset.mem_union_right X hw)).2.1 with ⟨a, ha, a', ha', hne⟩ | hres
  · exfalso
    have hαβ := Finset.disjoint_left.mp h.dαβ
    refine h.claim1 hu hw huw htu htw ha ha' ?_ ?_ hne
    · rintro rfl
      exact hαβ (mem_H.mp ha).1 htβ
    · rintro rfl
      exact hαβ (mem_H.mp ha').1 htβ
  · exact hres

/-- Step 4, Claim 1 (R2): if `S u ∩ S w ∩ α ≠ ∅` and `|H u|, |H w| ≥ 2`, then `H u = H w`
and `|H u| = 2`. -/
theorem R2 (h : Core G k v X U α β) {u w t : V} (hu : u ∈ U) (hw : w ∈ U) (huw : u ≠ w)
    (htu : t ∈ S G α β u) (htw : t ∈ S G α β w) (htα : t ∈ α)
    (hu2 : 2 ≤ (H G α u).card) (hw2 : 2 ≤ (H G α w).card) :
    H G α u = H G α w ∧ (H G α u).card = 2 := by
  have htHu : t ∈ H G α u := mem_H.mpr ⟨htα, (mem_S.mp htu).2⟩
  have htHw : t ∈ H G α w := mem_H.mpr ⟨htα, (mem_S.mp htw).2⟩
  have hPu : ((H G α u).erase t).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem htHu]; omega
  have hPw : ((H G α w).erase t).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem htHw]; omega
  rcases factF hPu hPw with ⟨a, ha, a', ha', hne⟩ | ⟨heq, hcard⟩
  · exfalso
    rw [Finset.mem_erase] at ha ha'
    exact h.claim1 hu hw huw htu htw ha.2 ha'.2 ha.1 ha'.1 hne
  · have h1 : H G α u = H G α w := by
      rw [← Finset.insert_erase htHu, ← Finset.insert_erase htHw, heq]
    refine ⟨h1, ?_⟩
    rw [Finset.card_erase_of_mem htHu] at hcard
    omega

/-- Step 5, Claim 2(a): if `u ∈ U` is a singleton (`|H u| = 1`), then `β ⊆ S u`,
`|S u| = k - 1` and `uv` is red. -/
theorem claim2a (h : Core G k v X U α β) {u : V} (hu : u ∈ U) (hs : (H G α u).card = 1) :
    β ⊆ S G α β u ∧ (S G α β u).card = k - 1 ∧ G.Adj u v := by
  obtain ⟨h1, -, h3⟩ := h.five (Finset.mem_union_right X hu)
  have hcS := card_S h u
  have hβle : (β.filter (G.Adj u)).card ≤ β.card := Finset.card_filter_le _ _
  have hcβ := h.cardβ
  have hk := h.hk
  have hfe : β.filter (G.Adj u) = β :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have hSc : (S G α β u).card = k - 1 := by omega
  refine ⟨?_, hSc, h3 hSc⟩
  intro x hx
  have hx' : x ∈ β.filter (G.Adj u) := by rw [hfe]; exact hx
  rw [Finset.mem_filter] at hx'
  exact mem_S.mpr ⟨Or.inr hx'.1, hx'.2⟩

/-- Step 5, Claim 2(b): all singletons in `U` have the same set `H u`. -/
theorem claim2b (h : Core G k v X U α β) {u w : V} (hu : u ∈ U) (hw : w ∈ U)
    (hsu : (H G α u).card = 1) (hsw : (H G α w).card = 1) : H G α u = H G α w := by
  by_cases huw : u = w
  · subst huw
    rfl
  · have hβne : β.Nonempty := by
      rw [← Finset.card_pos]
      have := h.cardβ
      have := h.hk
      omega
    obtain ⟨t, ht⟩ := hβne
    exact (h.R1 hu hw huw ((h.claim2a hu hsu).1 ht) ((h.claim2a hw hsw).1 ht) ht).1

/-- Step 6, proof of Claim 3, case `k = 4`, `|T| ≥ 2`: the red hexagon `v u s z t w`
(with `u, z, w ∈ U` distinct, `s ∈ S z ∩ S u`,
`t ∈ S z ∩ S w` distinct, and `uv`, `wv` red) would be good. -/
private theorem hex_contra (h : Core G k v X U α β) {u w z s t : V} (hu : u ∈ U) (hw : w ∈ U)
    (hz : z ∈ U) (huw : u ≠ w) (hzu : z ≠ u) (hzw : z ≠ w) (huv : G.Adj u v)
    (hwv : G.Adj w v) (hsz : s ∈ S G α β z) (hsu : s ∈ S G α β u) (htz : t ∈ S G α β z)
    (htw : t ∈ S G α β w) (hst : s ≠ t) : False := by
  rw [mem_S] at hsz hsu htz htw
  have huα : u ∉ α := Finset.disjoint_left.mp h.dUα hu
  have hwα : w ∉ α := Finset.disjoint_left.mp h.dUα hw
  have hzα : z ∉ α := Finset.disjoint_left.mp h.dUα hz
  have huβ : u ∉ β := Finset.disjoint_left.mp h.dUβ hu
  have hwβ : w ∉ β := Finset.disjoint_left.mp h.dUβ hw
  have hzβ : z ∉ β := Finset.disjoint_left.mp h.dUβ hz
  have huX : u ∉ X := fun hx => Finset.disjoint_left.mp h.dXU hx hu
  have hwX : w ∉ X := fun hx => Finset.disjoint_left.mp h.dXU hx hw
  have hzX : z ∉ X := fun hx => Finset.disjoint_left.mp h.dXU hx hz
  have hvα := h.vα
  have hvβ := h.vβ
  have hvU := h.vU
  have hex : IsHex G v u s z t w := by
    refine IsHex.mk' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      huv.symm hsu.2 hsz.2.symm htz.2 htw.2.symm hwv
    all_goals first | assumption | exact Ne.symm ‹_› | (rintro rfl; tauto)
  refine h.noGood u s z t w hex ?_
  have hsub : ({u, s, z, t, w} : Finset V) ∩ (X ∪ α) ⊆ {s, t} := by
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_union] at hx ⊢
    rcases hx with ⟨rfl | rfl | rfl | rfl | rfl, hx2⟩
    · exact (hx2.elim huX huα).elim
    · exact Or.inl rfl
    · exact (hx2.elim hzX hzα).elim
    · exact Or.inr rfl
    · exact (hx2.elim hwX hwα).elim
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans (by norm_num))

/-- Step 6, proof of Claim 3, the case `k = 4` (cases `|T| ≥ 2` and `|T| ≤ 1`):
`H u = H w` has two elements and `S u ∩ β`, `S w ∩ β` are
disjoint singletons. -/
private theorem claim3_k4 (h : Core G k v X U α β) {u w : V} (hu : u ∈ U) (hw : w ∈ U)
    (huw : u ≠ w) (hk4 : k = 4) (hHeq : H G α u = H G α w) (hH2 : (H G α u).card = 2)
    (hBu : (β.filter (G.Adj u)).card = 1) (hBw : (β.filter (G.Adj w)).card = 1)
    (hdisj : Disjoint (β.filter (G.Adj u)) (β.filter (G.Adj w))) : False := by
  subst hk4
  have hcβ := h.cardβ
  have hcα := h.cardα
  have hcSu := card_S h u
  have hcSw := card_S h w
  rw [← hHeq] at hcSw
  -- `uv` and `wv` are red
  have huv : G.Adj u v := (h.five (Finset.mem_union_right X hu)).2.2 (by omega)
  have hwv : G.Adj w v := (h.five (Finset.mem_union_right X hw)).2.2 (by omega)
  -- the third vertex `z` of `U`
  obtain ⟨z, hz⟩ : ((U.erase u).erase w).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huw.symm, hw⟩),
      Finset.card_erase_of_mem hu, h.cardU]
    norm_num
  simp only [Finset.mem_erase] at hz
  obtain ⟨hzw, hzu, hzU⟩ := hz
  -- `β ⊆ S u ∪ S w`
  have hβeq : β.filter (G.Adj u) ∪ β.filter (G.Adj w) = β :=
    Finset.eq_of_subset_of_card_le
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (by rw [Finset.card_union_of_disjoint hdisj]; omega)
  have hβsub : ∀ x ∈ β, x ∈ S G α β u ∨ x ∈ S G α β w := by
    intro x hx
    rw [← hβeq, Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hx
    rcases hx with hx | hx
    · exact Or.inl (mem_S.mpr ⟨Or.inr hx.1, hx.2⟩)
    · exact Or.inr (mem_S.mpr ⟨Or.inr hx.1, hx.2⟩)
  -- elements of `S u \ S w` lie in `S u ∩ β`, and symmetrically
  have honlyu : ∀ x, x ∈ S G α β u → x ∉ S G α β w → x ∈ β.filter (G.Adj u) := by
    intro x hxu hxw
    rw [mem_S] at hxu
    rcases hxu.1 with hα | hβ
    · exfalso
      have : x ∈ H G α w := hHeq ▸ mem_H.mpr ⟨hα, hxu.2⟩
      exact hxw (mem_S.mpr ⟨Or.inl hα, (mem_H.mp this).2⟩)
    · exact Finset.mem_filter.mpr ⟨hβ, hxu.2⟩
  have honlyw : ∀ x, x ∈ S G α β w → x ∉ S G α β u → x ∈ β.filter (G.Adj w) := by
    intro x hxw hxu
    rw [mem_S] at hxw
    rcases hxw.1 with hα | hβ
    · exfalso
      have : x ∈ H G α u := hHeq ▸ mem_H.mpr ⟨hα, hxw.2⟩
      exact hxu (mem_S.mpr ⟨Or.inl hα, (mem_H.mp this).2⟩)
    · exact Finset.mem_filter.mpr ⟨hβ, hxw.2⟩
  -- `T = S z ∩ (S u ∪ S w)` has at most one element
  have hT : (S G α β z ∩ (S G α β u ∪ S G α β w)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_inter, Finset.mem_union] at hx hy
    by_contra hne
    have h1 : ¬(x ∈ S G α β u ∧ y ∈ S G α β w) := fun ⟨a, b⟩ =>
      hex_contra h hu hw hzU huw hzu hzw huv hwv hx.1 a hy.1 b hne
    have h2 : ¬(y ∈ S G α β u ∧ x ∈ S G α β w) := fun ⟨a, b⟩ =>
      hex_contra h hu hw hzU huw hzu hzw huv hwv hy.1 a hx.1 b (Ne.symm hne)
    have h3 : ¬(x ∈ S G α β u ∧ x ∉ S G α β w ∧ y ∈ S G α β u ∧ y ∉ S G α β w) :=
      fun ⟨a, b, c, d⟩ =>
        hne (Finset.card_le_one.mp hBu.le x (honlyu x a b) y (honlyu y c d))
    have h4 : ¬(x ∈ S G α β w ∧ x ∉ S G α β u ∧ y ∈ S G α β w ∧ y ∉ S G α β u) :=
      fun ⟨a, b, c, d⟩ =>
        hne (Finset.card_le_one.mp hBw.le x (honlyw x a b) y (honlyw y c d))
    tauto
  -- the rest of `S z` lies in `α \ H u`, which has two elements
  have hHsub : H G α u ⊆ α := Finset.filter_subset _ _
  have hE : (α \ H G α u).card = 2 := by
    rw [Finset.card_sdiff_of_subset hHsub]; omega
  have hrest : S G α β z \ (S G α β u ∪ S G α β w) ⊆ α \ H G α u := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_union] at hx
    obtain ⟨hxz, hxn⟩ := hx
    rw [Finset.mem_sdiff]
    rcases (mem_S.mp hxz).1 with hα | hβ
    · refine ⟨hα, fun hH => hxn (Or.inl ?_)⟩
      exact mem_S.mpr ⟨Or.inl hα, (mem_H.mp hH).2⟩
    · exact (hxn (hβsub x hβ)).elim
  have hSz := (h.five (Finset.mem_union_right X hzU)).1
  have hsplit := Finset.card_sdiff_add_card_inter (S G α β z) (S G α β u ∪ S G α β w)
  have hrestc := Finset.card_le_card hrest
  have hresteq : S G α β z \ (S G α β u ∪ S G α β w) = α \ H G α u :=
    Finset.eq_of_subset_of_card_le hrest (by omega)
  -- hence `α \ H u ⊆ H z`
  have hEHz : α \ H G α u ⊆ H G α z := by
    intro x hx
    have hxα := (Finset.mem_sdiff.mp hx).1
    rw [← hresteq] at hx
    exact mem_H.mpr ⟨hxα, (mem_S.mp (Finset.mem_sdiff.mp hx).1).2⟩
  have hHz2 : 2 ≤ (H G α z).card := hE ▸ Finset.card_le_card hEHz
  obtain ⟨e, he⟩ : (α \ H G α u).Nonempty := by
    rw [← Finset.card_pos]; omega
  -- the single element `r` of `T`
  obtain ⟨r, hr⟩ : (S G α β z ∩ (S G α β u ∪ S G α β w)).Nonempty := by
    rw [← Finset.card_pos]; omega
  rw [Finset.mem_inter, Finset.mem_union] at hr
  have fin : ∀ y ∈ U, z ≠ y → H G α y = H G α u → r ∈ S G α β y → False := by
    intro y hy hzy hHy hry
    rcases (mem_S.mp hry).1 with hα | hβ
    · have hR := (h.R2 hzU hy hzy hr.1 hry hα hHz2 (by rw [hHy]; omega)).1
      have : e ∈ H G α u := by
        rw [← hHy, ← hR]
        exact hEHz he
      exact (Finset.mem_sdiff.mp he).2 this
    · have hR := (h.R1 hzU hy hzy hr.1 hry hβ).2
      omega
  rcases hr.2 with hru | hrw
  · exact fin u hu hzu rfl hru
  · exact fin w hw hzw hHeq.symm hrw

/-- Step 6, Claim 3: distinct non-singletons `u, w ∈ U` have disjoint sets `S u`, `S w`. -/
theorem claim3 (h : Core G k v X U α β) {u w : V} (hu : u ∈ U) (hw : w ∈ U) (huw : u ≠ w)
    (hsu : (H G α u).card ≠ 1) (hsw : (H G α w).card ≠ 1) :
    Disjoint (S G α β u) (S G α β w) := by
  rw [Finset.disjoint_left]
  intro t htu htw
  obtain ⟨hSu, hHu, -⟩ := h.five (Finset.mem_union_right X hu)
  obtain ⟨hSw, hHw, -⟩ := h.five (Finset.mem_union_right X hw)
  have hu2 : 2 ≤ (H G α u).card := by
    have := hHu.card_pos
    omega
  have hw2 : 2 ≤ (H G α w).card := by
    have := hHw.card_pos
    omega
  have hnoβ : ∀ p ∈ β, p ∈ S G α β u → p ∈ S G α β w → False := fun p hp h1 h2 =>
    hsu (h.R1 hu hw huw h1 h2 hp).2
  have htα : t ∈ α := by
    rcases (mem_S.mp htu).1 with h1 | h1
    · exact h1
    · exact (hnoβ t h1 htu htw).elim
  obtain ⟨hHeq, hH2⟩ := h.R2 hu hw huw htu htw htα hu2 hw2
  have hH2w : (H G α w).card = 2 := hHeq ▸ hH2
  have hdisj : Disjoint (β.filter (G.Adj u)) (β.filter (G.Adj w)) := by
    rw [Finset.disjoint_left]
    intro p hpu hpw
    rw [Finset.mem_filter] at hpu hpw
    exact hnoβ p hpu.1 (mem_S.mpr ⟨Or.inr hpu.1, hpu.2⟩) (mem_S.mpr ⟨Or.inr hpw.1, hpw.2⟩)
  have hcu := card_S h u
  have hcw := card_S h w
  have hun : (β.filter (G.Adj u) ∪ β.filter (G.Adj w)).card ≤ β.card :=
    Finset.card_le_card
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [Finset.card_union_of_disjoint hdisj] at hun
  have hcβ := h.cardβ
  have hk := h.hk
  exact claim3_k4 h hu hw huw (by omega) hHeq hH2 (by omega) (by omega) hdisj

end Core

end RamseyHexagon
