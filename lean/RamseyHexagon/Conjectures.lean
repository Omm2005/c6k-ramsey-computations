import RamseyHexagon.Copy
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# The Low–Kapbasov star conjecture fails for `n = 6` and even `k ≥ 4`

Corollary 1.2 of the paper: "Conjecture 4.2 of [LK26] is false for `n = 6` and every even
`k ≥ 4`." Low and Kapbasov conjectured `R(C₆ᵏ) = R(K_{1,k+3})` for `k ≥ 3`. By Harary's
formula `R(K_{1,k+3}) = 2k + 6` when `k + 3` is odd, "whereas Theorem 1.1 gives `2k + 5`".

For the corollary only `R(K_{1,k+3}) ≠ 2k + 5` (for even `k`) is needed, and this file proves
exactly that. The colouring witnessing it is the circulant graph on `ℤ/(2k+5)` joining two
residues at cyclic distance at most `m = k/2 + 1`. It is `(k+2)`-regular, and so is its
complement. Hence no vertex has `k + 3` neighbours of one colour: the paper calls such a
colouring *balanced*.
-/

namespace RamseyHexagon

open SimpleGraph Finset

/-- The star `K_{1,m}`, as Mathlib's complete bipartite graph. -/
abbrev starGraph (m : ℕ) : SimpleGraph (Fin 1 ⊕ Fin m) := completeBipartiteGraph (Fin 1) (Fin m)

namespace StarAux

/-- For distinct `a b : Fin n`, the two cyclic differences `a - b` and `b - a` are positive and
sum to `n`. -/
theorem sub_val_add {n : ℕ} {a b : Fin n} (h : a ≠ b) :
    (a - b).val + (b - a).val = n ∧ 0 < (a - b).val := by
  have hv : a.val ≠ b.val := Fin.val_ne_of_ne h
  rcases Nat.lt_or_gt_of_ne hv with hlt | hlt
  · have h1 := Fin.coe_sub_iff_lt.mpr (show a < b from hlt)
    have h2 := Fin.coe_sub_iff_le.mpr (show a ≤ b from Fin.le_of_lt hlt)
    have := b.isLt
    omega
  · have h1 := Fin.coe_sub_iff_le.mpr (show b ≤ a from Fin.le_of_lt hlt)
    have h2 := Fin.coe_sub_iff_lt.mpr (show b < a from hlt)
    have := a.isLt
    omega

/-- Translation by `-c` is injective on `Fin n` (stated on values). -/
theorem sub_val_inj {n : ℕ} {x y c : Fin n} (h : (x - c).val = (y - c).val) : x = y := by
  apply Fin.ext
  have hx := x.isLt
  have hy := y.isLt
  rcases le_or_gt c x with hcx | hcx <;> rcases le_or_gt c y with hcy | hcy
  · rw [Fin.coe_sub_iff_le.mpr hcx, Fin.coe_sub_iff_le.mpr hcy] at h
    have := Fin.le_def.mp hcx; have := Fin.le_def.mp hcy; omega
  · rw [Fin.coe_sub_iff_le.mpr hcx, Fin.coe_sub_iff_lt.mpr hcy] at h
    have := Fin.le_def.mp hcx; have := Fin.lt_def.mp hcy; have := c.isLt; omega
  · rw [Fin.coe_sub_iff_lt.mpr hcx, Fin.coe_sub_iff_le.mpr hcy] at h
    have := Fin.lt_def.mp hcx; have := Fin.le_def.mp hcy; have := c.isLt; omega
  · rw [Fin.coe_sub_iff_lt.mpr hcx, Fin.coe_sub_iff_lt.mpr hcy] at h
    have := Fin.lt_def.mp hcx; have := Fin.lt_def.mp hcy; omega

/-- The circulant red graph on `Fin n`: `i ≠ j` are joined when their cyclic distance is at
most `m`. -/
def circulant (n m : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun i j => (i - j).val ≤ m

/-- A copy of `K_{1,s}` in `H` gives a centre `c` and `s` distinct vertices adjacent to `c`. -/
theorem star_nbrs {V : Type*} {H : SimpleGraph V} {s : ℕ} (h : starGraph s ⊑ H) :
    ∃ c : V, ∃ g : Fin s → V, Function.Injective g ∧ ∀ j, H.Adj c (g j) := by
  rw [isContained_iff_exists_le_comap] at h
  obtain ⟨f, hf⟩ := h
  refine ⟨f (.inl 0), fun j => f (.inr j), fun a b hab => Sum.inr_injective (f.injective hab),
    fun j => ?_⟩
  have := hf (show (starGraph s).Adj (.inl 0) (.inr j) by simp)
  simpa using this

/-- Pigeonhole: `s` distinct vertices whose cyclic differences from `c` all lie in a set of
natural numbers of size `< s` is impossible. -/
theorem no_inj {n s : ℕ} {c : Fin n} {g : Fin s → Fin n} (hg : Function.Injective g)
    (T : Finset ℕ) (hT : T.card < s) (hmem : ∀ j, (g j - c).val ∈ T) : False := by
  have := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin s))) (t := T)
    (fun j => (g j - c).val) (fun j _ => hmem j)
    (fun a _ b _ hab => hg (sub_val_inj hab))
  simp at this
  omega

end StarAux

open StarAux

/-- For even k some colouring of K_{2k+5} has no monochromatic K_{1,k+3}: a (k+2)-regular red
graph, whose complement is also (k+2)-regular.

This is the fact behind Corollary 1.2 of the paper (with `n = 6`): the red graph is the
circulant graph on `ℤ/(2k+5)` joining residues at cyclic distance at most `k/2 + 1`. Each
vertex `c` sees red exactly the differences `d` with `1 ≤ d ≤ k/2+1` or `2k+5-(k/2+1) ≤ d`,
and blue exactly those with `k/2+2 ≤ d ≤ 2k+3-k/2`: `k + 2` of each. -/
theorem not_ramseyProp_star (k : ℕ) (hk : Even k) : ¬RamseyProp (starGraph (k + 3)) (2 * k + 5) := by
  obtain ⟨t, rfl⟩ := hk
  intro hR
  rcases hR (circulant (2 * (t + t) + 5) (t + 1)) with h | h
  · obtain ⟨c, g, hg, hadj⟩ := star_nbrs h
    refine no_inj (c := c) hg (Finset.Icc 1 (t + 1) ∪ Finset.Icc (2 * (t + t) + 5 - (t + 1))
      (2 * (t + t) + 4)) ?_ fun j => ?_
    · refine lt_of_le_of_lt (Finset.card_union_le _ _) ?_
      simp only [Nat.card_Icc]
      omega
    · have hj := hadj j
      simp only [circulant, fromRel_adj] at hj
      obtain ⟨hne, hr⟩ := hj
      obtain ⟨hs, hpos⟩ := sub_val_add (Ne.symm hne)
      simp only [Finset.mem_union, Finset.mem_Icc]
      omega
  · obtain ⟨c, g, hg, hadj⟩ := star_nbrs h
    refine no_inj (c := c) hg (Finset.Icc (t + 2) (2 * (t + t) + 5 - (t + 2))) ?_ fun j => ?_
    · simp only [Nat.card_Icc]
      omega
    · have hj := hadj j
      simp only [circulant, compl_adj, fromRel_adj] at hj
      obtain ⟨hne, hr⟩ := hj
      obtain ⟨hs, hpos⟩ := sub_val_add (Ne.symm hne)
      simp only [Finset.mem_Icc]
      omega

/-- For even `k`, `R(K_{1,k+3}) ≠ 2k + 5`: the value predicted for `R(C₆ᵏ)` by Conjecture 4.2
of Low and Kapbasov differs from the value `2k + 5` of the main theorem (Corollary 1.2 of the
paper). -/
theorem ramseyNumber_star_ne (k : ℕ) (hk : Even k) : ramseyNumber (starGraph (k + 3)) ≠ 2 * k + 5 := by
  intro h
  have hne : {N | RamseyProp (starGraph (k + 3)) N}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    unfold ramseyNumber at h
    rw [hemp, Nat.sInf_empty] at h
    omega
  have hmem := Nat.sInf_mem hne
  change RamseyProp _ (ramseyNumber _) at hmem
  rw [h] at hmem
  exact not_ramseyProp_star k hk hmem

end RamseyHexagon
