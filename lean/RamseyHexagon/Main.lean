import RamseyHexagon.Copy
import RamseyHexagon.LowerBound
import RamseyHexagon.Balanced
import RamseyHexagon.Unbalanced

/-!
# The Main Theorem: `R(C₆ᵏ) = 2k + 5` for every even `k ≥ 4`

The proof of the upper bound does not use the parity of `k`, so we prove `R(C₆ᵏ) = 2k + 5` for
every `k ≥ 4` (`ramseyNumber_C6k`) and deduce the statement of Theorem 1.1
(`ramseyNumber_C6k_of_even`).
-/

namespace RamseyHexagon

open SimpleGraph

/-- Upper bound: every red/blue colouring of `K_{2k+5}` contains a monochromatic `C₆ᵏ`. -/
theorem ramseyProp_C6k (k : ℕ) (hk : 4 ≤ k) : RamseyProp (C6k k) (2 * k + 5) := by
  intro G
  classical
  have hV : Fintype.card (Fin (2 * k + 5)) = 2 * k + 5 := Fintype.card_fin _
  by_cases hbal : ∀ x, G.degree x = k + 2
  · -- balanced colouring: Lemma 3.1
    rcases lemma_3_1 G k (by omega) hV hbal ⟨0, by omega⟩ with h | h
    · exact Or.inl h.isContained
    · exact Or.inr h.isContained
  · -- unbalanced colouring: Lemma 4.1
    push Not at hbal
    obtain ⟨x, hx⟩ := hbal
    have hsum : G.degree x + Gᶜ.degree x = 2 * k + 4 := by
      have h1 := G.degree_lt_card_verts x
      rw [degree_compl]
      rw [hV] at h1 ⊢
      omega
    rcases Nat.lt_or_gt_of_ne hx with hlt | hgt
    · obtain ⟨y, hy⟩ := lemma_4_1 Gᶜ k hk hV x (by omega)
      rw [compl_compl] at hy
      rcases hy with h | h
      · exact Or.inr h.isContained
      · exact Or.inl h.isContained
    · obtain ⟨y, hy⟩ := lemma_4_1 G k hk hV x (by omega)
      rcases hy with h | h
      · exact Or.inl h.isContained
      · exact Or.inr h.isContained

/-- `R(C₆ᵏ) = 2k + 5` for every `k ≥ 4`. -/
theorem ramseyNumber_C6k (k : ℕ) (hk : 4 ≤ k) : ramseyNumber (C6k k) = 2 * k + 5 :=
  ramseyNumber_eq_of (n := 2 * k + 4) (ramseyProp_C6k k hk) (lemma_2_5 k)

/-- **Theorem 1.1 (Main Theorem).** For every even integer `k ≥ 4`, `R(C₆ᵏ) = 2k + 5`. -/
theorem ramseyNumber_C6k_of_even (k : ℕ) (hk : 4 ≤ k) (_hev : Even k) :
    ramseyNumber (C6k k) = 2 * k + 5 :=
  ramseyNumber_C6k k hk

end RamseyHexagon
