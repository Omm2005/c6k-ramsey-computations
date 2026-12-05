import RamseyHexagon.Copy
import RamseyHexagon.LowerBound
import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Existence of Ramsey numbers

`ramseyNumber H` is defined as an `sInf`, and `sInf ∅ = 0` in `ℕ`. To turn the
non-existence statement `lemma_2_5` into the numerical bound `2k + 5 ≤ R(C₆ᵏ)` we need to
know that `RamseyProp H N` holds for *some* `N`. We prove the finite two-colour Ramsey
theorem (with the bound `R(s, t) ≤ 2 ^ (s + t)`, a weak form of the Erdős–Szekeres bound
`R(s, t) ≤ C(s + t - 2, s - 1)`) and deduce that every
finite graph has a Ramsey number.
-/

namespace RamseyHexagon

open SimpleGraph Finset

namespace ExistenceAux

/-- Two-colour Ramsey theorem for cliques, inside a finset: if `S` has at least `2 ^ (s + t)`
elements, then `S` contains an `s`-clique of `G` or a `t`-clique of `Gᶜ`. -/
theorem ramsey_finset {V : Type*} (G : SimpleGraph V) (s : ℕ) :
    ∀ (t : ℕ) (S : Finset V), 2 ^ (s + t) ≤ S.card →
      (∃ A ⊆ S, G.IsNClique s A) ∨ (∃ B ⊆ S, Gᶜ.IsNClique t B) := by
  classical
  induction s with
  | zero => exact fun _ _ _ => Or.inl ⟨∅, empty_subset _, isNClique_empty.2 rfl⟩
  | succ s ihs =>
    intro t
    induction t with
    | zero => exact fun _ _ => Or.inr ⟨∅, empty_subset _, isNClique_empty.2 rfl⟩
    | succ t iht =>
      intro S hS
      have hpos : 0 < S.card := lt_of_lt_of_le (Nat.two_pow_pos _) hS
      obtain ⟨v, hv⟩ := card_pos.1 hpos
      set R := (S.erase v).filter (fun w => G.Adj v w) with hR
      set B := (S.erase v).filter (fun w => ¬G.Adj v w) with hB
      have hsum : R.card + B.card = S.card - 1 := by
        rw [hR, hB, card_filter_add_card_filter_not, card_erase_of_mem hv]
      have hRS : R ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
      have hBS : B ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
      have hpow : 2 ^ (s + 1 + (t + 1)) = 2 ^ (s + (t + 1)) + 2 ^ (s + 1 + t) := by
        have h1 : s + 1 + (t + 1) = (s + (t + 1)) + 1 := by omega
        have h2 : s + 1 + t = s + (t + 1) := by omega
        rw [h1, h2, pow_succ]; ring
      by_cases hRc : 2 ^ (s + (t + 1)) ≤ R.card
      · rcases ihs (t + 1) R hRc with ⟨A, hA, hAc⟩ | ⟨C, hC, hCc⟩
        · left
          refine ⟨insert v A, insert_subset hv (hA.trans hRS), hAc.insert fun b hb => ?_⟩
          exact (mem_filter.1 (hA hb)).2
        · exact Or.inr ⟨C, hC.trans hRS, hCc⟩
      · have hBc : 2 ^ (s + 1 + t) ≤ B.card := by omega
        rcases iht B hBc with ⟨A, hA, hAc⟩ | ⟨C, hC, hCc⟩
        · exact Or.inl ⟨A, hA.trans hBS, hAc⟩
        · right
          refine ⟨insert v C, insert_subset hv (hC.trans hBS), hCc.insert fun b hb => ?_⟩
          have hb' := mem_filter.1 (hC hb)
          exact (compl_adj G v b).2 ⟨fun h => (mem_erase.1 hb'.1).1 h.symm, hb'.2⟩

end ExistenceAux

/-- Ramsey's theorem for two colours: every red/blue colouring of a large enough complete
graph contains a monochromatic `K_m`. -/
theorem ramseyProp_top (m : ℕ) : RamseyProp (⊤ : SimpleGraph (Fin m)) (4 ^ m) := by
  intro G
  have hcard : 2 ^ (m + m) ≤ (univ : Finset (Fin (4 ^ m))).card := by
    rw [card_univ, Fintype.card_fin, ← two_mul, pow_mul]; norm_num
  rcases ExistenceAux.ramsey_finset G m m univ hcard with ⟨A, -, hA⟩ | ⟨B, -, hB⟩
  · exact Or.inl ((not_cliqueFree_iff_top_isContained m).1 fun h => h A hA)
  · exact Or.inr ((not_cliqueFree_iff_top_isContained m).1 fun h => h B hB)

/-- Every finite graph has a (finite) Ramsey number. -/
theorem exists_ramseyProp {W : Type*} [Fintype W] (H : SimpleGraph W) : ∃ N, RamseyProp H N := by
  refine ⟨4 ^ Fintype.card W, fun G => ?_⟩
  have hH : H ⊑ (⊤ : SimpleGraph (Fin (Fintype.card W))) :=
    isContained_top_iff.2 ⟨(Fintype.equivFin W).toEmbedding⟩
  rcases ramseyProp_top (Fintype.card W) G with h | h
  · exact Or.inl (hH.trans h)
  · exact Or.inr (hH.trans h)

theorem ramseyProp_ramseyNumber {W : Type*} [Fintype W] (H : SimpleGraph W) :
    RamseyProp H (ramseyNumber H) :=
  Nat.sInf_mem (exists_ramseyProp H)

/-- Lemma 2.5 ([LK26, Theorem 3.6]), numerical form: `R(C₆ᵏ) ≥ 2k + 5` (the paper states it
for `k ≥ 1`; it holds for every `k`). -/
theorem lemma_2_5_le (k : ℕ) : 2 * k + 5 ≤ ramseyNumber (C6k k) := by
  by_contra h
  exact lemma_2_5 k ((ramseyProp_ramseyNumber (C6k k)).mono (by omega))

end RamseyHexagon
