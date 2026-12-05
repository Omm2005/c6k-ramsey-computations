import RamseyHexagon.Basic
import Mathlib.Data.Fin.VecNotation

/-!
# From `HasC6kAt` to Mathlib copies, and basic facts about Ramsey numbers
-/

namespace RamseyHexagon

open SimpleGraph Finset

namespace CopyAux

/-- The cycle edges of `C₆ᵏ`, as a decidable fact about `Fin 6`. -/
theorem cycle_adj_iff {k : ℕ} (i j : Fin 6) :
    (C6k k).Adj (.inl i) (.inl j) ↔ (cycleGraph 6).Adj i j := Iff.rfl

end CopyAux

/-- A concrete copy of `C₆ᵏ` (`HasC6kAt`) is a copy in the sense of Mathlib (`⊑`). -/
theorem HasC6kAt.isContained {V : Type*} {G : SimpleGraph V} {k : ℕ} {x : V}
    (h : HasC6kAt G k x) : C6k k ⊑ G := by
  classical
  obtain ⟨x1, x2, x3, x4, x5, hx, S, hS, hSx⟩ := h
  obtain ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := hx.ne
  let e : Fin k ↪ V :=
    (Fin.castLEEmb hS).trans (S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _))
  have he : ∀ j, e j ∈ S := fun j => (S.equivFin.symm _).2
  let c : Fin 6 → V := ![x, x1, x2, x3, x4, x5]
  let f : Fin 6 ⊕ Fin k → V := Sum.elim c e
  have hf : Function.Injective f := by
    rintro (i | i) (j | j) hij
    · simp only [f, Sum.elim_inl, c] at hij
      congr 1
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;>
        first
        | exact absurd hij ‹_›
        | exact absurd hij.symm ‹_›
    · exfalso
      simp only [f, Sum.elim_inl, Sum.elim_inr, c] at hij
      obtain ⟨hadj, hnot⟩ := hSx _ (he j)
      rw [← hij] at hadj hnot
      fin_cases i <;> simp at hadj hnot
    · exfalso
      simp only [f, Sum.elim_inl, Sum.elim_inr, c] at hij
      obtain ⟨hadj, hnot⟩ := hSx _ (he i)
      rw [hij] at hadj hnot
      fin_cases j <;> simp at hadj hnot
    · simp only [f, Sum.elim_inr] at hij
      rw [e.injective hij]
  rw [isContained_iff_exists_le_comap]
  refine ⟨⟨f, hf⟩, ?_⟩
  rintro (i | i) (j | j) hij
  · rw [CopyAux.cycle_adj_iff, cycleGraph_adj] at hij
    simp only [comap_adj, Function.Embedding.coeFn_mk, f, Sum.elim_inl, c]
    have a := hx.a01; have b := hx.a12; have c' := hx.a23; have d := hx.a34
    have e' := hx.a45; have g := hx.a50
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val, Matrix.cons_val_zero,
          Matrix.cons_val_one, Fin.reduceFinMk]
        first
        | assumption
        | exact SimpleGraph.Adj.symm ‹_›
  · simp only [comap_adj, Function.Embedding.coeFn_mk, f, Sum.elim_inl, Sum.elim_inr]
    change i = 0 at hij
    subst hij
    exact (hSx _ (he j)).1
  · simp only [comap_adj, Function.Embedding.coeFn_mk, f, Sum.elim_inl, Sum.elim_inr]
    change j = 0 at hij
    subst hij
    exact (hSx _ (he i)).1.symm
  · exact hij.elim

/-- The Ramsey property is upward closed. -/
theorem RamseyProp.mono {W : Type*} {H : SimpleGraph W} {N M : ℕ} (h : RamseyProp H N)
    (hNM : N ≤ M) : RamseyProp H M := by
  intro G'
  let φ : Fin N ↪ Fin M := Fin.castLEEmb hNM
  rcases h (G'.comap φ) with hH | hH
  · left
    rw [isContained_iff_exists_le_comap] at hH ⊢
    obtain ⟨g, hg⟩ := hH
    exact ⟨g.trans φ, fun a b hab => hg hab⟩
  · right
    rw [isContained_iff_exists_le_comap] at hH ⊢
    obtain ⟨g, hg⟩ := hH
    refine ⟨g.trans φ, fun a b hab => ?_⟩
    have := hg hab
    simp only [comap_adj, compl_adj, Function.Embedding.trans_apply] at this ⊢
    exact ⟨fun hc => this.1 (φ.injective hc), this.2⟩

/-- If `RamseyProp H (n + 1)` holds but `RamseyProp H n` fails, then `R(H) = n + 1`. -/
theorem ramseyNumber_eq_of {W : Type*} {H : SimpleGraph W} {n : ℕ}
    (h1 : RamseyProp H (n + 1)) (h2 : ¬RamseyProp H n) : ramseyNumber H = n + 1 := by
  refine le_antisymm (Nat.sInf_le h1) (le_csInf ⟨_, h1⟩ fun m hm => ?_)
  by_contra hlt
  exact h2 (RamseyProp.mono hm (by omega))

end RamseyHexagon
