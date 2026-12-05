import RamseyHexagon.Defs

/-!
# Basic API for hexagons and copies of `C₆ᵏ`

* `IsHex.rotate`, `IsHex.reverse`, `IsHex.mk'`: manipulating hexagons.
* `hasC6kAt_of_hex` (Observation 2.1) and its contrapositive `card_lt_of_not_hasC6kAt`.
* `hasC6kAt_of_good`: a hexagon through `x` that meets a set `A ⊆ N(x)` with `|A| ≥ k + 3`
  in at most three vertices yields a copy of `C₆ᵏ` centred at `x`.
-/

namespace RamseyHexagon

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V} {x0 x1 x2 x3 x4 x5 : V}

namespace IsHex

/-- Build a hexagon from the fifteen inequalities and six adjacencies. -/
theorem mk' (h01 : x0 ≠ x1) (h02 : x0 ≠ x2) (h03 : x0 ≠ x3) (h04 : x0 ≠ x4) (h05 : x0 ≠ x5)
    (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h15 : x1 ≠ x5)
    (h23 : x2 ≠ x3) (h24 : x2 ≠ x4) (h25 : x2 ≠ x5)
    (h34 : x3 ≠ x4) (h35 : x3 ≠ x5) (h45 : x4 ≠ x5)
    (a01 : G.Adj x0 x1) (a12 : G.Adj x1 x2) (a23 : G.Adj x2 x3) (a34 : G.Adj x3 x4)
    (a45 : G.Adj x4 x5) (a50 : G.Adj x5 x0) : IsHex G x0 x1 x2 x3 x4 x5 where
  nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
      not_or, not_false_eq_true, and_true]
    exact ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩
  a01 := a01
  a12 := a12
  a23 := a23
  a34 := a34
  a45 := a45
  a50 := a50

/-- The fifteen inequalities of a hexagon. -/
theorem ne (h : IsHex G x0 x1 x2 x3 x4 x5) :
    x0 ≠ x1 ∧ x0 ≠ x2 ∧ x0 ≠ x3 ∧ x0 ≠ x4 ∧ x0 ≠ x5 ∧
    x1 ≠ x2 ∧ x1 ≠ x3 ∧ x1 ≠ x4 ∧ x1 ≠ x5 ∧
    x2 ≠ x3 ∧ x2 ≠ x4 ∧ x2 ≠ x5 ∧
    x3 ≠ x4 ∧ x3 ≠ x5 ∧ x4 ≠ x5 := by
  have := h.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, or_false,
    not_or] at this
  tauto

/-- Rotating a hexagon. -/
theorem rotate (h : IsHex G x0 x1 x2 x3 x4 x5) : IsHex G x1 x2 x3 x4 x5 x0 := by
  obtain ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := h.ne
  exact mk' h12 h13 h14 h15 h01.symm h23 h24 h25 h02.symm h34 h35 h03.symm h45 h04.symm
    h05.symm h.a12 h.a23 h.a34 h.a45 h.a50 h.a01

/-- Reversing a hexagon. -/
theorem reverse (h : IsHex G x0 x1 x2 x3 x4 x5) : IsHex G x0 x5 x4 x3 x2 x1 := by
  obtain ⟨h01, h02, h03, h04, h05, h12, h13, h14, h15, h23, h24, h25, h34, h35, h45⟩ := h.ne
  exact mk' h05 h04 h03 h02 h01 h45.symm h35.symm h25.symm h15.symm h34.symm h24.symm
    h14.symm h23.symm h13.symm h12.symm h.a50.symm h.a45.symm h.a34.symm h.a23.symm h.a12.symm
    h.a01.symm

end IsHex

variable [DecidableEq V]

/-- Fact (F) of the paper: two nonempty sets `P₁, P₂` admit distinct elements `p₁ ∈ P₁` and
`p₂ ∈ P₂` unless `P₁ = P₂` and `|P₁| = 1`. -/
theorem fact_F {P Q : Finset V} (hP : P.Nonempty) (hQ : Q.Nonempty) :
    (∃ p ∈ P, ∃ q ∈ Q, p ≠ q) ∨ (P = Q ∧ P.card = 1) := by
  by_cases hex : ∃ p ∈ P, ∃ q ∈ Q, p ≠ q
  · exact Or.inl hex
  · right
    have hall : ∀ p ∈ P, ∀ q ∈ Q, p = q := by
      intro p hp q hq
      by_contra hne
      exact hex ⟨p, hp, q, hq, hne⟩
    obtain ⟨x, hx⟩ := hP
    obtain ⟨y, hy⟩ := hQ
    have hxy : x = y := hall x hx y hy
    have hPx : P = {x} := by
      ext p
      simp only [Finset.mem_singleton]
      exact ⟨fun hp => (hall p hp y hy).trans hxy.symm, fun hp => hp ▸ hx⟩
    have hQx : Q = {x} := by
      ext q
      simp only [Finset.mem_singleton]
      exact ⟨fun hq => (hall x hx q hq).symm, fun hq => by rw [hq, hxy]; exact hy⟩
    exact ⟨hPx.trans hQx.symm, by rw [hPx]; simp⟩

/-- Observation 2.1: a hexagon `x₀ … x₅` together with `k` neighbours of `x₀` off the hexagon
gives a copy of `C₆ᵏ` centred at `x₀`. -/
theorem hasC6kAt_of_hex {k : ℕ} (h : IsHex G x0 x1 x2 x3 x4 x5) (T : Finset V)
    (hT : ∀ y ∈ T, G.Adj x0 y) (hk : k ≤ (T \ {x1, x2, x3, x4, x5}).card) :
    HasC6kAt G k x0 := by
  refine ⟨x1, x2, x3, x4, x5, h, T \ {x1, x2, x3, x4, x5}, hk, fun y hy => ?_⟩
  rw [Finset.mem_sdiff] at hy
  refine ⟨hT y hy.1, ?_⟩
  simpa using hy.2

/-- Contrapositive of Observation 2.1. -/
theorem card_lt_of_not_hasC6kAt {k : ℕ} (hno : ¬HasC6kAt G k x0)
    (h : IsHex G x0 x1 x2 x3 x4 x5) (T : Finset V) (hT : ∀ y ∈ T, G.Adj x0 y) :
    (T \ {x1, x2, x3, x4, x5}).card < k := by
  by_contra hk
  exact hno (hasC6kAt_of_hex h T hT (not_lt.mp hk))

/-- A *good* hexagon: a hexagon through `x₀` meeting a set `A ⊆ N(x₀)` with `|A| ≥ k + 3`
in at most three vertices gives a copy of `C₆ᵏ` centred at `x₀`. -/
theorem hasC6kAt_of_good {k : ℕ} {A : Finset V} (hA : ∀ a ∈ A, G.Adj x0 a)
    (hAcard : k + 3 ≤ A.card) (h : IsHex G x0 x1 x2 x3 x4 x5)
    (hgood : (({x1, x2, x3, x4, x5} : Finset V) ∩ A).card ≤ 3) : HasC6kAt G k x0 := by
  refine hasC6kAt_of_hex h A hA ?_
  have := Finset.card_sdiff_add_card_inter A ({x1, x2, x3, x4, x5} : Finset V)
  rw [Finset.inter_comm] at this
  omega

end RamseyHexagon
