import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions: the graph `C₆ᵏ` and diagonal Ramsey numbers

This file fixes the objects that appear in the statement of the main theorem
(`RamseyHexagon.ramseyNumber_C6k`):

* `C6k k` — the 6-cycle with `k` pendant edges at one cycle vertex (the *centre*);
* `RamseyProp H N` — every red/blue colouring of the edges of `K_N` contains a
  monochromatic copy of `H`;
* `ramseyNumber H` — the least such `N`.

A red/blue colouring of the edges of the complete graph on a vertex type `V` is
encoded by its red graph `G : SimpleGraph V`; the blue graph is then the complement `Gᶜ`.
Copies are subgraphs, not necessarily induced: `H ⊑ G` is Mathlib's
`SimpleGraph.IsContained`, i.e. there is an injective graph homomorphism `H → G`.

It also defines the concrete predicates `IsHex` and `HasC6kAt` used in the combinatorial
part of the proof.
-/

namespace RamseyHexagon

open SimpleGraph

/-- The graph `C₆ᵏ`. Its vertex type is `Fin 6 ⊕ Fin k`. The vertices `inl 0, …, inl 5`
form a 6-cycle (Mathlib's `cycleGraph 6`), and each of the `k` vertices `inr j` is joined
only to the centre `inl 0`. -/
def C6k (k : ℕ) : SimpleGraph (Fin 6 ⊕ Fin k) where
  Adj
    | .inl i, .inl j => (cycleGraph 6).Adj i j
    | .inl i, .inr _ => i = 0
    | .inr _, .inl j => j = 0
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (i | i) (j | j) h
    · exact SimpleGraph.Adj.symm h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (i | i) h
    · exact SimpleGraph.irrefl _ h
    · exact h⟩

/-- `RamseyProp H N`: every red/blue colouring of the edges of the complete graph `K_N`
(vertex set `Fin N`, red graph `G`, blue graph `Gᶜ`) contains a monochromatic copy of `H`. -/
def RamseyProp {W : Type*} (H : SimpleGraph W) (N : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin N), H ⊑ G ∨ H ⊑ Gᶜ

/-- The diagonal two-colour Ramsey number `R(H)`: the least `N` such that every
red/blue colouring of `K_N` contains a monochromatic copy of `H`. -/
noncomputable def ramseyNumber {W : Type*} (H : SimpleGraph W) : ℕ :=
  sInf {N | RamseyProp H N}

variable {V : Type*}

/-- `IsHex G x₀ x₁ x₂ x₃ x₄ x₅`: the six vertices are distinct and
`x₀x₁x₂x₃x₄x₅x₀` is a hexagon (6-cycle) in `G`. -/
structure IsHex (G : SimpleGraph V) (x0 x1 x2 x3 x4 x5 : V) : Prop where
  nodup : [x0, x1, x2, x3, x4, x5].Nodup
  a01 : G.Adj x0 x1
  a12 : G.Adj x1 x2
  a23 : G.Adj x2 x3
  a34 : G.Adj x3 x4
  a45 : G.Adj x4 x5
  a50 : G.Adj x5 x0

/-- `HasC6kAt G k x`: the graph `G` contains a copy of `C₆ᵏ` with centre `x`, namely a hexagon
`x x₁ x₂ x₃ x₄ x₅ x` together with (at least) `k` further neighbours of `x` off the hexagon. -/
def HasC6kAt (G : SimpleGraph V) (k : ℕ) (x : V) : Prop :=
  ∃ x1 x2 x3 x4 x5 : V, IsHex G x x1 x2 x3 x4 x5 ∧
    ∃ S : Finset V, k ≤ S.card ∧ ∀ y ∈ S, G.Adj x y ∧ y ∉ [x1, x2, x3, x4, x5]

end RamseyHexagon
