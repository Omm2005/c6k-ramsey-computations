import RamseyHexagon.Main
import RamseyHexagon.Existence
import RamseyHexagon.Remark43
import RamseyHexagon.Conjectures

/-!
# The paper's results, in the paper's numbering

This file restates the results of

  O. Shah, *The Ramsey number of a hexagon with `k` pendant edges at one vertex is `2k + 5`
  for even `k ≥ 4`* (December 1, 2026),

in the paper's numbering and in the form the paper states them, and proves each one from the
formal development in the other files. It is meant to be read side by side with the paper: a
reader who accepts the definitions in `RamseyHexagon/Defs.lean`, `HasZigzag` in
`RamseyHexagon/Zigzag.lean` (Lemmas 2.2 and 2.3) and Mathlib's `completeBipartiteGraph` (the
star `K_{1,m}` in Corollary 1.2) only needs to compare the statements below with the paper.

Conventions (see `Defs.lean`):
* a red/blue colouring of the complete graph on a finite vertex type `V` is its red graph
  `G : SimpleGraph V`; the blue graph is the complement `Gᶜ`;
* `C6k k` is `C₆ᵏ`, the 6-cycle with `k` pendant edges at the cycle vertex `inl 0` (the centre);
* `H ⊑ G` (Mathlib's `SimpleGraph.IsContained`) says that `G` contains a copy of `H`, i.e. a
  not necessarily induced subgraph isomorphic to `H`;
* `ramseyNumber H` is the least `N` such that every colouring of `K_N` contains a
  monochromatic copy of `H` (it exists for every finite `H` by `exists_ramseyProp`);
* `HasC6kAt G k x` says that `G` contains a copy of `C₆ᵏ` with centre `x`.

**Covered:** Fact (F), Observation 2.1, Lemmas 2.2, 2.3, 2.5, 3.1 (with the handshake remark
after it), 4.1, Remark 4.2 (both its strong form and its alternative blue ending,
`Core.sigma2_blue`), Remark 4.3 (parity, and the failure of Lemma 4.1 at `k = 2`), Theorem 1.1
(also without the parity assumption, which reproves the row "odd `k ≥ 5`" of Table 1), the
proof of Section 5, and the two disproofs in Corollary 1.2.

**Not covered:** the values of Table 1 for `k ≤ 3`, including "Conjecture 4.1 is true for
`k = 2`" (these are quoted from Low and Kapbasov, not proved in the paper); Remark 2.4 (on the
literature on `b(C₆, C₆)`); the computer results of Remark 4.3 for `k = 3` and of Appendix A;
Question 6.1.
-/

namespace RamseyHexagon.Paper

open SimpleGraph Finset

/-! ## Section 2: Preliminaries -/

/-- **Fact (F).** Two nonempty sets `P₁, P₂` admit distinct elements `p₁ ∈ P₁` and `p₂ ∈ P₂`
unless `P₁ = P₂` and `|P₁| = 1`. -/
theorem fact_F {V : Type*} [DecidableEq V] {P₁ P₂ : Finset V} (h₁ : P₁.Nonempty)
    (h₂ : P₂.Nonempty) :
    (∃ p₁ ∈ P₁, ∃ p₂ ∈ P₂, p₁ ≠ p₂) ∨ (P₁ = P₂ ∧ P₁.card = 1) :=
  RamseyHexagon.fact_F h₁ h₂

/-- **Observation 2.1.** Let `C = x x₁ x₂ x₃ x₄ x₅ x` be a hexagon in a graph `G` (one colour
class) and let `x ∈ V(C)`. If `|N(x) \ V(C)| ≥ k`, then `G` contains a copy of `C₆ᵏ` with
centre `x`. -/
theorem observation_2_1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) {x x₁ x₂ x₃ x₄ x₅ : V} (hC : IsHex G x x₁ x₂ x₃ x₄ x₅)
    (hk : k ≤ (G.neighborFinset x \ {x₁, x₂, x₃, x₄, x₅}).card) :
    HasC6kAt G k x ∧ C6k k ⊑ G := by
  have h : HasC6kAt G k x :=
    hasC6kAt_of_hex hC _ (fun y hy => (mem_neighborFinset G x y).mp hy) hk
  exact ⟨h, h.isContained⟩

/-- **Lemma 2.2.** Let `G` be a bipartite graph with parts `L` and `M` (here: the relation
`r a b`, `a ∈ L`, `b ∈ M`), where `|L| ≥ 7` and `|M| ≥ 5`, and suppose that `G` contains no
zigzag. Then there are `X ⊆ L` and `U ⊆ M` with `|X| = |U| = 3` such that every vertex of
`X ∪ U` has at most one neighbour in the other set. -/
theorem lemma_2_2 {α β : Type*} [DecidableEq α] [DecidableEq β] (r : α → β → Prop)
    [∀ a b, Decidable (r a b)] (L : Finset α) (M : Finset β) (hL : 7 ≤ L.card)
    (hM : 5 ≤ M.card) (hno : ¬HasZigzag r L M) :
    ∃ X ⊆ L, ∃ U ⊆ M, X.card = 3 ∧ U.card = 3 ∧
      (∀ x ∈ X, (U.filter (r x)).card ≤ 1) ∧ (∀ u ∈ U, (X.filter (fun x => r x u)).card ≤ 1) :=
  RamseyHexagon.lemma_2_2 r L M hL hM hno

/-- **Lemma 2.3.** Let `L` and `M` be disjoint sets with `|L| ≥ 7` and `|M| ≥ 5`. Every
colouring of the complete bipartite graph with parts `L` and `M` (red: `r`, blue: `¬ r`)
contains a red zigzag or a blue hexagon (here `x₁ u₂ x₃ u₁ x₂ u₃ x₁`). -/
theorem lemma_2_3 {α β : Type*} [DecidableEq α] [DecidableEq β] (r : α → β → Prop)
    [∀ a b, Decidable (r a b)] (L : Finset α) (M : Finset β) (hL : 7 ≤ L.card)
    (hM : 5 ≤ M.card) :
    HasZigzag r L M ∨
    ∃ x1 ∈ L, ∃ x2 ∈ L, ∃ x3 ∈ L, ∃ u1 ∈ M, ∃ u2 ∈ M, ∃ u3 ∈ M,
      x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧
      ¬r x1 u2 ∧ ¬r x3 u2 ∧ ¬r x3 u1 ∧ ¬r x2 u1 ∧ ¬r x2 u3 ∧ ¬r x1 u3 :=
  RamseyHexagon.lemma_2_3 r L M hL hM

/-- **Lemma 2.5** ([LK26, Theorem 3.6]). For every `k ≥ 1`, `R(C₆ᵏ) ≥ 2k + 5`. (It holds for
every `k`.) The witness is the colouring of `K_{2k+4}` with two red cliques of size `k + 2`
(`LowerBound.lean`). -/
theorem lemma_2_5 (k : ℕ) : 2 * k + 5 ≤ ramseyNumber (C6k k) :=
  lemma_2_5_le k

/-- **Lemma 2.5**, colouring form: some colouring of `K_{2k+4}` has no monochromatic `C₆ᵏ`. -/
theorem lemma_2_5_colouring (k : ℕ) :
    ∃ G : SimpleGraph (Fin (2 * k + 4)), ¬(C6k k ⊑ G) ∧ ¬(C6k k ⊑ Gᶜ) := by
  by_contra hall
  refine RamseyHexagon.lemma_2_5 k fun G => ?_
  by_contra hG
  exact hall ⟨G, fun h => hG (Or.inl h), fun h => hG (Or.inr h)⟩

/-! ## Section 3: Balanced colourings -/

/-- **Lemma 3.1.** Let `k ≥ 1` and `h = k + 2`. Suppose that every vertex of a colouring of
`K_{2k+5}` has exactly `h` red and `h` blue neighbours. Then every vertex is the centre of a
monochromatic copy of `C₆ᵏ`. -/
theorem lemma_3_1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hk : 1 ≤ k) (hV : Fintype.card V = 2 * k + 5)
    -- `_hblue` is implied by `hV` and `hred`; it is kept to match the paper's wording.
    (hred : ∀ x, G.degree x = k + 2) (_hblue : ∀ x, Gᶜ.degree x = k + 2) (v : V) :
    HasC6kAt G k v ∨ HasC6kAt Gᶜ k v :=
  RamseyHexagon.lemma_3_1 G k hk hV hred v

/-- **After Lemma 3.1** (and Remark 4.3). By the handshake lemma, balanced colourings of
`K_{2k+5}` exist only for even `k`. -/
theorem balanced_only_for_even_k {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hV : Fintype.card V = 2 * k + 5)
    (hred : ∀ x, G.degree x = k + 2) : Even k :=
  even_of_balanced G k hV hred

/-! ## Section 4: Unbalanced colourings -/

/-- **Lemma 4.1.** Let `k ≥ 4`. If some vertex of a colouring of `K_{2k+5}` has at least
`k + 3` neighbours of one colour, then the colouring contains a monochromatic copy of `C₆ᵏ`. -/
theorem lemma_4_1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hk : 4 ≤ k) (hV : Fintype.card V = 2 * k + 5)
    (hv : ∃ v, k + 3 ≤ G.degree v ∨ k + 3 ≤ Gᶜ.degree v) :
    C6k k ⊑ G ∨ C6k k ⊑ Gᶜ := by
  obtain ⟨v, hv | hv⟩ := hv
  · obtain ⟨x, hx | hx⟩ := RamseyHexagon.lemma_4_1 G k hk hV v hv
    · exact Or.inl hx.isContained
    · exact Or.inr hx.isContained
  · obtain ⟨x, hx | hx⟩ := RamseyHexagon.lemma_4_1 Gᶜ k hk hV v hv
    · exact Or.inr hx.isContained
    · rw [compl_compl] at hx
      exact Or.inl hx.isContained

/-- **Remark 4.2.** The proof of Lemma 4.1 shows a little more. Let `v` have red degree at least
`k + 3` (witnessed by `A₀ ⊆ N_R(v)`, `|A₀| = k + 3`), and let `C = a₁ b₁ a₂ b₂ a₃ b₃` be the
blue hexagon of Step 2 (`aᵢ ∈ A₀`, `bᵢ ∈ B₀ = V \ (A₀ ∪ {v})`). Then some vertex of `C` is the
centre of a blue `C₆ᵏ`, or `v` is the centre of a red `C₆ᵏ`.

The remark's alternative ending of the case `σ = 2` (a blue `C₆ᵏ` centred in `β`, Figure 4(ii))
is `RamseyHexagon.Core.sigma2_blue`; it is stated for the internal configuration `Core` of the
proof of Lemma 4.1 and is not used by the main proof. -/
theorem remark_4_2 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (hk : 4 ≤ k) (hV : Fintype.card V = 2 * k + 5) (v : V)
    (A₀ : Finset V) (hA₀ : ∀ a ∈ A₀, G.Adj v a) (hA₀card : A₀.card = k + 3)
    {a1 b1 a2 b2 a3 b3 : V} (hC : IsHex Gᶜ a1 b1 a2 b2 a3 b3)
    (ha1 : a1 ∈ A₀) (ha2 : a2 ∈ A₀) (ha3 : a3 ∈ A₀)
    (hb1 : b1 ∉ insert v A₀) (hb2 : b2 ∉ insert v A₀) (hb3 : b3 ∉ insert v A₀) :
    HasC6kAt G k v ∨ ∃ z ∈ ({a1, b1, a2, b2, a3, b3} : Finset V), HasC6kAt Gᶜ k z :=
  RamseyHexagon.remark_4_2 G k hk hV v A₀ hA₀ hA₀card hC ha1 ha2 ha3 hb1 hb2 hb3

/-- **Remark 4.3** (the range of `k`). Lemma 4.1 is false for `k = 2`: take the red graph
`K₇ ∪ K₂` on nine vertices and colour every other edge blue. A vertex of `K₇` has red degree
`6 ≥ k + 3`, yet there is no red and no blue `C₆²`. -/
theorem remark_4_3_k2 :
    ∃ G : SimpleGraph (Fin 9), ∃ _ : DecidableRel G.Adj, ∃ v : Fin 9, 2 + 3 ≤ G.degree v ∧
      ¬(C6k 2 ⊑ G) ∧ ¬(C6k 2 ⊑ Gᶜ) :=
  lemma_4_1_false_k2

/-! ## Section 1 and Section 5: the Main Theorem and its corollary -/

/-- **Theorem 1.1 (Main Theorem).** For every even integer `k ≥ 4`, `R(C₆ᵏ) = 2k + 5`. -/
theorem theorem_1_1 (k : ℕ) (hk : 4 ≤ k) (hev : Even k) : ramseyNumber (C6k k) = 2 * k + 5 :=
  ramseyNumber_C6k_of_even k hk hev

/-- **Theorem 1.1 without the parity assumption** (Section 5 and Remark 4.3: the proof does not
use the parity of `k`, and for odd `k ≥ 5` it is a second proof of [LK26, Theorem 3.8]). -/
theorem theorem_1_1_all (k : ℕ) (hk : 4 ≤ k) : ramseyNumber (C6k k) = 2 * k + 5 :=
  ramseyNumber_C6k k hk

/-- **Corollary 1.2**, the disproof of Conjecture 4.1 of [LK26] (`R(C₆ᵏ) = 2k + 6` for even
`k ≥ 2`) is false for every even `k ≥ 4`. -/
theorem corollary_1_2_conjecture_4_1_false (k : ℕ) (hk : 4 ≤ k) (hev : Even k) :
    ramseyNumber (C6k k) ≠ 2 * k + 6 := by
  rw [theorem_1_1 k hk hev]
  omega

/-- **Corollary 1.2**, the disproof of Conjecture 4.2 of [LK26]: it is false for `n = 6` and
every even `k ≥ 4`. For `n = 6` and `k ≥ n/2 = 3` it predicts `R(C₆ᵏ) = R(K_{1,k+3})`; here
`K_{1,k+3}` is Mathlib's `completeBipartiteGraph (Fin 1) (Fin (k + 3))`.

The paper uses Harary's formula `R(K_{1,k+3}) = 2k + 6` (for odd `k + 3`). The formal proof
needs less: `R(K_{1,k+3}) ≠ 2k + 5`, from a `(k+2)`-regular circulant colouring of `K_{2k+5}`
(`not_ramseyProp_star` in `Conjectures.lean`). -/
theorem corollary_1_2_conjecture_4_2_false (k : ℕ) (hk : 4 ≤ k) (hev : Even k) :
    ramseyNumber (C6k k) ≠ ramseyNumber (completeBipartiteGraph (Fin 1) (Fin (k + 3))) := by
  rw [theorem_1_1 k hk hev]
  exact (ramseyNumber_star_ne k hev).symm

end RamseyHexagon.Paper
