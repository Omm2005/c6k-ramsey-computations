# Lean formalization: R(C₆ᵏ) = 2k + 5 for even k ≥ 4

A machine-checked proof, in Lean 4 with Mathlib, of the results of

> O. Shah, *The Ramsey number of a hexagon with k pendant edges at one vertex is 2k + 5 for
> even k ≥ 4* (December 1, 2026).

The main theorem, as Lean states it (`RamseyHexagon/Paper.lean`):

```lean
theorem theorem_1_1 (k : ℕ) (hk : 4 ≤ k) (hev : Even k) :
    ramseyNumber (C6k k) = 2 * k + 5
```

The proof never uses the parity of `k`, so `theorem_1_1_all` proves the same equality for every
`k ≥ 4`. Every result depends only on Lean's three standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). The proofs contain no `sorry`, no `native_decide` and no
computer search.

## What you have to trust

Lean checks that the proofs prove the statements. It does not check that the statements say
what the paper says. For that, read these definitions, about 80 lines in all:

| Object | Lean | File |
|---|---|---|
| C₆ᵏ: 6-cycle `inl 0 … inl 5` plus `k` leaves `inr j` joined to the centre `inl 0` | `C6k k : SimpleGraph (Fin 6 ⊕ Fin k)` | `RamseyHexagon/Defs.lean` |
| "every red/blue colouring of K_N has a monochromatic copy of H" | `RamseyProp H N := ∀ G : SimpleGraph (Fin N), H ⊑ G ∨ H ⊑ Gᶜ` (red graph `G`, blue graph `Gᶜ`) | `Defs.lean` |
| R(H), the least such N | `ramseyNumber H := sInf {N \| RamseyProp H N}` (finite for every finite `H`: `exists_ramseyProp`) | `Defs.lean`, `Existence.lean` |
| copy of H (subgraph, not necessarily induced) | Mathlib's `H ⊑ G` (`SimpleGraph.IsContained`, an injective homomorphism) | Mathlib |
| hexagon; copy of C₆ᵏ centred at x | `IsHex`, `HasC6kAt` (bridged to `⊑` by `HasC6kAt.isContained`) | `Defs.lean`, `Copy.lean` |
| zigzag (Lemmas 2.2, 2.3) | `HasZigzag r L M` | `Zigzag.lean` |
| star K₁,ₘ (Corollary 1.2) | Mathlib's `completeBipartiteGraph (Fin 1) (Fin m)` | Mathlib |

`Checks/Sanity.lean` and `Checks/NonVacuity.lean` test these definitions on small cases. For
example, C₆⁴ has 10 vertices and 10 edges, its centre has degree 6, and it is connected.
`RamseyProp (C6k 4) 13` holds and `RamseyProp (C6k 4) 12` fails, and the hypotheses of
Lemmas 3.1 and 4.1 and of Remark 4.2 can all be satisfied.

## The paper, result by result

`RamseyHexagon/Paper.lean` restates each result in the paper's numbering and wording.

| Paper | Lean (`RamseyHexagon.Paper.*`) | Proof in |
|---|---|---|
| Fact (F) | `fact_F` | `Basic.lean` |
| Observation 2.1 | `observation_2_1` | `Basic.lean` |
| Lemma 2.2 (no zigzag ⇒ matching between X and U) | `lemma_2_2` | `Zigzag.lean` |
| Lemma 2.3 (red zigzag or blue hexagon, \|L\| ≥ 7, \|M\| ≥ 5) | `lemma_2_3` | `Zigzag.lean` |
| Lemma 2.5 (R(C₆ᵏ) ≥ 2k + 5) | `lemma_2_5`, `lemma_2_5_colouring` | `LowerBound.lean`, `Existence.lean` |
| Lemma 3.1 (balanced colourings) | `lemma_3_1` | `Balanced.lean` |
| Handshake remark after Lemma 3.1 | `balanced_only_for_even_k` | `Remark43.lean` |
| Lemma 4.1 (unbalanced colourings, k ≥ 4) | `lemma_4_1` | `Unbalanced*.lean` |
| Remark 4.2 (strong form) | `remark_4_2` | `Unbalanced.lean` |
| Remark 4.2 (blue ending of the case σ = 2) | `RamseyHexagon.Core.sigma2_blue` | `UnbalancedCases.lean` |
| Remark 4.3 (Lemma 4.1 fails for k = 2: K₇ ∪ K₂) | `remark_4_3_k2` | `Remark43.lean` |
| Theorem 1.1 and its proof in Section 5 | `theorem_1_1`, `theorem_1_1_all` | `Main.lean` |
| Corollary 1.2: Conjecture 4.1 of Low–Kapbasov is false for even k ≥ 4 | `corollary_1_2_conjecture_4_1_false` | `Paper.lean` |
| Corollary 1.2: Conjecture 4.2 is false for n = 6, even k ≥ 4 | `corollary_1_2_conjecture_4_2_false` | `Conjectures.lean` |

The proof of Lemma 4.1 follows the paper step by step:
- Step 2 is `Unbalanced.step2`.
- Step 3 is `red_of_hex`.
- Claims 1–3, (R1) and (R2) are in `UnbalancedCore.lean`.
- Step 7, with (T1), (T2) and the cases σ = 0, …, 3, is in `UnbalancedCases.lean`.
- The case σ = 2 ends with the paper's red hexagon C′ = v x a w a′ x′.

**Differences from the paper's proofs** (the statements are the same):
- Lemma 2.2, Case 1: X is chosen outside the at most three neighbours of U, so there are no edges between X and U at all. This is simpler than the paper's count.
- Lemma 2.2, Case 2: the split is "two big vertices share a neighbour" (Case 2b) against "all big neighbourhoods are pairwise disjoint" (Case 2a). This is equivalent to the paper's split.
- Corollary 1.2, Conjecture 4.2: Lean proves R(K₁,ₖ₊₃) ≠ 2k + 5 from a (k+2)-regular circulant colouring, instead of quoting Harary's formula.
- `ramseyNumber` is an `sInf`, so the file proves the two-colour Ramsey theorem (bound 4ᵐ) to show that R(H) exists.

**Not formalized:**
- The values for k ≤ 3 in Table 1, quoted from Low and Kapbasov.
- Remark 2.4.
- The k = 3 computer results in Remark 4.3.
- Appendix A.
- Question 6.1.

## Build and check

Requirements: [elan](https://github.com/leanprover/elan). `lean-toolchain` pins Lean
v4.35.0, and `lakefile.toml` pins Mathlib v4.35.0.

```bash
cd lean
lake exe cache get      # download the Mathlib build (about 7 GB) instead of compiling it
bash verify.sh          # build + source scan + axiom check + kernel replay
bash verify.sh --nanoda # also re-check the main results with an independent type checker
```

`verify.sh` runs these checks:
1. `lake build` builds the library and `Checks/`. `Checks/Axioms.lean` wraps `#print axioms` for every result in `#guard_msgs`, so the build fails if any result depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`.
2. It scans the sources for `sorry`, `native_decide`, `axiom`, `unsafe`, `implemented_by` and similar.
3. `leanchecker` replays every declaration of the project through Lean's kernel.
4. With `--nanoda`, it exports the main results and their dependencies with `leanexport` and type-checks them with [nanoda](https://github.com/ammkrn/nanoda_lib), a kernel written independently of Lean's. Both tools ship with the Lean 4.35.0 toolchain.

Single files can be checked with `lake env lean RamseyHexagon/<File>.lean`. On a machine with
8 GB of RAM, avoid running several Lean processes at once.

## Provenance

The formalization was written with AI assistance (Claude Opus 5.5) and audited by independent
model reviewers (Claude and GPT), as declared in the paper's "Use of AI tools". The audits
looked for statements that differ from the paper, and for hypotheses that can never hold or
conclusions that are trivially true. The Lean kernel, not the models, is what certifies the
proofs.
