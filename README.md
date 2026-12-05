# R(C₆ᵏ) = 2k+5 for even k ≥ 4: computer checks

This repository holds every computation mentioned in Appendix A of the paper

> Om Shah, *The Ramsey number of a hexagon with k pendant edges at one vertex is 2k+5 for even k ≥ 4* (preprint; link to be added).

`C_6^k` is the 6-cycle with `k` pendant edges at one cycle vertex (the centre). `R(G)` is the diagonal two-colour Ramsey number.
Lemma and remark numbers refer to the paper.

**The proofs in the paper use no computation.** These checks confirm the main statements independently.
You can inspect the recorded outputs without running anything (next section), or rerun everything with one script (the section after it).

## Lean formalization (`lean/`)

[`lean/`](lean/) holds a machine-checked proof of the paper's results in Lean 4 with Mathlib. It covers Theorem 1.1 (the proof gives R(C₆ᵏ) = 2k+5 for every k ≥ 4, even or odd), Lemmas 2.2, 2.3, 2.5, 3.1 and 4.1, Remarks 4.2 and 4.3 (k = 2) and Corollary 1.2. It contains no computer search and no `sorry`, and every result depends only on Lean's three standard axioms. [`lean/README.md`](lean/README.md) lists the Lean statement of each result and the definitions a reader has to check. To rebuild and re-check everything (Lean kernel replay, plus the independent checker nanoda with `--nanoda`):

```sh
cd lean && lake exe cache get && bash verify.sh --nanoda
```

## No need to run anything: the recorded evidence

Every file in `results/` is the unedited output of the run used for the paper. `results/run_all_console.log` is the full console transcript of that run.
In the logs, `SAT=False` means the instance is unsatisfiable: no colouring meets the constraints.

| Claim in the paper | Evidence | What to look for |
|---|---|---|
| Lemma 2.2 (bipartite matching lemma) | [`results/lemma22_enum.txt`](results/lemma22_enum.txt) | `counterexamples to Lemma 2.2 = 0` for (7,5), (8,5), (8,6), (6,4), (6,5), (7,4) |
| Lemma 2.3 (red path or blue hexagon) | [`results/certificates.txt`](results/certificates.txt), [`results/drat_trim.txt`](results/drat_trim.txt) | `lemB_*` instances `result=UNSAT`, each proof `s VERIFIED` |
| b(C₆,C₆) ≤ 6 (Remark 2.4) | [`results/bip_enum.txt`](results/bip_enum.txt), [`results/k55_classes.txt`](results/k55_classes.txt), [`results/drat_trim.txt`](results/drat_trim.txt) | 240 C₆-free colourings of K₅,₅ (sorted rows), none of K₆,₅, K₅,₆, K₆,₆; the 240 form 2 classes, exactly the two colourings of Zhang–Sun–Wu, Lemma 2 (`ZSW colourings cover all classes: True`); `bip_6_5`, `bip_6_6` `s VERIFIED` |
| Lemma 3.1 (balanced colourings) | [`results/lemma31.txt`](results/lemma31.txt), [`results/drat_trim.txt`](results/drat_trim.txt) | `SAT=False` for k = 2, 4, 6, 8, 10; controls `SAT=True`; `bal_2` … `bal_10` `s VERIFIED` |
| Lemma 4.1 at k = 4, without the proof's structure | [`results/lemma41_full_k4.txt`](results/lemma41_full_k4.txt) | `mode=full ... SAT=False` |
| The ingredients of the proof of Lemma 4.1 | [`results/lemma41_ingredients.txt`](results/lemma41_ingredients.txt) | `proof-redv` and `proof` give `SAT=False`; the controls `proof-noiii` give `SAT=True` |
| R(C₆⁴) = 13 and R(C₆²) = 10 | [`results/rsplit.txt`](results/rsplit.txt) | K₁₃ (k=4) UNSAT for r = 6..12 with both solvers; K₁₂ SAT; K₁₀ (k=2) UNSAT; K₉ SAT |
| Lemma 2.5 (lower bound) | [`results/lemma25.txt`](results/lemma25.txt) | `mono C6^k found: []` for k = 2, 4, 6, 8 |
| DRAT checker controls | [`results/drat_trim.txt`](results/drat_trim.txt) | a truncated proof and a proof against the wrong formula give `s NOT VERIFIED` |

**Integrity.** [`SHA256SUMS`](SHA256SUMS) lists checksums of every result log and certificate. Check them with `shasum -a 256 -c SHA256SUMS`.

**Verify one certificate in seconds (no Python needed).** The DRAT proofs are independent evidence: drat-trim checks them without trusting the SAT solver.

```sh
curl -LO https://raw.githubusercontent.com/marijnheule/drat-trim/master/drat-trim.c && cc -O2 -o drat-trim drat-trim.c
gunzip -k certificates/bip_6_5.cnf.gz certificates/bip_6_5.drat.gz
./drat-trim certificates/bip_6_5.cnf certificates/bip_6_5.drat      # prints the verdict line: s VERIFIED
```

## Reproduce everything

Requirements: Python 3, a C compiler (only for drat-trim), and about 3 minutes (plus about 4–5 minutes for `--full`; the committed `--full` run took 448 s in total).

```sh
git clone https://github.com/Omm2005/c6k-ramsey-computations.git && cd c6k-ramsey-computations
python3 -m venv .venv && .venv/bin/pip install -r requirements.txt
# optional, to check the DRAT proofs:
curl -LO https://raw.githubusercontent.com/marijnheule/drat-trim/master/drat-trim.c && cc -O2 -o drat-trim drat-trim.c
PYTHON=.venv/bin/python DRAT_TRIM=./drat-trim bash run_all.sh          # every check except the slow one
PYTHON=.venv/bin/python DRAT_TRIM=./drat-trim bash run_all.sh --full   # adds the 4-5 minute search of Lemma 4.1 at k = 4
```

`run_all.sh` overwrites `results/` (one log per check) and `certificates/` (CNF formulas and DRAT proofs, gzipped at the end).
Then compare with the committed evidence:

- `shasum -a 256 -c SHA256SUMS` should report `OK` for all 27 certificate files. The solver and `gzip -n` are deterministic, and a rerun on a fresh clone reproduced every certificate byte for byte. The lines for logs that contain timings (`certificates.txt`, `lemma31.txt`, `lemma41_ingredients.txt`, `rsplit.txt`) will fail; that is expected.
- `git diff results/` should show only timings and, on other solver builds, iteration and lazy-constraint counts. Every SAT/UNSAT outcome and every count in the tables must match.

**Software used for the committed run:** Python 3.13.12; python-sat 1.9.dev25 with CaDiCaL 1.5.3 (`cadical153`) and Glucose 4.1 (`glucose4`); drat-trim (source "Last edit: April 21, 2024", commit `2e3b2dc`). python-sat 1.9.dev25 is a pre-release; [`requirements-lock.txt`](requirements-lock.txt) pins the exact environment (`pip install -r requirements-lock.txt`).

**Hardware and time:** one core of an Apple M3 laptop with 8 GB of memory. The total wall-clock time of the committed `--full` run is recorded at the end of [`results/environment.txt`](results/environment.txt).

## Layout

| Path | Contents |
|---|---|
| `src/c6k.py` | SAT encodings for the balanced case (Lemma 3.1), the unbalanced case (Lemma 4.1) and the lower bound (Lemma 2.5) |
| `src/certs.py` | writes the fixed CNF instances and, for UNSAT ones, CaDiCaL's DRAT proofs |
| `src/rsplit.py` | exhaustive search over colourings of K_n, split by the maximum colour degree r |
| `src/lemma22_enum.py` | exhaustive enumeration for Lemma 2.2 (no SAT solver) |
| `src/bip_enum.py` | exhaustive enumeration of 2-colourings of K_{m,n} without a monochromatic C_6 (no SAT solver) |
| `src/k55_classes.py` | isomorphism classes of those colourings of K_{5,5}, compared with Zhang–Sun–Wu, Lemma 2 |
| `src/sanity.py` | controls showing that the Lemma 3.1 encoding is not vacuous |
| `src/exC6.py` | ex(K_{6,6}, C_6) by MaxSAT |
| `results/*.txt`, `results/run_all_console.log` | logs and console transcript of the run used for the paper |
| `SHA256SUMS` | checksums of all logs and certificates |
| `certificates/*.cnf.gz`, `*.drat.gz` | the fixed instances and their DRAT proofs |
| `lean/` | Lean 4 + Mathlib formalization of the paper's proofs (see [`lean/README.md`](lean/README.md)) |

## Conventions

- **Encoding.** There is one Boolean variable per edge, true if the edge is red. "UNSAT" means that no colouring satisfies the constraints.
- **Lazy searches.** These start from the listed constraints and repeat:
  1. Solve.
  2. Search the colouring for monochromatic copies of C_6^k by enumerating all hexagons through every vertex.
  3. For each copy, with centre `c`, colour `γ` and hexagon `C`, add the constraint "if C has colour γ, then c has at most k−1 neighbours of colour γ off C", as a totalizer bound.

  Every added constraint holds in all colourings without a monochromatic C_6^k, so a final UNSAT is a proof. These runs produce no certificate.
- **Enumerations.** Each graph or colouring is listed by the neighbourhoods (bitmasks) of the vertices of one part, in nondecreasing order. Every object arises this way after permuting that part. A partial list is discarded as soon as it contains the forbidden configuration.

## Results

### Lemma 2.2: exhaustive enumeration (`results/lemma22_enum.txt`)

Every bipartite graph with no path a b a' b' a'' (a's in L, b's in R) contains X ⊆ L and U ⊆ R, |X| = |U| = 3, such that the edges between X and U form a matching.

| (\|L\|, \|R\|) | graphs enumerated | counterexamples |
|---|---|---|
| (7,5) | 17 454 | 0 |
| (8,5) | 25 594 | 0 |
| (8,6) | 219 752 | 0 |
| (6,4), (6,5), (7,4) (outside the hypotheses) | 1 592, 11 299, 2 298 | 0 |

### Fixed SAT instances with DRAT proofs (`results/certificates.txt`, `results/drat_trim.txt`)

drat-trim reports `s VERIFIED` for every UNSAT instance. As controls, it reports `s NOT VERIFIED` for a truncated proof and for a proof checked against the wrong formula.

| Instance | file | vars | clauses | result | DRAT lines |
|---|---|---|---|---|---|
| K_{5,5}, no monochromatic hexagon | `bip_5_5` | 25 | 1 200 | SAT | – |
| K_{6,5}, no monochromatic hexagon | `bip_6_5` | 30 | 2 400 | UNSAT | 51 214 |
| K_{6,6}, no monochromatic hexagon | `bip_6_6` | 36 | 4 800 | UNSAT | 60 377 |
| Lemma 2.3, (\|L\|,\|R\|) = (6,4) | `lemB_3` | 24 | 1 200 | UNSAT | 1 203 |
| Lemma 2.3, (7,5) | `lemB_4` | 35 | 4 200 | UNSAT | 1 781 |
| Lemma 2.3, (8,6) | `lemB_5` | 48 | 11 760 | UNSAT | 2 927 |
| Lemma 2.3, (9,7) | `lemB_6` | 63 | 28 224 | UNSAT | 4 815 |
| Lemma 2.3, (10,8) | `lemB_7` | 80 | 60 480 | UNSAT | 7 891 |
| Lemma 2.3, (11,9) | `lemB_8` | 99 | 118 800 | UNSAT | 12 421 |
| Lemma 2.3, (6,5) / (7,6) / (8,7) | `lemB_small_4..6` | 30 / 42 / 56 | 2 400 / 7 350 / 18 816 | UNSAT | 1 445 / 2 268 / 3 860 |
| Lemma 3.1, k = 2 | `bal_2` | 324 | 872 | UNSAT | 675 |
| Lemma 3.1, k = 4 | `bal_4` | 1 014 | 5 484 | UNSAT | 5 511 |
| Lemma 3.1, k = 6 | `bal_6` | 2 312 | 23 184 | UNSAT | 50 175 |
| Lemma 3.1, k = 8 | `bal_8` | 4 410 | 73 220 | UNSAT | 122 830 |
| Lemma 3.1, k = 10 | `bal_10` | 7 500 | 188 664 | UNSAT | 273 713 |

The encodings are as follows.
- **`bip_m_n`:** two clauses per hexagon of K_{m,n} (not all red, not all blue).
- **`lemB`:** one clause per hexagon (not all blue) and one per LRLRL-path (not all red).
- **`bal_k`:** every vertex of K_{2k+5} has red degree exactly k+2 (sequential counter). N_R(0) = {1,…,k+2} and N_B(0) = {k+3,…,2k+4}. The red paths a x y z e (a ≠ e ∈ N_R(0), x,y,z ∈ N_B(0)) and the blue paths with the roles exchanged are forbidden.

  This is equivalent to "vertex 0 is not the centre of a monochromatic C_6^k". At a balanced vertex, such a copy uses all k+2 neighbours of its colour, so its three far cycle vertices lie in the opposite neighbourhood.

### b(C_6, C_6) ≤ 6 without SAT (`results/bip_enum.txt`, `results/k55_classes.txt`)

240 colourings of K_{5,5} with sorted rows have no monochromatic hexagon; K_{6,5}, K_{5,6} and K_{6,6} have none. Up to permuting vertices, exchanging the two parts and exchanging the colours, the 240 form exactly two classes, and these are the two colourings listed by Zhang–Sun–Wu (Lemma 2 there), so their list is complete. Their proof of b(C_6, C_6) ≤ 6 uses this list; we could not find a proof of its completeness there, and this enumeration supplies one by computer. The paper does not use b(C_6, C_6) = 6 (Remark 2.4).

`results/exC6.txt` shows ex(K_{6,6}, C_6) = 18 = 36/2, so a pure edge count cannot give b(C_6, C_6) ≤ 6.

### Lemma 3.1 for k = 2, 4, 6, 8, 10 (`results/lemma31.txt`)

The `bal_k` encoding is UNSAT for every k. As controls (k = 4, 6), it becomes SAT with only the regularity constraints, and with only the red-path clauses.

### Lemma 4.1 (`results/lemma41_ingredients.txt`, `results/lemma41_full_k4.txt`)

- **Statement at k = 4 (`--full`).** Vertex 0 is red to 1..7 in K_13 and every monochromatic C_6^4 is forbidden lazily. The result is UNSAT (268 s in the committed run). This uses neither Lemma 2.3 nor the case analysis.
- **Ingredients of the proof (k = 4, 5, 6).** The blue hexagon of Step 2 is fixed (X = {1,2,3}, U = {k+4,k+5,k+6}, vertex 0 = v). The families are:
  - (i) no good hexagon: red, through v, with at most 3 vertices in A_0 = {1,…,k+3}; explicit clauses;
  - (ii) every hexagon vertex has at most k−1 blue neighbours off the hexagon (the hypothesis behind (5));
  - (iii) no red C_6^k centred at v (lazy; this is the proof's ending);
  - (iv) no blue C_6^k centred in β (lazy; the alternative ending in Remark 4.2).

| k | (i)+(ii)+(iii) `proof-redv` | (i)+(ii)+(iv) `proof` | (i)+(ii) `proof-noiii` | (i)+(iv) `proof-noii` |
|---|---|---|---|---|
| 4 | UNSAT | UNSAT | SAT | SAT |
| 5 | UNSAT | UNSAT | SAT | UNSAT |
| 6 | UNSAT | UNSAT | SAT | UNSAT |

### R(C_6^4) = 13 and R(C_6^2) = 10 (`results/rsplit.txt`)

Let r be the maximum colour degree. After exchanging colours and relabelling, vertex 0 is red exactly to 1..r and every colour degree is at most r. Since r ≥ ⌈(n−1)/2⌉, the listed values of r are exhaustive. All monochromatic C_6^k are forbidden lazily.

| n, k | r | CaDiCaL 1.5.3 | Glucose 4.1 |
|---|---|---|---|
| K_13, k = 4 | 6, 7, …, 12 | all UNSAT (≤ 3.5 s each) | all UNSAT (≤ 6.9 s each) |
| K_12, k = 4 | 6 / 7 | SAT (a good colouring) / UNSAT | – |
| K_10, k = 2 | 5, …, 9 | all UNSAT | all UNSAT |
| K_9, k = 2 | 4, 5, 6 / 7, 8 | UNSAT / SAT | – |

This reproduces the author's first, exhaustive computation of R(C_6^4) = 13 (CaDiCaL and Glucose, split by r). It confirms R(C_6^2) = 10 (Low–Kapbasov, Theorem 3.2).

### Lemma 2.5 (`results/lemma25.txt`)

Two red K_{k+2} joined by blue edges have no monochromatic C_6^k for k = 2, 4, 6, 8 (direct search).

## Licence and third-party code

- Code (`src/`, `run_all.sh`, `lean/`): MIT licence, see [`LICENSE`](LICENSE).
- Data (`results/`, `certificates/`): Creative Commons Attribution 4.0 International (CC BY 4.0), see [`LICENSE-DATA`](LICENSE-DATA).
- No third-party code is bundled. PySAT (MIT) and its SAT solvers are installed by `pip`; drat-trim (MIT) is downloaded and compiled by you, as shown above. Lean and Mathlib (Apache 2.0) are downloaded by `elan` and `lake`.

If you use these computations, please cite the paper.
