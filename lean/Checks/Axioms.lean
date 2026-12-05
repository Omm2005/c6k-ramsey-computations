import RamseyHexagon

/-!
# Axiom audit (not part of the proof)

Every result of the paper, as restated in `RamseyHexagon/Paper.lean`, must depend only on the
three standard axioms of Lean and Mathlib: `propext`, `Classical.choice` and `Quot.sound`.
Each `#guard_msgs` below makes the build FAIL if the printed axiom list is anything else
(an incomplete proof would add the axiom `sorryAx`, and a proof that trusts compiled code
would add a compiler-trust axiom).
-/

/-- info: 'RamseyHexagon.Paper.fact_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RamseyHexagon.Paper.fact_F

/-- info: 'RamseyHexagon.Paper.observation_2_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RamseyHexagon.Paper.observation_2_1

/-- info: 'RamseyHexagon.Paper.lemma_2_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RamseyHexagon.Paper.lemma_2_2

/-- info: 'RamseyHexagon.Paper.lemma_2_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RamseyHexagon.Paper.lemma_2_3

/-- info: 'RamseyHexagon.Paper.lemma_2_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RamseyHexagon.Paper.lemma_2_5

/-- info: 'RamseyHexagon.Paper.lemma_2_5_colouring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RamseyHexagon.Paper.lemma_2_5_colouring

/-- info: 'RamseyHexagon.Paper.lemma_3_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RamseyHexagon.Paper.lemma_3_1

/-- info: 'RamseyHexagon.Paper.balanced_only_for_even_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RamseyHexagon.Paper.balanced_only_for_even_k

/-- info: 'RamseyHexagon.Paper.lemma_4_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RamseyHexagon.Paper.lemma_4_1

/-- info: 'RamseyHexagon.Paper.remark_4_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RamseyHexagon.Paper.remark_4_2

/-- info: 'RamseyHexagon.Core.sigma2_blue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RamseyHexagon.Core.sigma2_blue

/-- info: 'RamseyHexagon.Paper.remark_4_3_k2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RamseyHexagon.Paper.remark_4_3_k2

/-- info: 'RamseyHexagon.Paper.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RamseyHexagon.Paper.theorem_1_1

/-- info: 'RamseyHexagon.Paper.theorem_1_1_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RamseyHexagon.Paper.theorem_1_1_all

/-- info: 'RamseyHexagon.Paper.corollary_1_2_conjecture_4_1_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RamseyHexagon.Paper.corollary_1_2_conjecture_4_1_false

/-- info: 'RamseyHexagon.Paper.corollary_1_2_conjecture_4_2_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RamseyHexagon.Paper.corollary_1_2_conjecture_4_2_false

/-- info: 'RamseyHexagon.exists_ramseyProp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RamseyHexagon.exists_ramseyProp

/-- info: 'RamseyHexagon.ramseyNumber_C6k_of_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RamseyHexagon.ramseyNumber_C6k_of_even
