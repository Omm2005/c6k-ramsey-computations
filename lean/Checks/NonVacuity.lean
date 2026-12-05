import RamseyHexagon

/-!
# Non-vacuity and sanity checks (not part of the proof)

These checks guard against the formal results being true for the wrong reason. They show that
the definitions in `RamseyHexagon/Defs.lean` behave as intended on small examples, that the
predicates used in the statements of `RamseyHexagon/Paper.lean` are neither trivially true nor
trivially false, and that the hypotheses of Lemma 3.1, Lemma 4.1 and Remark 4.2 can be met for
`k = 4`.

* `C₆⁴` has `10` vertices and `10` edges, its centre has degree `6`, and it is connected.
* `IsHex` requires six distinct vertices; `HasC6kAt G k x` forces `k + 2 ≤ deg x`, so the
  leaves avoid the hexagon.
* `RamseyProp` holds and fails in small cases, and `R(C₆⁴) = 13` is not a counting accident.
* Each disjunct of Lemma 2.3 can fail on its own.
* A `6`-regular, co-`6`-regular graph on `13` vertices (Lemma 3.1 at `k = 4`), and a colouring
  of `K₁₃` meeting the hypotheses of Remark 4.2 in which the red alternative fails.
-/

namespace RamseyHexagon.NonVacuity

open RamseyHexagon SimpleGraph Finset

instance instDecidableRelC6k (k : ℕ) : DecidableRel (C6k k).Adj := fun a b => by
  rcases a with a | a <;> rcases b with b | b <;> simp only [C6k] <;> infer_instance

/-! ## The graph `C₆⁴` -/

example : Fintype.card (Fin 6 ⊕ Fin 4) = 10 := rfl
example : (C6k 4).edgeFinset.card = 10 := by decide
example : (C6k 4).degree (.inl 0) = 6 := by decide
example : ∀ i : Fin 6, i ≠ 0 → (C6k 4).degree (.inl i) = 2 := by decide
example : ∀ j : Fin 4, (C6k 4).degree (.inr j) = 1 := by decide

/-- `C₆⁴` is connected. -/
theorem c6k4_connected : (C6k 4).Connected := by
  have h : ∀ x, (C6k 4).Reachable (.inl 0) x := by
    have a : ∀ i j : Fin 6, (cycleGraph 6).Adj i j → (C6k 4).Reachable (.inl i) (.inl j) :=
      fun i j h => (show (C6k 4).Adj (.inl i) (.inl j) from h).reachable
    have r1 := a 0 1 (by rw [cycleGraph_adj]; decide)
    have r2 := a 1 2 (by rw [cycleGraph_adj]; decide)
    have r3 := a 2 3 (by rw [cycleGraph_adj]; decide)
    have r5 := a 0 5 (by rw [cycleGraph_adj]; decide)
    have r4 := a 5 4 (by rw [cycleGraph_adj]; decide)
    rintro (i | j)
    · fin_cases i
      · exact Reachable.refl _
      · exact r1
      · exact r1.trans r2
      · exact r1.trans (r2.trans r3)
      · exact r5.trans r4
      · exact r5
    · exact (show (C6k 4).Adj (.inl 0) (.inr j) from rfl).reachable
  exact ⟨fun x y => (h x).symm.trans (h y)⟩

/-! ## `IsHex` and `HasC6kAt` -/

/-- A hexagon needs six distinct vertices: the closed walk `0 1 0 1 0 1` in `K₂` is not one. -/
example : ¬IsHex (⊤ : SimpleGraph (Fin 2)) 0 1 0 1 0 1 := fun h => by
  have := h.nodup
  simp at this

/-- A copy of `C₆ᵏ` centred at `x` uses two hexagon neighbours of `x` and `k` further
neighbours off the hexagon, so `k + 2 ≤ deg x`. -/
theorem le_deg_of_hasC6kAt {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {x : V} (h : HasC6kAt G k x) : k + 2 ≤ G.degree x := by
  obtain ⟨x1, x2, x3, x4, x5, hx, S, hS, hSx⟩ := h
  obtain ⟨h01, -, -, -, h05, -, -, -, h15, -⟩ := hx.ne
  have hsub : insert x1 (insert x5 S) ⊆ G.neighborFinset x := by
    intro y hy
    simp only [mem_insert] at hy
    rw [mem_neighborFinset]
    rcases hy with rfl | rfl | hy
    · exact hx.a01
    · exact hx.a50.symm
    · exact (hSx y hy).1
  have h1 : x1 ∉ insert x5 S := by
    simp only [mem_insert, not_or]
    exact ⟨h15, fun hm => (hSx x1 hm).2 (by simp)⟩
  have h5 : x5 ∉ S := fun hm => (hSx x5 hm).2 (by simp)
  have := card_le_card hsub
  rw [card_insert_of_notMem h1, card_insert_of_notMem h5, card_neighborFinset_eq_degree] at this
  omega

/-- `HasC6kAt` is satisfiable: `C₆⁴` contains a copy of itself centred at its centre. -/
theorem hasC6kAt_C6k4 : HasC6kAt (C6k 4) 4 (.inl 0) := by
  refine ⟨.inl 1, .inl 2, .inl 3, .inl 4, .inl 5, IsHex.mk' (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide), univ.map ⟨Sum.inr, Sum.inr_injective⟩,
    by simp, ?_⟩
  intro y hy
  simp only [mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk] at hy
  obtain ⟨j, rfl⟩ := hy
  exact ⟨rfl, by simp⟩

/-- ... but `C₆⁴` has no copy of `C₆⁵` centred at its centre. -/
example : ¬HasC6kAt (C6k 4) 5 (.inl 0) := fun h => by
  have := le_deg_of_hasC6kAt h
  have h6 : (C6k 4).degree (.inl 0) = 6 := by decide
  omega

/-- The leaves must avoid the hexagon: the bare hexagon `C₆⁰` has no `C₆¹` anywhere. -/
example : ∀ x, ¬HasC6kAt (C6k 0) 1 x := fun x h => by
  have := le_deg_of_hasC6kAt h
  have h2 : ∀ y, (C6k 0).degree y = 2 := by decide
  rw [h2] at this
  omega

/-! ## `RamseyProp` and `ramseyNumber` are not trivial -/

/-- `R(K₂) ≤ 2`. -/
example : RamseyProp (⊤ : SimpleGraph (Fin 2)) 2 := by
  intro G
  rw [isContained_iff_exists_le_comap, isContained_iff_exists_le_comap]
  by_cases h : G.Adj 0 1
  · left
    refine ⟨Function.Embedding.refl _, fun a b hab => ?_⟩
    simp only [comap_adj, Function.Embedding.refl_apply]
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact h
    · exact h.symm
    · exact absurd rfl hab
  · right
    refine ⟨Function.Embedding.refl _, fun a b hab => ?_⟩
    simp only [comap_adj, Function.Embedding.refl_apply, compl_adj]
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact ⟨by decide, h⟩
    · exact ⟨by decide, fun h' => h h'.symm⟩
    · exact absurd rfl hab

/-- A graph on `6` vertices does not embed in `K₅`. -/
example : ¬RamseyProp (C6k 0) 5 := by
  intro h
  have key : ∀ G : SimpleGraph (Fin 5), ¬(C6k 0 ⊑ G) := by
    rintro G ⟨f⟩
    have := Fintype.card_le_of_injective f f.injective
    simp at this
  rcases h ⊥ with h | h
  · exact key _ h
  · exact key _ h

/-- `RamseyProp (C6k 4)` holds at `13` and fails at `12 ≥ |V(C₆⁴)| = 10`, so the failure is not
a counting accident. -/
example : RamseyProp (C6k 4) 13 ∧ ¬RamseyProp (C6k 4) 12 :=
  ⟨ramseyProp_C6k 4 le_rfl, lemma_2_5 4⟩

example : ramseyNumber (C6k 4) = 13 := Paper.theorem_1_1 4 le_rfl ⟨2, rfl⟩

/-! ## Zigzags and Lemma 2.3: each disjunct can fail -/

example : HasZigzag (fun (_ : Fin 3) (_ : Fin 2) => True) univ univ :=
  ⟨0, mem_univ _, 0, mem_univ _, 1, mem_univ _, 1, mem_univ _, 2, mem_univ _,
    by decide, by decide, by decide, by decide, trivial, trivial, trivial, trivial⟩

/-- With no red edges there is no zigzag (so Lemma 2.3 must give a blue hexagon). -/
example : ¬HasZigzag (fun (_ : Fin 7) (_ : Fin 5) => False) univ univ := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩
  exact h

/-- With all edges red there is no blue hexagon (so Lemma 2.3 must give a zigzag). -/
example : ¬∃ x1 ∈ (univ : Finset (Fin 7)), ∃ x2 ∈ (univ : Finset (Fin 7)),
    ∃ x3 ∈ (univ : Finset (Fin 7)), ∃ u1 ∈ (univ : Finset (Fin 5)),
    ∃ u2 ∈ (univ : Finset (Fin 5)), ∃ u3 ∈ (univ : Finset (Fin 5)),
      x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧ u1 ≠ u2 ∧ u1 ≠ u3 ∧ u2 ≠ u3 ∧
      ¬(fun (_ : Fin 7) (_ : Fin 5) => True) x1 u2 ∧
      ¬(fun (_ : Fin 7) (_ : Fin 5) => True) x3 u2 ∧
      ¬(fun (_ : Fin 7) (_ : Fin 5) => True) x3 u1 ∧
      ¬(fun (_ : Fin 7) (_ : Fin 5) => True) x2 u1 ∧
      ¬(fun (_ : Fin 7) (_ : Fin 5) => True) x2 u3 ∧
      ¬(fun (_ : Fin 7) (_ : Fin 5) => True) x1 u3 := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩
  exact h trivial

/-! ## Lemma 3.1: a balanced colouring of `K₁₃` (`k = 4`) -/

/-- The circulant `C₁₃(1, 2, 3)`. -/
def circ : SimpleGraph (Fin 13) := StarAux.circulant 13 3

instance : DecidableRel circ.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ((i - j).val ≤ 3 ∨ (j - i).val ≤ 3)))

theorem circ_reg : ∀ x, circ.degree x = 4 + 2 := by decide

theorem circ_coreg : ∀ x, circᶜ.degree x = 4 + 2 := by decide

/-- The hypotheses of Lemma 3.1 hold for `circ` with `k = 4`. -/
theorem lemma31_nonvacuous : ∀ v, HasC6kAt circ 4 v ∨ HasC6kAt circᶜ 4 v :=
  Paper.lemma_3_1 circ 4 (by norm_num) rfl circ_reg circ_coreg

/-! ## Remark 4.2 and Lemma 4.1: a red star in `K₁₃` (`k = 4`) -/

/-- The red graph: a star centred at `0`. -/
def star13 : SimpleGraph (Fin 13) where
  Adj i j := i ≠ j ∧ (i = 0 ∨ j = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel star13.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (i = 0 ∨ j = 0)))

/-- `A₀ ⊆ N_R(0)` with `|A₀| = k + 3 = 7`. -/
def A0 : Finset (Fin 13) := {1, 2, 3, 4, 5, 6, 7}

/-- The hypotheses of Remark 4.2 hold with `v = 0`, `A₀ = {1, …, 7}` and the blue hexagon
`1 8 2 9 3 10`. -/
theorem remark42_nonvacuous :
    HasC6kAt star13 4 0 ∨ ∃ z ∈ ({1, 8, 2, 9, 3, 10} : Finset (Fin 13)), HasC6kAt star13ᶜ 4 z :=
  Paper.remark_4_2 star13 4 le_rfl rfl 0 A0 (by decide) (by decide)
    (IsHex.mk' (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- In this instance the red alternative of Remark 4.2 fails (the red graph has no hexagon), so
the conclusion is carried by the blue alternative. -/
theorem not_hasC6kAt_star13 : ¬HasC6kAt star13 4 0 := by
  rintro ⟨x1, x2, x3, x4, x5, h, -⟩
  have b := h.a23
  obtain ⟨-, h02, h03, -, -, -, -, -, -, -, -, -, -, -, -⟩ := h.ne
  simp only [star13] at b
  rcases b.2 with e | e
  · exact h02 e.symm
  · exact h03 e.symm

/-- The hypothesis of Lemma 4.1 can be met: the centre of the star has red degree `12 ≥ k + 3`. -/
example : ∃ v, 4 + 3 ≤ star13.degree v ∨ 4 + 3 ≤ star13ᶜ.degree v := ⟨0, Or.inl (by decide)⟩

end RamseyHexagon.NonVacuity
