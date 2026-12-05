import RamseyHexagon.Defs

/-! Sanity checks on the definition of `C6k` (not part of the proof). -/

open RamseyHexagon SimpleGraph

instance (k : ℕ) : DecidableRel (C6k k).Adj := fun a b => by
  rcases a with a | a <;> rcases b with b | b <;> simp only [C6k] <;> infer_instance

-- `C₆ᵏ` has `k + 6` vertices.
example (k : ℕ) : Fintype.card (Fin 6 ⊕ Fin k) = k + 6 := by simp [add_comm]

-- For small `k`: the centre has degree `k + 2`, the other cycle vertices degree 2,
-- the leaves degree 1, and there are `k + 6` edges.
example : (C6k 3).degree (.inl 0) = 5 := by decide
example : ∀ i : Fin 6, i ≠ 0 → (C6k 3).degree (.inl i) = 2 := by decide
example : ∀ j : Fin 3, (C6k 3).degree (.inr j) = 1 := by decide
example : (C6k 3).edgeFinset.card = 9 := by decide
example : (C6k 4).edgeFinset.card = 10 := by decide
-- The cycle is 0-1-2-3-4-5-0.
example : (C6k 0).Adj (.inl 0) (.inl 1) ∧ (C6k 0).Adj (.inl 1) (.inl 2) ∧
    (C6k 0).Adj (.inl 2) (.inl 3) ∧ (C6k 0).Adj (.inl 3) (.inl 4) ∧
    (C6k 0).Adj (.inl 4) (.inl 5) ∧ (C6k 0).Adj (.inl 5) (.inl 0) := by decide
example : ¬(C6k 0).Adj (.inl 0) (.inl 2) ∧ ¬(C6k 0).Adj (.inl 0) (.inl 3) := by decide
