import Mathlib

theorem Conjectures.MolsTen.ChordRoutingDistanceHalvingBound : ∀ (d : ℕ → ℕ) (k : ℕ), (∀ i, 2 * d (i + 1) ≤ d i) → 2 ^ k * d k ≤ d 0 ∧ d k ≤ d 0 := by
  intro d k h
  have key : ∀ k, 2 ^ k * d k ≤ d 0 ∧ d k ≤ d 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        refine ⟨?_, by have := h k; omega⟩
        calc 2 ^ (k + 1) * d (k + 1) = 2 ^ k * (2 * d (k + 1)) := by
              rw [pow_succ]
              ring
          _ ≤ 2 ^ k * d k := Nat.mul_le_mul_left _ (h k)
          _ ≤ d 0 := ih.1
  exact key k
