import Mathlib

theorem Conjectures.MolsTen.StrassenMultiplicationCountingBound : ∀ (k : ℕ), 7 ^ k ≤ 8 ^ k ∧ 8 ^ k ≤ 9 ^ k ∧ 7 ^ (k + 1) = 7 * 7 ^ k ∧ 7 ^ k + 7 ^ k ≤ 2 * 8 ^ k := by
  intro k
  have h1 : (7 : ℕ) ^ k ≤ 8 ^ k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have h2 : (8 : ℕ) ^ k ≤ 9 ^ k :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) k
  refine ⟨h1, h2, by rw [pow_succ]; ring, by omega⟩
