import Mathlib

theorem Conjectures.MolsTen.FenwickTreeUpdateCountingBound : ∀ (n b steps : ℕ), 2 ^ b ≤ n → n < 2 ^ (b + 1) → steps ≤ b + 1 → 2 ^ steps ≤ 2 ^ (b + 1) ∧ n < 2 * 2 ^ b ∧ steps - 1 ≤ b ∧ (b = 0 → steps ≤ 1) := by
  intro n b steps hb hn hs
  refine ⟨Nat.pow_le_pow_right (by norm_num) hs, ?_, by omega,
    fun h => by omega⟩
  have hsucc : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
  omega
