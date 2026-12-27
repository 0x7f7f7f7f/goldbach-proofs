import Mathlib

theorem Conjectures.MolsTen.ProductQuantizationCodebookCountingBound : ∀ (m b : ℕ), 0 < m → (2 ^ b) ^ m = 2 ^ (b * m) ∧ m * 2 ^ b ≤ m * 2 ^ (b + 1) ∧ 2 ^ b ≤ 2 ^ (b * m) ∧ b * m ≤ 2 ^ (b * m) := by
  intro m b hm
  have hlt : ∀ u : ℕ, u < 2 ^ u := by
    intro u
    induction u with
    | zero => norm_num
    | succ u ih =>
      rw [pow_succ]
      have h : 0 < 2 ^ u := pow_pos (by norm_num) u
      omega
  refine ⟨by rw [← pow_mul],
    Nat.mul_le_mul_left m (pow_le_pow_right₀ (by norm_num) (by omega)),
    pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right b hm),
    (hlt (b * m)).le⟩
