import Mathlib

theorem Conjectures.MolsTen.ProofOfWorkDifficultyBound : ∀ (d : ℕ), 0 < 1 / (2 : ℝ) ^ d ∧ 1 / (2 : ℝ) ^ d * (2 : ℝ) ^ d = 1 ∧ 1 / (2 : ℝ) ^ (d + 1) = (1 / 2) * (1 / (2 : ℝ) ^ d) ∧ 1 / (2 : ℝ) ^ (d + 1) ≤ 1 / (2 : ℝ) ^ d ∧ (1 : ℝ) ≤ (2 : ℝ) ^ d := by
  intro d
  have hpow : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  refine ⟨by positivity, div_mul_cancel₀ 1 (ne_of_gt hpow), by
    rw [pow_succ]
    field_simp, ?_, one_le_pow₀ (by norm_num)⟩
  rw [pow_succ]
  apply one_div_le_one_div_of_le hpow
  nlinarith [hpow]
