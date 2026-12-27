import Mathlib
import Conjectures.Goldbach.BsdClosureExportArithTests

noncomputable section

theorem Conjectures.Bsd.ClosureHwTwoColorUniformK : ∀ (r1 r2 cover charge debit N cost error K1 K2 : ℝ), 0 ≤ cost + error * cover → r1 - cover ≤ charge * (1 + 30 / N) - debit + K1 * (cost + error * cover) → r2 - cover ≤ charge * (1 + 30 / N) - debit + K2 * (cost + error * cover) → ∃ K : ℝ, 1 ≤ K ∧ K1 ≤ K ∧ K2 ≤ K ∧ r1 - cover ≤ charge * (1 + 30 / N) - debit + K * (cost + error * cover) ∧ r2 - cover ≤ charge * (1 + 30 / N) - debit + K * (cost + error * cover) ∧ ∀ K' : ℝ, K ≤ K' → r1 - cover ≤ charge * (1 + 30 / N) - debit + K' * (cost + error * cover) ∧ r2 - cover ≤ charge * (1 + 30 / N) - debit + K' * (cost + error * cover) := by
  intro r1 r2 cover charge debit N cost error K1 K2 hden h1 h2
  refine ⟨max 1 (max K1 K2), le_max_left _ _,
    (le_max_left K1 K2).trans (le_max_right _ _),
    (le_max_right K1 K2).trans (le_max_right _ _), ?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right
      ((le_max_left K1 K2).trans (le_max_right (1:ℝ) (max K1 K2))) hden
    linarith only [h1, h]
  · have h := mul_le_mul_of_nonneg_right
      ((le_max_right K1 K2).trans (le_max_right (1:ℝ) (max K1 K2))) hden
    linarith only [h2, h]
  · intro K' hK'
    have h := mul_le_mul_of_nonneg_right hK' hden
    have h1' : r1 - cover ≤ charge * (1 + 30 / N) - debit +
        max 1 (max K1 K2) * (cost + error * cover) := by
      have hh := mul_le_mul_of_nonneg_right
        ((le_max_left K1 K2).trans (le_max_right (1:ℝ) (max K1 K2))) hden
      linarith only [h1, hh]
    have h2' : r2 - cover ≤ charge * (1 + 30 / N) - debit +
        max 1 (max K1 K2) * (cost + error * cover) := by
      have hh := mul_le_mul_of_nonneg_right
        ((le_max_right K1 K2).trans (le_max_right (1:ℝ) (max K1 K2))) hden
      linarith only [h2, hh]
    exact ⟨by linarith only [h1', h], by linarith only [h2', h]⟩
