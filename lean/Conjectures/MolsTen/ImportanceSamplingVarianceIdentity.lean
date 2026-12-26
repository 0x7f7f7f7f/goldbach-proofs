import Mathlib

theorem Conjectures.MolsTen.ImportanceSamplingVarianceIdentity : ∀ (p q f g : ℝ), 0 < q → q < 1 → q * ((p / q) * f) + (1 - q) * (((1 - p) / (1 - q)) * g) = p * f + (1 - p) * g ∧ q * ((p / q) * f - (p * f + (1 - p) * g)) ^ 2 + (1 - q) * (((1 - p) / (1 - q)) * g - (p * f + (1 - p) * g)) ^ 2 = q * ((p / q) * f) ^ 2 + (1 - q) * (((1 - p) / (1 - q)) * g) ^ 2 - (p * f + (1 - p) * g) ^ 2 ∧ 0 ≤ q * ((p / q) * f - (p * f + (1 - p) * g)) ^ 2 + (1 - q) * (((1 - p) / (1 - q)) * g - (p * f + (1 - p) * g)) ^ 2 := by
  intro p q f g hq0 hq1
  have hq : q ≠ 0 := ne_of_gt hq0
  have h1q : (1 : ℝ) - q ≠ 0 := by
    intro h
    apply absurd hq1
    linarith [sub_eq_zero.mp h]
  have hmean : q * ((p / q) * f) + (1 - q) * (((1 - p) / (1 - q)) * g)
      = p * f + (1 - p) * g := by
    field_simp
  have hnn : 0 ≤ q * ((p / q) * f - (p * f + (1 - p) * g)) ^ 2
      + (1 - q) * (((1 - p) / (1 - q)) * g - (p * f + (1 - p) * g)) ^ 2 := by
    have h1 := mul_nonneg (le_of_lt hq0)
      (sq_nonneg ((p / q) * f - (p * f + (1 - p) * g)))
    have h2 := mul_nonneg (show (0 : ℝ) ≤ 1 - q by linarith)
      (sq_nonneg (((1 - p) / (1 - q)) * g - (p * f + (1 - p) * g)))
    linarith
  refine ⟨hmean, ?_, hnn⟩
  have hvar : ∀ (A B μ : ℝ), q * A + (1 - q) * B = μ →
      q * (A - μ) ^ 2 + (1 - q) * (B - μ) ^ 2
        = q * A ^ 2 + (1 - q) * B ^ 2 - μ ^ 2 := by
    intro A B μ hμ
    linear_combination (-2 * μ) * hμ
  exact hvar _ _ _ hmean
