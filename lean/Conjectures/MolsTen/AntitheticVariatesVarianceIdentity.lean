import Mathlib

theorem Conjectures.MolsTen.AntitheticVariatesVarianceIdentity : (∀ (n : ℕ) (x : Fin n → ℝ) (μ : ℝ), ∑ i, (x i + (2 * μ - x i)) / 2 = (n : ℝ) * μ ∧ ∑ i, ((x i + (2 * μ - x i)) / 2 - μ) ^ 2 = 0 ∧ ∑ i, x i + ∑ i, (2 * μ - x i) = 2 * ((n : ℝ) * μ)) := by
  intros
  simp_all
  nlinarith
