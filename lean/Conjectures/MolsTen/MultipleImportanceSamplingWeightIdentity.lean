import Mathlib

theorem Conjectures.MolsTen.MultipleImportanceSamplingWeightIdentity : ∀ (p q r f : ℝ), 0 < p → 0 < q → 0 < r → p / (p + q + r) + q / (p + q + r) + r / (p + q + r) = 1 ∧ (p / (p + q + r)) * (f / p) + (q / (p + q + r)) * (f / q) + (r / (p + q + r)) * (f / r) = 3 * f / (p + q + r) ∧ p / (p + q + r) < 1 ∧ 0 < q / (p + q + r) := by
  intro p q r f hp hq hr
  have hS : p + q + r ≠ 0 := by positivity
  have hSpos : 0 < p + q + r := by positivity
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, ?_, by positivity⟩
  rw [div_lt_one hSpos]
  linarith
