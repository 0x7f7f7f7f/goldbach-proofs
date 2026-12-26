import Mathlib

theorem Conjectures.MolsTen.HeatEquationMaximumPrincipleBound : ∀ (u ul ur r m M : ℝ), 0 ≤ r → r ≤ 1 / 2 → m ≤ u → u ≤ M → m ≤ ul → ul ≤ M → m ≤ ur → ur ≤ M → u + r * (ul - 2 * u + ur) = (1 - 2 * r) * u + r * ul + r * ur ∧ m ≤ u + r * (ul - 2 * u + ur) ∧ u + r * (ul - 2 * u + ur) ≤ M ∧ (1 - 2 * r) + r + r = 1 := by
  intro u ul ur r m M hr0 hr2 hmu huM hmul hulM hmur hurM
  have hc : (0 : ℝ) ≤ 1 - 2 * r := by linarith
  refine ⟨by ring, ?_, ?_, by ring⟩
  · have h1 := mul_le_mul_of_nonneg_left hmu hc
    have h2 := mul_le_mul_of_nonneg_left hmul hr0
    have h3 := mul_le_mul_of_nonneg_left hmur hr0
    nlinarith [h1, h2, h3]
  · have h1 := mul_le_mul_of_nonneg_left huM hc
    have h2 := mul_le_mul_of_nonneg_left hulM hr0
    have h3 := mul_le_mul_of_nonneg_left hurM hr0
    nlinarith [h1, h2, h3]
