import Mathlib

theorem Conjectures.MolsTen.DropoutScalingVarianceIdentity : ∀ (p x : ℝ), 0 < p → p ≤ 1 → p * (x / p) ^ 2 = x ^ 2 / p ∧ p * (x / p - x) ^ 2 + (1 - p) * (0 - x) ^ 2 = x ^ 2 * (1 - p) / p ∧ x ^ 2 ≤ x ^ 2 / p := by
  intro p x hp hp1
  have hp' : p ≠ 0 := ne_of_gt hp
  have hdiff : x ^ 2 / p - x ^ 2 = x ^ 2 * (1 - p) / p := by
    field_simp <;> ring
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, ?_⟩
  have hnn : 0 ≤ x ^ 2 * (1 - p) / p :=
    div_nonneg (mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hp1))
      (le_of_lt hp)
  linarith
