import Mathlib

theorem Conjectures.Goldbach.SurplusAffineWeightPiecewise :
    ∀ L Z : ℝ, ∀ d : ℕ, 0 < L → 0 < Z → 0 < d →
      max (-(Real.log (Z / (d : ℝ)) / L)) 0 =
        if (d : ℝ) ≤ Z then 0 else Real.log ((d : ℝ) / Z) / L := by
  intro L Z d hL hZ hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases h : (d : ℝ) ≤ Z
  · rw [if_pos h]
    apply max_eq_right
    have hlog : 0 ≤ Real.log (Z / (d : ℝ)) :=
      Real.log_nonneg (by rw [le_div_iff₀ hdR]; simpa using h)
    have : 0 ≤ Real.log (Z / (d : ℝ)) / L := div_nonneg hlog hL.le
    linarith
  · rw [if_neg h]
    push_neg at h
    have hlog : Real.log (Z / (d : ℝ)) = -Real.log ((d : ℝ) / Z) := by
      rw [Real.log_div hZ.ne' hdR.ne', Real.log_div hdR.ne' hZ.ne']
      ring
    have hpos : 0 < Real.log ((d : ℝ) / Z) :=
      Real.log_pos (by rw [lt_div_iff₀ hZ]; simpa using h)
    have hval : -(Real.log (Z / (d : ℝ)) / L) = Real.log ((d : ℝ) / Z) / L := by
      rw [hlog]; ring
    rw [hval]
    apply max_eq_left
    exact (div_pos hpos hL).le
