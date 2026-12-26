import Mathlib

theorem Conjectures.MolsTen.GradientClippingCoordinateBound : ∀ (x c : ℝ), 0 ≤ c → |min (max x (-c)) c| ≤ c ∧ (min (max x (-c)) c) ^ 2 ≤ c ^ 2 ∧ (min (max x (-c)) c) ^ 2 ≤ x ^ 2 := by
  intro x c hc
  set y := min (max x (-c)) c with hy
  have hy1 : -c ≤ y :=
    le_min (le_max_right x (-c)) (by linarith)
  have hy2 : y ≤ c := min_le_right _ _
  refine ⟨abs_le.mpr ⟨hy1, hy2⟩,
    by nlinarith [(mul_nonneg (sub_nonneg.mpr hy2)
      (show (0 : ℝ) ≤ c + y by linarith))], ?_⟩
  by_cases h1 : x ≤ -c
  · have hyx : y = -c := by
      rw [hy, max_eq_right h1, min_eq_left (by linarith)]
    rw [hyx]
    nlinarith [mul_nonneg hc (show (0 : ℝ) ≤ -x - c by linarith),
      sq_nonneg (x + c)]
  · by_cases h2 : c ≤ x
    · have hyx : y = c := by
        rw [hy, max_eq_left (by linarith), min_eq_right h2]
      rw [hyx]
      nlinarith [mul_nonneg hc (show (0 : ℝ) ≤ x - c by linarith),
        sq_nonneg (x - c)]
    · have hyx : y = x := by
        rw [hy, max_eq_left (by linarith), min_eq_left (by linarith)]
      rw [hyx]
