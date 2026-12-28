import Mathlib

theorem Conjectures.CenterManuscripts.QuartzMarigoldLedger : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ (a : ℚ × ℚ × ℚ × ℚ × ℚ) (x1 y1 x2 y2 x3 y3 m n : ℚ), (W a).toAffine.Equation x1 y1 → (W a).toAffine.Equation x2 y2 → (W a).toAffine.Equation x3 y3 → y1 = m * x1 + n → y2 = m * x2 + n → y3 = m * x3 + n → x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 → (x1 + x2 + x3 = m ^ 2 + a.1 * m - a.2.1 ∧ x1 * x2 + x1 * x3 + x2 * x3 = a.2.2.2.1 - 2 * m * n - a.1 * n - a.2.2.1 * m ∧ x1 * x2 * x3 = n ^ 2 + a.2.2.1 * n - a.2.2.2.2)) := by
  intro W a x1 y1 x2 y2 x3 y3 m n h1 h2 h3 hy1 hy2 hy3 hd12 hd13 hd23
  rw [WeierstrassCurve.Affine.equation_iff] at h1 h2 h3
  have e1 : x1 ^ 3 + (a.2.1 - m ^ 2 - a.1 * m) * x1 ^ 2 + (a.2.2.2.1 - 2 * m * n - a.1 * n - a.2.2.1 * m) * x1 + (a.2.2.2.2 - n ^ 2 - a.2.2.1 * n) = 0 := by
    have h1' : y1 ^ 2 + a.1 * x1 * y1 + a.2.2.1 * y1 = x1 ^ 3 + a.2.1 * x1 ^ 2 + a.2.2.2.1 * x1 + a.2.2.2.2 := h1
    rw [hy1] at h1'
    linear_combination - h1'
  have e2 : x2 ^ 3 + (a.2.1 - m ^ 2 - a.1 * m) * x2 ^ 2 + (a.2.2.2.1 - 2 * m * n - a.1 * n - a.2.2.1 * m) * x2 + (a.2.2.2.2 - n ^ 2 - a.2.2.1 * n) = 0 := by
    have h2' : y2 ^ 2 + a.1 * x2 * y2 + a.2.2.1 * y2 = x2 ^ 3 + a.2.1 * x2 ^ 2 + a.2.2.2.1 * x2 + a.2.2.2.2 := h2
    rw [hy2] at h2'
    linear_combination - h2'
  have e3 : x3 ^ 3 + (a.2.1 - m ^ 2 - a.1 * m) * x3 ^ 2 + (a.2.2.2.1 - 2 * m * n - a.1 * n - a.2.2.1 * m) * x3 + (a.2.2.2.2 - n ^ 2 - a.2.2.1 * n) = 0 := by
    have h3' : y3 ^ 2 + a.1 * x3 * y3 + a.2.2.1 * y3 = x3 ^ 3 + a.2.1 * x3 ^ 2 + a.2.2.2.1 * x3 + a.2.2.2.2 := h3
    rw [hy3] at h3'
    linear_combination - h3'
  have d12 : (x1 - x2) * (x1 ^ 2 + x1 * x2 + x2 ^ 2 + (a.2.1 - m ^ 2 - a.1 * m) * (x1 + x2) + (a.2.2.2.1 - 2 * m * n - a.1 * n - a.2.2.1 * m)) = 0 := by
    linear_combination e1 - e2
  have A12 : x1 ^ 2 + x1 * x2 + x2 ^ 2 + (a.2.1 - m ^ 2 - a.1 * m) * (x1 + x2) + (a.2.2.2.1 - 2 * m * n - a.1 * n - a.2.2.1 * m) = 0 := by
    rcases mul_eq_zero.mp d12 with h | h
    · exact (hd12 (sub_eq_zero.mp h)).elim
    · exact h
  have d13 : (x1 - x3) * (x1 ^ 2 + x1 * x3 + x3 ^ 2 + (a.2.1 - m ^ 2 - a.1 * m) * (x1 + x3) + (a.2.2.2.1 - 2 * m * n - a.1 * n - a.2.2.1 * m)) = 0 := by
    linear_combination e1 - e3
  have A13 : x1 ^ 2 + x1 * x3 + x3 ^ 2 + (a.2.1 - m ^ 2 - a.1 * m) * (x1 + x3) + (a.2.2.2.1 - 2 * m * n - a.1 * n - a.2.2.1 * m) = 0 := by
    rcases mul_eq_zero.mp d13 with h | h
    · exact (hd13 (sub_eq_zero.mp h)).elim
    · exact h
  have dsum : (x2 - x3) * (x1 + x2 + x3 + (a.2.1 - m ^ 2 - a.1 * m)) = 0 := by
    linear_combination A12 - A13
  have hsum0 : x1 + x2 + x3 + (a.2.1 - m ^ 2 - a.1 * m) = 0 := by
    rcases mul_eq_zero.mp dsum with h | h
    · exact (hd23 (sub_eq_zero.mp h)).elim
    · exact h
  have hsum : x1 + x2 + x3 = m ^ 2 + a.1 * m - a.2.1 := by
    linear_combination hsum0
  have hpair : x1 * x2 + x1 * x3 + x2 * x3 = a.2.2.2.1 - 2 * m * n - a.1 * n - a.2.2.1 * m := by
    linear_combination - A12 + (x1 + x2) * hsum0
  have hprod : x1 * x2 * x3 = n ^ 2 + a.2.2.1 * n - a.2.2.2.2 := by
    linear_combination e1 - x1 ^ 2 * hsum0 + x1 * hpair
  exact ⟨hsum, hpair, hprod⟩
