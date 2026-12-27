import Mathlib

theorem Conjectures.MolsTen.KalmanGainUpdateCertificate : ∀ (P R x z : ℝ), 0 < P → 0 < R → 0 < P / (P + R) ∧ P / (P + R) < 1 ∧ (1 - P / (P + R)) * P = P * R / (P + R) ∧ (1 - P / (P + R)) * P < P ∧ (1 - P / (P + R)) * P < R ∧ x + P / (P + R) * (z - x) = (1 - P / (P + R)) * x + P / (P + R) * z := by
  intro P R x z hP hR
  have hsum : (0 : ℝ) < P + R := by linarith
  have hK1 : P / (P + R) < 1 := by
    rw [div_lt_one hsum]; linarith
  have hpost : (1 - P / (P + R)) * P = P * R / (P + R) := by
    field_simp
    ring
  refine ⟨by positivity, hK1, hpost, ?_, ?_, by ring⟩
  · rw [hpost, div_lt_iff₀ hsum]
    nlinarith [mul_pos hP hR]
  · rw [hpost, div_lt_iff₀ hsum]
    nlinarith [mul_pos hP hR]
