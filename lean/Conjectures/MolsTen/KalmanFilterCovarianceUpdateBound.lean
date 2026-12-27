import Mathlib

theorem Conjectures.MolsTen.KalmanFilterCovarianceUpdateBound : ∀ (P R : ℝ), 0 < P → 0 < R → 0 < P / (P + R) ∧ P / (P + R) < 1 ∧ (1 - P / (P + R)) * P = P * R / (P + R) ∧ (1 - P / (P + R)) * P < P ∧ (1 - P / (P + R)) * P < R := by
  intro P R hP hR
  have hPR : 0 < P + R := by linarith
  have hK : 0 < P / (P + R) := div_pos hP hPR
  have hK1 : P / (P + R) < 1 := by
    rw [div_lt_one hPR]
    linarith
  have heq : (1 - P / (P + R)) * P = P * R / (P + R) := by
    field_simp
    ring
  refine ⟨hK, hK1, heq, ?_, ?_⟩
  · rw [heq, div_lt_iff₀ hPR]
    nlinarith [mul_pos hP hP]
  · rw [heq, div_lt_iff₀ hPR]
    nlinarith [mul_pos hR hR]
