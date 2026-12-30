import Mathlib

theorem Conjectures.LanglandsBridges.DanusOrthogonalFormComparison : (by
  classical
  exact
    ∀ (k Γ I : Type) [Field k] [Group Γ] [Fintype I] [DecidableEq I]
      (B A : Matrix I I k) (r t : Γ →* Matrix I I k) (χ : Γ → kˣ),
      IsUnit B → B.transpose = B → IsUnit A →
      (∀ g, t g * A = A * r g) →
      (∀ g, (r g).transpose * B * r g = (χ g).val • B) →
      (∀ g, (t g).transpose * B * t g = (χ g).val • B) →
      let D := B⁻¹ * (A.transpose * B * A)
      IsUnit D ∧ D.transpose * B = B * D ∧
      (∀ g, Commute D (r g)) ∧
      ∀ C : Matrix I I k, C * C = D → C.transpose * B = B * C →
        (∀ g, Commute C (r g)) →
        let U := A * C⁻¹
        IsUnit U ∧ U.transpose * B * U = B ∧ ∀ g, t g * U = U * r g) := by
  classical
  intro k Γ I _ _ _ _ B A r t χ hB hsym hA hint hr ht D
  have hBD : B * D = A.transpose * B * A := by
    dsimp only [D]
    rw [← mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB), one_mul]
  clear_value D
  have hAT : IsUnit A.transpose := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hA
  have hD : IsUnit D := by
    have h : IsUnit (B * D) := hBD.symm ▸ (hAT.mul hB).mul hA
    exact isUnit_of_mul_isUnit_right h
  refine ⟨hD, ?_, ?_, ?_⟩
  · have h := congrArg Matrix.transpose hBD
    rw [Matrix.transpose_mul, hsym, Matrix.transpose_mul, Matrix.transpose_mul,
        hsym, Matrix.transpose_transpose, ← mul_assoc] at h
    exact h.trans hBD.symm
  · intro g
    have hrg : IsUnit (r g).transpose := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp ((Group.isUnit g).map r)
    apply (hrg.mul hB).mul_left_cancel
    calc
      (r g).transpose * B * (D * r g)
          = (r g).transpose * (B * D) * r g := by simp only [mul_assoc]
      _ = (A * r g).transpose * B * (A * r g) := by
        rw [hBD, Matrix.transpose_mul]
        simp only [mul_assoc]
      _ = A.transpose * ((t g).transpose * B * t g) * A := by
        rw [← hint g, Matrix.transpose_mul]
        simp only [mul_assoc]
      _ = (χ g).val • (A.transpose * B * A) := by
        rw [ht g, Matrix.mul_smul, Matrix.smul_mul]
      _ = (r g).transpose * B * (r g * D) := by
        rw [← hBD, ← mul_assoc, hr g, Matrix.smul_mul]
  · intro C hsq hself hcomm U
    have hC : IsUnit C := by
      have h : IsUnit (C * C) := by rw [hsq]; exact hD
      exact isUnit_of_mul_isUnit_left h
    have hCT : IsUnit C.transpose := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hC
    have hUC : U * C = A := by
      dsimp only [U]
      rw [mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hC), mul_one]
    clear_value U
    refine ⟨isUnit_of_mul_isUnit_left (show IsUnit (U * C) by rwa [hUC]), ?_, ?_⟩
    · apply hCT.mul_left_cancel
      apply hC.mul_right_cancel
      calc
        C.transpose * (U.transpose * B * U) * C
            = (U * C).transpose * B * (U * C) := by
                rw [Matrix.transpose_mul]
                simp only [mul_assoc]
        _ = C.transpose * B * C := by rw [hUC, ← hBD, hself, mul_assoc, hsq]
    · intro g
      apply hC.mul_right_cancel
      rw [mul_assoc, hUC, hint g, mul_assoc, ← (hcomm g).eq, ← mul_assoc, hUC]
