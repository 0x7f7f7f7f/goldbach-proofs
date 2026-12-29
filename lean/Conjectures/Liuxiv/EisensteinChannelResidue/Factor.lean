import Mathlib

namespace EP
open Matrix
variable {m d : ℕ} (A P D : Matrix (Fin m) (Fin m) ℂ) (C : Matrix (Fin m) (Fin d) ℂ)

theorem factor (hp : A * P = 0) (w c : ℂ) (hw : w ≠ 0) :
    let K := A + w • D
    let M := K * (1-P) + D * P
    let T := (1-P) + w⁻¹ • P
    M.det ≠ 0 → K.det ≠ 0 ∧ ∀ a, c • (K⁻¹.mulVec (C.mulVec a)) =
      T.mulVec ((c • (M⁻¹ * C)).mulVec a) := by
  intro K M T hm
  have he : K * T = M := by
    unfold T M
    rw [Matrix.mul_add, Matrix.mul_smul, show K * P = w • (D * P) by
      unfold K
      rw [Matrix.add_mul, hp, zero_add, Matrix.smul_mul], inv_smul_smul₀ hw]
  have hk : K.det ≠ 0 := by
    rw [← he, det_mul] at hm
    exact left_ne_zero_of_mul hm
  have hki : T * M⁻¹ = K⁻¹ := by
    calc
      _ = K⁻¹ * (K * T) * M⁻¹ := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hk), Matrix.one_mul]
      _ = _ := by rw [he, Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm), Matrix.mul_one]
  refine ⟨hk, fun a => ?_⟩
  rw [smul_mulVec, mulVec_smul, mulVec_mulVec a T, ← Matrix.mul_assoc, hki, mulVec_mulVec]

end EP
