import Conjectures.GeneralizedRamanujan.AlgebraicTripleIntegration.AlgebraicIntegration

namespace ResearchSupport.Defs.Ramanujan.Integration
noncomputable section
open Matrix.SpecialLinearGroup

def diagonal : ℂˣ →* SL where
  toFun z := diag2 z (Units.ne_zero z)
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag2_coe]
  map_mul' x y := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diag2_coe, Matrix.diagonal_apply, Matrix.mul_apply, mul_comm]

theorem diagUpper (z : ℂˣ) (t : ℂ) :
    diagonal z * upper t * (diagonal z)⁻¹ = upper ((z : ℂ)^2 * t) := by
  apply mul_inv_eq_iff_eq_mul.mpr
  change diag2 (z : ℂ) (Units.ne_zero z) * _ = _ * diag2 (z : ℂ) (Units.ne_zero z)
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag2_coe,upper,transvection_coe,Matrix.mul_apply,
      Matrix.single_apply,Matrix.diagonal_apply]
  field_simp

theorem diagLower (z : ℂˣ) (t : ℂ) :
    diagonal z * lower t * (diagonal z)⁻¹ = lower ((↑z⁻¹ : ℂ)^2 * t) := by
  apply mul_inv_eq_iff_eq_mul.mpr
  change diag2 (z : ℂ) (Units.ne_zero z) * _ = _ * diag2 (z : ℂ) (Units.ne_zero z)
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag2_coe,lower,transvection_coe,Matrix.mul_apply,
      Matrix.single_apply,Matrix.diagonal_apply]
  field_simp

end
end ResearchSupport.Defs.Ramanujan.Integration
