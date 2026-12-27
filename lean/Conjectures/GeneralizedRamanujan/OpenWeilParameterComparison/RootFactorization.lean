import Conjectures.GeneralizedRamanujan.OpenWeilParameterComparison.MatrixVelocity

namespace ResearchSupport.Defs.Ramanujan.Integration
open Matrix.SpecialLinearGroup
open scoped Topology
noncomputable section

def cartanCurve (t : ℂ) : SL :=
  lower (-(t/(1+t))) * (upper 1 * lower t * upper (-1)) * upper (t/(1+t))

theorem gaussIdentity (a t : ℂ) (h : 1 + a*t ≠ 0) :
    upper a * lower t * upper (-a) =
      lower (t/(1+a*t)) * diagonal (Units.mk0 (1+a*t) h) * upper (-a^2*t/(1+a*t)) := by
  change _ = lower (t/(1+a*t)) * diag2 (1+a*t) h * upper (-a^2*t/(1+a*t))
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diag2_coe,upper,lower,transvection_coe,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.single_apply,Matrix.diagonal_apply] <;> field_simp [h] <;> ring_nf <;> field_simp [show 1+t*a ≠ 0 by rwa [mul_comm t]] <;> ring

theorem upperSum (s t : ℂ) : upper (s+t) = upper s * upper t :=
  transvection_add zero_ne_one s t
theorem lowerSum (s t : ℂ) : lower (s+t) = lower s * lower t :=
  transvection_add one_ne_zero s t

@[simp] theorem upperZero : upper 0 = 1 := by
  have hh := upperSum 0 0
  rw [zero_add] at hh
  exact mul_left_cancel (show upper 0 * upper 0 = upper 0 * 1 by rw [← hh,mul_one])

@[simp] theorem lowerZero : lower 0 = 1 := by
  have hh := lowerSum 0 0
  rw [zero_add] at hh
  exact mul_left_cancel (show lower 0 * lower 0 = lower 0 * 1 by rw [← hh,mul_one])

theorem cartanEq (t : ℂ) (h : 1+t ≠ 0) : cartanCurve t = diagonal (Units.mk0 (1+t) h) := by
  unfold cartanCurve
  have eq := gaussIdentity 1 t (by simpa using h)
  simp only [one_mul,one_pow,neg_mul,neg_div] at eq
  rw [eq,← mul_assoc,← mul_assoc,← lowerSum,neg_add_cancel,lowerZero,one_mul,mul_assoc,
    ← upperSum,neg_add_cancel,upperZero,mul_one]

@[simp] theorem cartanZero : cartanCurve 0 = 1 := by
  rw [cartanEq 0 (by simp),show Units.mk0 (1+(0 : ℂ)) (by simp) = 1 by ext; simp,map_one]

theorem flipRoot (t : ℂ) : lower t = (upper 1 * lower (-1) * upper 1) * upper (-t) *
    (upper (-1) * lower 1 * upper (-1)) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [upper,lower,transvection_coe,Matrix.mul_apply,Fin.sum_univ_two,Matrix.single_apply]

theorem gaussNear (a : ℂ) :
    (fun t => upper a * lower t * upper (-a)) =ᶠ[𝓝 (0 : ℂ)]
    (fun t => lower (t/(1+a*t)) * cartanCurve (a*t) * upper (-a^2*t/(1+a*t))) := by
  have hh : ∀ᶠ t : ℂ in 𝓝 0, 1+a*t ≠ 0 :=
    (show ContinuousAt (fun t : ℂ => 1+a*t) 0 by fun_prop).eventually_ne (by simp)
  filter_upwards [hh] with t ht
  rw [cartanEq _ ht,gaussIdentity a t ht]

end
end ResearchSupport.Defs.Ramanujan.Integration
