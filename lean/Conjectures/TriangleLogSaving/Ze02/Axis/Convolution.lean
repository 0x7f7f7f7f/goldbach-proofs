import Conjectures.TriangleLogSaving.Ze02.Axis.Subtraction

/- On the imaginary axis the oscillatory factor is a translated Gaussian.
   The product measure is ordered with the translation parameter first. -/
noncomputable section
open MeasureTheory
open scoped Real
namespace GridStability
namespace Axis

private theorem axis_exponent (x r : ℝ) :
    Complex.exp (π * Complex.I * (Complex.I * Real.exp (2*x)) * Real.exp (2*r)) =
      (damping (r+x) : ℂ) := by
  rw [damping, mul_add, Real.exp_add, Complex.ofReal_exp (-(π * _)), Complex.ofReal_neg,
    Complex.ofReal_mul, Complex.ofReal_mul]
  congr 1
  rw [mul_assoc (π : ℂ), ← mul_assoc Complex.I, Complex.I_mul_I]
  ring

private theorem axis_product (W : ℝ → ℝ) (s : ℂ) (x r : ℝ) :
    Complex.exp (-(s-1/2)*x) * ((Real.exp (x/2) : ℂ) *
      ((Real.exp (r/2) : ℂ) * W r *
        (Complex.exp (π * Complex.I * (Complex.I * Real.exp (2*x)) * Real.exp (2*r)) - 1))) =
    weight W s r * subtracted (1-s) (r+x) := by
  rw [axis_exponent, weight, subtracted, Complex.ofReal_exp, Complex.ofReal_exp,
    Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_add]
  have he : Complex.exp (-(s-1/2)*x) * Complex.exp ((x : ℂ)/2) * Complex.exp ((r : ℂ)/2) =
      Complex.exp ((s-1/2)*r) * Complex.exp ((1-s)*(r+x)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  linear_combination (W r : ℂ) * ((damping (r+x) : ℂ) - 1) * he

theorem lap_axis (W : ℝ → ℝ) (s : ℂ) (x : ℝ) :
    lap (axis W) s x = ∫ r : ℝ, weight W s r * subtracted (1-s) (r+x) := by
  rw [lap, axis, pulse, ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun r => axis_product W s x r)

theorem integrable_product {W : ℝ → ℝ} (hW : Continuous W) {s : ℂ}
    (hi : Integrable (weight W s)) (hk : Integrable (subtracted (1-s))) :
    Integrable (Function.uncurry fun r x : ℝ => weight W s r * subtracted (1-s) (r+x))
      (volume.prod volume) := by
  have hc : Continuous (weight W s) := by unfold weight; fun_prop
  have hm := (hc.comp continuous_fst).mul
    ((continuous_subtracted (1-s)).comp (continuous_fst.add continuous_snd) :
      Continuous (fun p : ℝ × ℝ => subtracted (1-s) (p.1 + p.2)))
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact ae_of_all _ fun r => (hk.comp_add_left r).const_mul (weight W s r)
  · change Integrable (fun r : ℝ => ∫ x : ℝ, ‖weight W s r * subtracted (1-s) (r+x)‖)
    simp_rw [norm_mul, integral_const_mul,
      integral_add_left_eq_self (fun x => ‖subtracted (1-s) x‖)]
    exact hi.norm.mul_const _

end Axis
end GridStability
