import Conjectures.TriangleLogSaving.Ze02.Axis.Gaussian

/- Subtraction makes the logarithmic Gaussian integrable to the left
   of the imaginary axis. Its derivative shifts the Mellin variable by two. -/
noncomputable section
open MeasureTheory Set
open scoped Real
namespace GridStability.Axis

def subtracted (w : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (w*u) * ((damping u : ℂ) - 1)

theorem continuous_subtracted (w : ℂ) : Continuous (subtracted w) := by
  unfold subtracted damping
  fun_prop

private theorem norm_subtracted (w : ℂ) (u : ℝ) :
    ‖subtracted w u‖ = Real.exp (w.re*u) * (1 - damping u) := by
  have hd : damping u ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rw [subtracted, norm_mul, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hd),
    neg_sub]

theorem integrable_subtracted {w : ℂ} (hl : 0 < w.re + 2) (hr : w.re < 0) :
    Integrable (subtracted w) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · have h := integrableOn_exp_mul_Iic hl 0
    unfold IntegrableOn at h ⊢
    refine (h.mul_const π).mono' (continuous_subtracted w).aestronglyMeasurable
      (ae_of_all _ fun u => ?_)
    have hd : 1 - damping u ≤ π * Real.exp (2*u) := by
      unfold damping
      linarith [Real.add_one_le_exp (-(π * Real.exp (2*u)))]
    rw [norm_subtracted, add_mul, Real.exp_add, mul_assoc, mul_comm (Real.exp (2*u))]
    exact mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le
  · have h := integrableOn_exp_mul_Ioi hr 0
    unfold IntegrableOn at h ⊢
    refine h.mono' (continuous_subtracted w).aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [norm_subtracted]
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      (sub_le_self 1 (show 0 ≤ damping u from (Real.exp_pos _).le))

private theorem damping_deriv (u : ℝ) :
    HasDerivAt damping (-(2*π) * Real.exp (2*u) * damping u) u := by
  have he := (((hasDerivAt_id' u).const_mul (2 : ℝ)).exp.const_mul π).neg.exp
  refine he.congr_deriv ?_
  simp only [Pi.neg_apply, damping]
  ring

private theorem subtracted_deriv (w : ℂ) (u : ℝ) :
    HasDerivAt (subtracted w)
      (w * subtracted w u - (2 * π : ℂ) * gaussian (w + 2) u) u := by
  have he := ((hasDerivAt_id' u).ofReal_comp.const_mul w).cexp
  refine (he.mul ((damping_deriv u).ofReal_comp.sub_const 1)).congr_deriv ?_
  simp only [subtracted, gaussian, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_exp, add_mul, Complex.exp_add]
  ring

theorem integral_subtracted {w : ℂ} (hl : 0 < w.re + 2) (hr : w.re < 0) :
    (∫ u : ℝ, subtracted w u) = Complex.Gammaℝ w / 2 := by
  have hw : w ≠ 0 := ne_of_apply_ne Complex.re (by simpa using hr.ne)
  have hw' : 0 < (w + 2).re := by simpa using hl
  have hf := integrable_subtracted hl hr
  have hg := integrable_gaussian hw'
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable (subtracted_deriv w)
    ((hf.const_mul w).sub (hg.const_mul (2 * π : ℂ))) hf
  rw [integral_sub (hf.const_mul w) (hg.const_mul (2 * π : ℂ)), integral_const_mul,
    integral_const_mul, integral_gaussian hw', Complex.Gammaℝ_add_two hw] at hz
  apply mul_left_cancel₀ hw
  rw [sub_eq_zero.mp hz]
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

end GridStability.Axis
