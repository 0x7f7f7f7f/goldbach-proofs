import Conjectures.TriangleLogSaving.Ze02.Basic

/- The Gaussian Mellin integral in logarithmic coordinates. -/
noncomputable section
open MeasureTheory
open scoped Real
namespace GridStability.Axis

def damping (u : ℝ) : ℝ := Real.exp (-(π * Real.exp (2*u)))

def gaussian (s : ℂ) (u : ℝ) : ℂ := Complex.exp (s*u) * damping u

private theorem gaussian_change (s : ℂ) (u : ℝ) :
    Real.exp u • ((Real.exp u : ℂ) ^ (s - 1) •
      (Real.exp (-(π * Real.exp u ^ (2 : ℝ))) : ℂ)) = gaussian s u := by
  rw [Complex.real_smul, smul_eq_mul, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos u).ne'), ← Complex.ofReal_log (Real.exp_pos u).le,
    Real.log_exp, ← Real.exp_mul, mul_comm u (2 : ℝ), gaussian, damping]
  rw [← mul_assoc, Complex.ofReal_exp u, ← Complex.exp_add]
  ring_nf

private theorem exponential_mellin {s : ℂ} (hs : 0 < s.re) :
    mellin (fun t : ℝ => (Real.exp (-t) : ℂ)) s = Complex.Gamma s := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, mellin]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  exact mul_comm _ _

theorem integral_gaussian {s : ℂ} (hs : 0 < s.re) :
    (∫ u : ℝ, gaussian s u) = Complex.Gammaℝ s / 2 := by
  let F : ℝ → ℂ := fun t => (Real.exp (-t) : ℂ)
  have he : (∫ u : ℝ, gaussian s u) =
      mellin (fun t : ℝ => F (π * t ^ (2 : ℝ))) s := by
    rw [mellin, ← integral_comp_exp]
    exact integral_congr_ae (ae_of_all _ fun u => (gaussian_change s u).symm)
  rw [he, mellin_comp_rpow (fun t => F (π * t)) s 2, Complex.ofReal_ofNat,
    mellin_comp_mul_left F _ Real.pi_pos, show mellin F (s / 2) = Complex.Gamma (s / 2)
      from exponential_mellin (by rw [Complex.div_ofNat_re]; positivity),
    abs_of_pos two_pos, Complex.real_smul, smul_eq_mul, Complex.Gammaℝ_def, neg_div]
  push_cast
  ring

theorem integrable_gaussian {s : ℂ} (hs : 0 < s.re) : Integrable (gaussian s) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_gaussian hs]
  exact div_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs) two_ne_zero

private theorem norm_gaussian (s : ℂ) (u : ℝ) :
    (‖gaussian s u‖ : ℂ) = gaussian s.re u := by
  rw [gaussian, gaussian, norm_mul, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.norm_of_nonneg (show 0 ≤ damping u from (Real.exp_pos _).le)]
  rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul]

theorem norm_gamma_le_real {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gammaℝ s‖ ≤ ‖Complex.Gammaℝ (s.re : ℂ)‖ := by
  have hr : 0 < (s.re : ℂ).re := hs
  have h : (∫ u : ℝ, ‖gaussian s u‖) = ‖Complex.Gammaℝ (s.re : ℂ) / 2‖ := by
    rw [← integral_gaussian hr]
    simp_rw [← norm_gaussian s]
    rw [integral_complex_ofReal, Complex.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  have hn := norm_integral_le_integral_norm (μ := volume) (gaussian s)
  rw [h, integral_gaussian hs, norm_div, norm_div, Complex.norm_two] at hn
  linarith

end GridStability.Axis
