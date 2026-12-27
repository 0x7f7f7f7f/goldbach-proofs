import Conjectures.TriangleLogSaving.Ze02.Axis.Factors
import Conjectures.TriangleLogSaving.Za01.Gamma.Vertical

/- Vertical comparison after shifting by two avoids the endpoint of
   the Euler product estimate for the Gamma function. -/
noncomputable section
open ZetaWindow
open scoped Real
namespace GridStability
namespace Axis

private theorem shifted_vertical {z : ℂ} (hz : line z) :
    ‖Complex.Gammaℝ (13/4)‖ ≤ Real.exp (z.im^2) * ‖Complex.Gammaℝ (z+2)‖ := by
  have hr : (z+2).re = 13/4 := by
    rw [Complex.add_re, show z.re = 5/4 from hz]
    norm_num
  have hi : (z+2).im = z.im := by simp
  have h := ZetaWindow.Gamma.vertical ((z+2)/2) (by rw [Complex.div_ofNat_re, hr]; norm_num)
  rw [Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_div, Complex.ofReal_ofNat,
    hr, hi, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_ofNat] at h
  have he : (z.im / 2)^2 / (2 * ((13/4) / 2 - 1)) ≤ z.im^2 := by
    rw [show 2 * ((13/4 : ℝ) / 2 - 1) = 5/4 by norm_num]
    linarith [sq_nonneg z.im]
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, norm_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    Complex.div_ofNat_re, Complex.div_ofNat_re, Complex.neg_re, Complex.neg_re,
    hr, show (13/4:ℂ).re = 13/4 by norm_num, mul_left_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he) (norm_nonneg _)))
    (Real.rpow_nonneg Real.pi_pos.le _)

theorem xi_scaled {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : line z)
    (hl : c ≤ ‖riemannZeta z‖) :
    π * (1/4) * ‖Complex.Gammaℝ (13/4)‖ * c ≤ Real.exp (z.im^2) * ‖xi z‖ := by
  have ha : 1/4 ≤ ‖z-1‖ := by
    apply le_trans _ (Complex.re_le_norm (z-1))
    rw [Complex.sub_re, Complex.one_re, show z.re = 5/4 from hz]
    norm_num
  rw [xi_shifted hz, norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg Real.pi_pos.le]
  calc
    _ ≤ π * ‖z-1‖ * (Real.exp (z.im^2) * ‖Complex.Gammaℝ (z+2)‖) * ‖riemannZeta z‖ :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left ha Real.pi_pos.le)
        (shifted_vertical hz) (norm_nonneg _) (by positivity)) hl hc.le (by positivity)
    _ = _ := by ring

theorem absorb_constant {d : ℝ} (hd : 0 < d) (y : ℝ) :
    Real.exp (y^2) * Real.exp (-(1+|Real.log d|)*(1+y^2)) ≤ d := by
  rw [← Real.exp_add, ← Real.le_log_iff_exp_le hd]
  nlinarith [neg_abs_le (Real.log d), mul_nonneg (abs_nonneg (Real.log d)) (sq_nonneg y)]

end Axis
end GridStability
