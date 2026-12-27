import Conjectures.TriangleLogSaving.Ze02.Mobius.Line

noncomputable section
open MeasureTheory Set ZetaWindow HalfLog
open scoped ArithmeticFunction.Moebius
namespace GridStability.Mobius

variable {f : ℝ → ℝ} {s : ℂ}

def dirTerm (s : ℂ) (d : ℕ) : ℂ := LSeries.term (fun n => (μ n : ℂ)) s d

theorem dir_summable (hs : line s) : Summable (dirTerm s) := by
  have hr : 1 < s.re := by rw [show s.re = 5/4 from hs]; norm_num
  have h : Summable (LSeries.term 1 s) := LSeriesSummable_one_iff.mpr hr
  refine Summable.of_norm_bounded h.norm fun n => LSeries.norm_term_le s ?_
  simp only [Pi.one_apply, norm_one]
  norm_cast
  exact ArithmeticFunction.abs_moebius_le_one

def shifted (f : ℝ → ℝ) (s : ℂ) (d : ℕ) (r : ℝ) : ℂ :=
  dirTerm s d * weight f s (r + Real.log d)

theorem weighted_piece (f : ℝ → ℝ) (s : ℂ) (d : ℕ) (r : ℝ) :
    weight (piece f d) s r = shifted f s d r := by
  unfold shifted dirTerm weight piece coeff
  by_cases hd : d = 0
  · subst d
    simp [LSeries.term_def]
  rw [damp_pos_eq _ hd, LSeries.term_of_ne_zero hd,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hd : (d : ℂ) ≠ 0), div_eq_mul_inv (μ d : ℂ),
    ← Complex.exp_neg]
  have hlog : Complex.log (d:ℂ) = (Real.log d : ℂ) := by
    rw [Complex.ofReal_log (by positivity), Complex.ofReal_natCast]
  rw [hlog, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_intCast,
    Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_add]
  have h : Complex.exp ((s-1/2)*(r:ℂ)) * Complex.exp (-(1/2 * (Real.log d : ℂ))) =
      Complex.exp (-((Real.log d : ℂ)*s)) *
        Complex.exp ((s-1/2)*((r:ℂ) + Real.log d)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [mul_assoc, mul_left_comm _ (μ d : ℂ), ← mul_assoc (Complex.exp _), h]
  ring

theorem weighted_series (f : ℝ → ℝ) (s : ℂ) :
    weight (W f) s = fun r => ∑' d, shifted f s d r := by
  funext r
  rw [weight, W, Complex.ofReal_tsum, ← tsum_mul_left]
  exact tsum_congr fun d => weighted_piece f s d r

theorem shifted_norm_sum (hs : line s) (f : ℝ → ℝ) :
    Summable fun d => ∫ r : ℝ, ‖shifted f s d r‖ := by
  have he (d : ℕ) : (∫ r : ℝ, ‖shifted f s d r‖) =
      ‖dirTerm s d‖ * ∫ r : ℝ, ‖weight f s r‖ := by
    simp_rw [shifted, norm_mul]
    rw [integral_const_mul, integral_add_right_eq_self (fun r => ‖weight f s r‖)]
  simp_rw [he]
  exact (dir_summable hs).norm.mul_right _

theorem series_transform (hf : ker f) (hb : bounded f) (hs : line s) :
    trans f s = riemannZeta s * (∫ r : ℝ, weight (W f) s r) := by
  have hr : 1 < s.re := by rw [show s.re = 5/4 from hs]; norm_num
  have hz := LSeries_one_mul_Lseries_moebius hr
  rw [LSeries_one_eq_riemannZeta hr] at hz
  have hi (d : ℕ) : Integrable (shifted f s d) :=
    ((weight_integrable hf hb hs).comp_add_right (Real.log d)).const_mul _
  have he (d : ℕ) : (∫ r : ℝ, shifted f s d r) = dirTerm s d * trans f s := by
    unfold shifted
    rw [integral_const_mul, integral_add_right_eq_self]
    rfl
  rw [weighted_series, ← integral_tsum_of_summable_integral_norm hi (shifted_norm_sum hs f)]
  simp_rw [he]
  rw [tsum_mul_right, ← mul_assoc]
  change trans f s = riemannZeta s * LSeries (fun n => (μ n : ℂ)) s * trans f s
  rw [hz, one_mul]

end GridStability.Mobius

