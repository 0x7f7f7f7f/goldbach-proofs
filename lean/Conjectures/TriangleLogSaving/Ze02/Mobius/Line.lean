import Conjectures.TriangleLogSaving.Ze02.Mobius.Smooth

noncomputable section
open MeasureTheory Set ZetaWindow HalfLog
open scoped ArithmeticFunction.Moebius
namespace GridStability.Mobius

theorem exp_mass {a : ℝ} (ha : a < 0) :
    (∫ x : ℝ, Real.exp (a * |x|)) = 2 * (-1 / a) := by
  rw [integral_comp_abs (f := fun x => Real.exp (a*x)), integral_exp_mul_Ioi ha,
    mul_zero, Real.exp_zero]

theorem exp_integrable {a : ℝ} (ha : a < 0) :
    Integrable fun x : ℝ => Real.exp (a * |x|) := by
  apply Integrable.of_integral_ne_zero
  rw [exp_mass ha]
  exact mul_ne_zero (by norm_num) (div_ne_zero (by norm_num) ha.ne)

variable {f : ℝ → ℝ} {s : ℂ}

theorem norm_weight (f : ℝ → ℝ) (hs : line s) (r : ℝ) :
    ‖weight f s r‖ = Real.exp (3/4*r) * |f r| := by
  rw [weight, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
  have he : ((s-1/2)*(r:ℂ)).re = 3/4*r := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      show s.re = 5/4 from hs]
    norm_num
  rw [he]

theorem weight_integrable (hf : ker f) (hb : bounded f) (hs : line s) :
    Integrable (weight f s) := by
  have hc := (hf.2.1.1 0).continuous
  apply (exp_integrable (by norm_num : (-1/4:ℝ) < 0)).mono'
  · exact Continuous.aestronglyMeasurable (by unfold weight; fun_prop)
  refine ae_of_all _ fun r => ?_
  rw [norm_weight f hs]
  refine (mul_le_mul_of_nonneg_left (value_bound hb r) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact Real.exp_monotone (by linarith [le_abs_self r])

/- Reserve one eighth of exponential decay on both ends of the line.
   The translation then costs at most one eighth of the Dirichlet exponent. -/
theorem tilted_bound (hb : bounded f) (r : ℝ) :
    |W f r| ≤ cost (9/8) * Real.exp (-(3/4*r) - 1/8*|r|) := by
  refine abs_sum_bound (by norm_num : (1:ℝ) < 9/8) ?_
  intro d
  rw [Real.norm_eq_abs, piece, abs_mul]
  refine (mul_le_mul (coeff_bound d) (value_bound hb _) (abs_nonneg _) (damp_nonneg _ _)).trans ?_
  by_cases hd : d = 0
  · subst d
    rw [damp_zero (by norm_num : (0:ℝ) < 1/2), zero_mul]
    exact mul_nonneg (damp_nonneg _ _) (Real.exp_pos _).le
  rw [damp_pos_eq _ hd, damp_pos_eq _ hd, ← Real.exp_add, ← Real.exp_add]
  have ht : |r| ≤ |r + Real.log d| + Real.log d := by
    have h := abs_sub (r + Real.log d) (Real.log d)
    rwa [add_sub_cancel_right, abs_of_nonneg (Real.log_natCast_nonneg d)] at h
  apply Real.exp_monotone
  linarith [le_abs_self (r + Real.log d), abs_nonneg (r + Real.log d)]

theorem series_weight_integrable (hf : ker f) (hb : bounded f) (hs : line s) :
    Integrable (weight (W f) s) := by
  have hc := (series_envelope hf hb).1.continuous
  apply ((exp_integrable (by norm_num : (-1/8:ℝ) < 0)).const_mul (cost (9/8))).mono'
  · exact Continuous.aestronglyMeasurable (by unfold weight; fun_prop)
  refine ae_of_all _ fun r => ?_
  rw [norm_weight _ hs]
  refine (mul_le_mul_of_nonneg_left (tilted_bound hb r) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

end GridStability.Mobius

