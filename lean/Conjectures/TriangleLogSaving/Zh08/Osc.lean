import Conjectures.TriangleLogSaving.Zh08.Defs

open MeasureTheory
namespace MoveEight

theorem osc_cont (k : ℤ) : Continuous (osc k) := by
  unfold osc
  fun_prop

private theorem osc_formula (k : ℤ) (u : ℝ) :
    osc k u = 2 * (1 - Real.cos (2 * Real.pi * (k : ℝ) * u)) := by
  unfold osc
  rw [mul_comm Complex.I, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * (k : ℝ) * u)]

theorem osc_avg (k : ℤ) (a : ℝ) (ha : 0 < a) (hk : a ≤ 2*|(k:ℝ)|) :
    1 ≤ a/2 * (∫ u in Set.Icc (0 : ℝ) (2/a), osc k u) := by
  let b := 2 * Real.pi * (k : ℝ)
  have hb : a ≤ |b| := by
    unfold b
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact hk.trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (abs_nonneg _))
  have hne := abs_pos.mp (ha.trans_le hb)
  have hd (u : ℝ) : HasDerivAt (fun x => 2 * (x - Real.sin (b * x) / b)) (osc k u) u := by
    have h := hasDerivAt_id' u
    rw [osc_formula, show 2 * (1 - Real.cos (b * u)) =
      2 * (1 - Real.cos (b * u) * (b * 1) / b) by field_simp]
    exact (h.sub ((h.const_mul b).sin.div_const b)).const_mul 2
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hd u) ((osc_cont k).intervalIntegrable (0 : ℝ) (2/a))
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2/a), hi]
  simp only [mul_zero, Real.sin_zero, zero_div, sub_zero]
  have hs : a * (Real.sin (b * (2/a)) / b) ≤ 1 := by
    rw [← mul_div_assoc]
    refine (le_abs_self _).trans ?_
    rw [abs_div, abs_mul, abs_of_pos ha, div_le_iff₀ (ha.trans_le hb), one_mul]
    exact (mul_le_of_le_one_right ha.le (Real.abs_sin_le_one _)).trans hb
  rw [show a / 2 * (2 * (2 / a - Real.sin (b * (2/a)) / b)) =
    2 - a * (Real.sin (b * (2/a)) / b) by field_simp]
  linarith

end MoveEight
