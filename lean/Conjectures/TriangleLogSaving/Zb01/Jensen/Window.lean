import Conjectures.TriangleLogSaving.Zb01.Basic
import Conjectures.TriangleLogSaving.Za01.Laplace.Result

noncomputable section
open Real Set MeasureTheory
open scoped ComplexConjugate Real ENat

namespace ZeroWindow.Jensen

/-- A compactly supported continuous window satisfies the decay hypothesis
of the bilateral Laplace differentiation theorem. -/
private lemma window_decay {f : ℝ → ℝ} {w : ℝ} (hf : win f w) :
    ZetaWindow.decay 0 f := by
  have hc : Continuous f := (hf.1 0).continuous
  let v : ℝ → ℝ := fun x => |f x| * exp (π * exp (2 * |x|))
  have hv : Continuous v := by
    unfold v
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -w) (b := w)).exists_bound_of_continuousOn hv.continuousOn
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x
  by_cases hx : w < 2 * |x|
  · rw [hf.2.2.2 x hx, abs_zero]
    exact mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (exp_pos _).le
  have hmem : x ∈ Icc (-w) w := abs_le.mp (by linarith [abs_nonneg x])
  rw [zero_mul, zero_sub, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  exact (le_abs_self (v x)).trans ((hC x hmem).trans (le_max_right _ _))

theorem entire {f : ℝ → ℝ} {w : ℝ} (hf : win f w) :
    Differentiable ℂ (ZetaWindow.trans f) :=
  ZetaWindow.trans_diff (hf.1 0).continuous (window_decay hf)

theorem mass_one {f : ℝ → ℝ} {w : ℝ} (hf : win f w) :
    ZetaWindow.trans f (1 / 2) = 1 := by
  simp only [ZetaWindow.trans, sub_self, zero_mul, Complex.exp_zero, one_mul]
  rw [integral_complex_ofReal, hf.2.2.1.2.2, Complex.ofReal_one]

private lemma derivative {f : ℝ → ℝ} {w : ℝ} (hf : win f w) (y : ℝ) (j : ℕ) :
    iteratedDeriv j (ZetaWindow.trans f) (rho y) = J f y j := by
  rw [ZetaWindow.trans_deriv (hf.1 0).continuous (window_decay hf)]
  simp only [ZetaWindow.J, J, rho, add_sub_cancel_left, Complex.ofReal_mul, mul_assoc]

private lemma moment_neg (f : ℝ → ℝ) (y : ℝ) (j : ℕ) :
    J f (-y) j = conj (J f y j) := by
  unfold J
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp only [neg_mul, Complex.ofReal_neg, mul_neg, map_mul, map_pow, Complex.conj_ofReal,
    ← Complex.exp_conj, Complex.conj_I]

/-- The same multiplicity is forced at the two reflected ordinates. -/
theorem two_orders {f : ℝ → ℝ} {w y : ℝ} (hf : win f w) (hk : kill f y) :
    (mu y : ℕ∞) ≤ analyticOrderAt (ZetaWindow.trans f) (rho y) ∧
    (mu y : ℕ∞) ≤ analyticOrderAt (ZetaWindow.trans f) (rho (-y)) := by
  constructor
  · rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ((entire hf).analyticAt _)]
    intro j hj
    rw [derivative hf, hk.2 j hj]
  · rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ((entire hf).analyticAt _)]
    intro j hj
    rw [derivative hf, moment_neg, hk.2 j hj, map_zero]

/-- Directional type of the centered transform of a probability window. -/
theorem directional_log {f : ℝ → ℝ} {w : ℝ} (hf : win f w) (hw : 0 ≤ w) (z : ℂ) :
    log ‖ZetaWindow.trans f z‖ ≤ (w / 2) * |(z - 1 / 2).re| := by
  let M := (w / 2) * |(z - 1 / 2).re|
  have hp := hf.2.2.1
  have hb : ‖ZetaWindow.trans f z‖ ≤ ∫ x : ℝ, exp M * f x := by
    refine norm_integral_le_of_norm_le (hp.2.1.const_mul _) ?_
    filter_upwards with x
    by_cases hx : w < 2 * |x|
    · simp [hf.2.2.2 x hx]
    rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hp.1 x)]
    apply mul_le_mul_of_nonneg_right _ (hp.1 x)
    apply exp_le_exp.mpr
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    calc
      _ ≤ |(z - 1 / 2).re * x| := le_abs_self _
      _ = |x| * |(z - 1 / 2).re| := by rw [abs_mul, mul_comm]
      _ ≤ M := mul_le_mul_of_nonneg_right (by linarith : |x| ≤ w / 2) (abs_nonneg _)
  rw [integral_const_mul, hp.2.2, mul_one] at hb
  rcases eq_zero_or_norm_pos (ZetaWindow.trans f z) with h | h
  · rw [h, norm_zero, log_zero]
    positivity
  · exact (log_le_iff_le_exp h).mpr hb

end ZeroWindow.Jensen
