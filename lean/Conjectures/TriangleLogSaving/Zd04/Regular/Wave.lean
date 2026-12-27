import Conjectures.TriangleLogSaving.Zd04.Basic

noncomputable section
open Set Metric Real ZetaWindow
namespace HalfLog

namespace Regular

def kernel (z : ℂ) : ℂ := jacobiTheta z - 1

lemma kernel_diff : DifferentiableOn ℂ kernel {z : ℂ | 0 < z.im} :=
  fun _ hz => ((differentiableAt_jacobiTheta hz).sub_const 1).differentiableWithinAt

lemma kernel_analytic (l : ℕ) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (iteratedDeriv l kernel) z := by
  induction l with
  | zero =>
    rw [iteratedDeriv_zero]
    exact kernel_diff.analyticAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
  | succ l ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

/- Keep both the constant and the degree n terms of the exponential series. -/
private lemma power_bound {y : ℝ} (hy : 0 < y) {n : ℕ} (hn : 1 ≤ n) :
    y^n ≤ (exp (π*y) - 1) * (n.factorial : ℝ) := by
  have h0 : 1 ≤ ∑ k ∈ Finset.range n, y^k / (k.factorial : ℝ) := by
    simpa using Finset.single_le_sum (f := fun k : ℕ => y^k / (k.factorial : ℝ))
      (fun k _ => by positivity) (Finset.mem_range.mpr (show 0 < n from hn))
  have h := (Real.sum_le_exp_of_nonneg hy.le (n+1)).trans
    (Real.exp_monotone (show y ≤ π*y from le_mul_of_one_le_left hy.le (by linarith [pi_gt_three])))
  rw [Finset.sum_range_succ] at h
  exact (div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ))).mp (by linarith)

lemma kernel_bound (n : ℕ) (hn : 1 ≤ n) {z : ℂ} (hz : 0 < z.im) :
    ‖kernel z‖ * z.im^n ≤ 2 * (n.factorial : ℝ) := by
  have hp : 0 < exp (π*z.im) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have h : ‖kernel z‖ ≤ 2 / (exp (π*z.im) - 1) := by
    refine (norm_jacobiTheta_sub_one_le hz).trans_eq ?_
    rw [neg_mul, exp_neg, show 1 - (exp (π*z.im))⁻¹ =
        (exp (π*z.im) - 1) / exp (π*z.im) by
      rw [sub_div, div_self (exp_pos _).ne', one_div]]
    field_simp
  refine (mul_le_mul h (power_bound hz hn) (by positivity) (by positivity)).trans_eq ?_
  field_simp

private lemma half_im {z w : ℂ} (hw : w ∈ closedBall z (z.im/2)) :
    z.im/2 ≤ w.im := by
  have h := (abs_le.mp (Complex.abs_im_le_norm (w-z))).1
  rw [Complex.sub_im] at h
  rw [mem_closedBall, dist_eq_norm] at hw
  linarith

lemma kernel_deriv_bound (n l : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im →
      ‖iteratedDeriv l kernel z‖ * z.im^(n+l) ≤ C := by
  refine ⟨(l.factorial : ℝ) * (2 * n.factorial) * 2^(n+l), by positivity, fun z hz => ?_⟩
  have hr : 0 < z.im/2 := by positivity
  have hd : DiffContOnCl ℂ kernel (ball z (z.im/2)) :=
    kernel_diff.diffContOnCl_ball fun _ hw => hr.trans_le (half_im hw)
  have hb (w : ℂ) (hw : w ∈ sphere z (z.im/2)) :
      ‖kernel w‖ ≤ 2 * (n.factorial : ℝ) / (z.im/2)^n := by
    have hy := half_im (sphere_subset_closedBall hw)
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hy n) (norm_nonneg _)).trans
      (kernel_bound n hn (hr.trans_le hy))
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l hr hd hb
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ z.im^(n+l))).trans_eq ?_
  rw [pow_add, pow_add, div_pow, div_pow]
  field_simp

def scale (z : ℂ) (x : ℝ) : ℂ := z * Real.exp (2*x)

lemma scale_im (z : ℂ) (x : ℝ) : (scale z x).im = z.im * Real.exp (2*x) := by
  simp only [scale, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

lemma scale_pos {z : ℂ} (hz : 0 < z.im) (x : ℝ) : 0 < (scale z x).im := by
  rw [scale_im]
  positivity

end Regular

open Regular in
theorem wave_bound (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im → ∀ x : ℝ,
      ‖wave z x‖ * (z.im * Real.exp (2*x))^n ≤ C := by
  refine ⟨2 * (n.factorial : ℝ), by positivity, fun z hz x => ?_⟩
  rw [← scale_im]
  exact kernel_bound n hn (scale_pos hz x)

end HalfLog
