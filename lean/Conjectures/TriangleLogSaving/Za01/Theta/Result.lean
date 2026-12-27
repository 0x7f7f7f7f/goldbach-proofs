import Conjectures.TriangleLogSaving.Za01.Theta.Estimates

noncomputable section
open Real
namespace ZetaWindow
open Theta

theorem theta_diff (x : ℝ) : DifferentiableAt ℝ theta x := by
  rw [theta_eq]
  exact (moment_deriv 0 x).differentiableAt

theorem theta_second (x : ℝ) : HasDerivAt (deriv theta) (phi x + theta x / 4) x := by
  rw [theta_eq, phi_eq, deriv_moment]
  convert ((moment_deriv 0 x).const_mul (rate 0)).fun_sub
    ((moment_deriv 1 x).const_mul 2) using 1
  norm_num [rate]
  ring

theorem theta_decay (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      |iteratedDeriv j theta x| ≤ C * Real.exp ((1/2 + 2*(j:ℝ))*x - Real.pi*Real.exp (2*x)) := by
  rw [theta_eq]
  simpa only [Nat.zero_add, rightBound, rate, weight] using moment_decay j 0

theorem phi_smooth (k : ℕ) : ContDiff ℝ k phi := by
  rw [phi_eq]
  exact (contDiff_const.mul (moment_smooth k 2)).sub (contDiff_const.mul (moment_smooth k 1))

open HurwitzZeta in
private lemma theta_kernel (x : ℝ) :
    theta x = exp (x/2) / 2 * (cosKernel 0 (exp (2*x)) - 1) := by
  refine HasSum.tsum_eq ?_
  have h := (hasSum_nat_cosKernel₀ 0 (exp_pos (2*x))).mul_left (exp (x/2) / 2)
  rw [AddCircle.coe_zero] at h
  refine h.congr_fun (fun n => ?_)
  simp only [mul_zero, zero_mul, Real.cos_zero, mul_one, neg_mul]
  rw [sub_eq_add_neg, exp_add]
  ring

open HurwitzZeta in
theorem theta_sym (x : ℝ) :
    theta (-x) = theta x + (Real.exp (x/2) - Real.exp (-x/2))/2 := by
  have h := evenKernel_functional_equation 0 (exp (2*x))
  rw [evenKernel_eq_cosKernel_of_zero, ← Real.exp_mul,
    show 2*x*(1/2) = x by ring, one_div, ← Real.exp_neg, one_div, ← Real.exp_neg] at h
  rw [theta_kernel, theta_kernel, h, mul_neg, mul_sub _ (exp (-x) * _) _,
    ← mul_assoc _ (exp (-x)) _]
  rw [div_mul_eq_mul_div (exp (x/2)) 2 (exp (-x)), ← exp_add,
    show x / 2 + -x = -x / 2 by ring]
  ring

private lemma theta_sym_deriv (x : ℝ) : deriv theta (-x) * (-1) =
    deriv theta x + (exp (x/2) + exp (-x/2))/4 := by
  have hl : HasDerivAt (fun y : ℝ => theta (-y)) (deriv theta (-x) * (-1)) x :=
    (theta_diff (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
  rw [funext theta_sym] at hl
  have hp := ((hasDerivAt_id' x).div_const 2).exp
  have hn := ((hasDerivAt_neg x).div_const 2).exp
  apply hl.unique
  convert (theta_diff x).hasDerivAt.fun_add ((hp.fun_sub hn).div_const 2) using 1
  ring

theorem phi_sym : sym phi := by
  intro x
  have hl : HasDerivAt (fun y : ℝ => deriv theta (-y) * (-1))
      (((phi (-x) + theta (-x) / 4) * (-1)) * (-1)) x :=
    ((theta_second (-x)).comp x (hasDerivAt_neg x)).mul_const (-1)
  rw [funext theta_sym_deriv] at hl
  have hp := ((hasDerivAt_id' x).div_const 2).exp
  have hn := ((hasDerivAt_neg x).div_const 2).exp
  have he := hl.unique ((theta_second x).fun_add ((hp.fun_add hn).div_const 4))
  rw [theta_sym] at he
  linarith

theorem phi_decay (k : ℕ) : decay (9/2 + 2*(k:ℝ)) (iteratedDeriv k phi) := by
  obtain ⟨C, hC, h⟩ := phi_right k
  refine ⟨C, hC, fun x => ?_⟩
  have he : |iteratedDeriv k phi x| = |iteratedDeriv k phi (abs x)| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    rw [abs_of_nonpos hx]
    have hs := iteratedDeriv_comp_neg k phi x
    rw [show (fun y => phi (-y)) = phi from funext phi_sym, smul_eq_mul] at hs
    simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using congrArg abs hs
  rw [he]
  exact h |x| (abs_nonneg x)

theorem phi_lower (x : ℝ) :
    Real.exp (9/2*|x| - Real.pi*Real.exp (2*|x|)) ≤ phi x := by
  have he : phi |x| = phi x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    rw [abs_of_nonpos hx, phi_sym]
  exact (phi_lower_right (abs_nonneg x)).trans_eq he

end ZetaWindow
