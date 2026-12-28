import Conjectures.TriangleLogSaving.Bv02.Base

open Finset

namespace BV

private abbrev Params := ℝ × ℝ × ℝ × ℝ × ℝ

private theorem joint (W : ℂ → ℂ) (hw : Differentiable ℂ W)
    (m : WithTop ℕ∞) : ContDiff ℝ m (fun p : Params =>
      obs W p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have hw' : ContDiff ℝ m W := hw.contDiff.restrict_scalars ℝ
  have h : ContDiff ℝ m (fun p : Params => 1 + p.1 * p.2.2.2.2) := by fun_prop
  have h₁ : ContDiff ℝ m (fun p : Params => (W ((1 + p.1 * p.2.2.2.2 : ℝ) : ℂ)).re) :=
    Complex.reCLM.contDiff.comp (hw'.comp (Complex.ofRealCLM.contDiff.comp h))
  unfold obs
  exact h₁.mul (by fun_prop)

theorem smooth (W : ℂ → ℂ) (hw : Differentiable ℂ W)
    (d : ℕ) (h b c e : ℝ) : ContDiff ℝ d (obs W h b c e) := by
  exact (joint W hw d).comp (f := fun x : ℝ => (h,b,c,e,x)) (by fun_prop)

private theorem jet_joint (W : ℂ → ℂ) (hw : Differentiable ℂ W)
    (k : ℕ) (m : WithTop ℕ∞) : ContDiff ℝ m (fun p : Params =>
      jet W k p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  induction k generalizing m with
  | zero => simpa only [jet, iteratedDeriv_zero] using joint W hw m
  | succ k ih =>
    let F := fun p : Params => jet W k p.1 p.2.1 p.2.2.1 p.2.2.2.1
    have hF : ContDiff ℝ (m+1) (Function.uncurry F) :=
      (ih (m+1)).comp (f := fun p : Params × ℝ =>
        (p.1.1,p.1.2.1,p.1.2.2.1,p.1.2.2.2.1,p.2)) (by fun_prop)
    have hx : ContDiff ℝ m (fun p : Params => p.2.2.2.2) := by fun_prop
    simp only [jet, iteratedDeriv_succ]
    exact (hF.fderiv_succ hx).clm_apply (contDiff_const (c := (1 : ℝ)))

theorem jet_cont (W : ℂ → ℂ) (hw : Differentiable ℂ W)
    (k : ℕ) : Continuous (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      jet W k p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :=
  (jet_joint W hw k 0).continuous

private theorem rotate (W : ℂ → ℂ) (k : ℕ) (hk : 1 ≤ k) (b c e x : ℝ) :
    iteratedDeriv k (obs W 0 b c e) x = (W 1).re * b^k *
      ((c * (Complex.I^k).re - e * (Complex.I^k).im) * Real.cos (b*x) -
       (c * (Complex.I^k).im + e * (Complex.I^k).re) * Real.sin (b*x)) := by
  have hb : HasDerivAt (fun t : ℝ => b*t) b x := by
    simpa using (hasDerivAt_id' x).const_mul b
  induction k, hk using Nat.le_induction generalizing x with
  | base =>
    unfold obs
    simp only [iteratedDeriv_one, zero_mul, add_zero, Complex.ofReal_one, pow_one,
      Complex.I_re, Complex.I_im]
    refine Eq.trans ((((hb.cos.const_mul c).const_add 1).sub (hb.sin.const_mul e)).const_mul
      (W 1).re).deriv ?_
    ring
  | succ k hk ih =>
    have h := fun t : ℝ => ih t (by simpa using (hasDerivAt_id' t).const_mul b)
    rw [iteratedDeriv_succ, funext h]
    refine Eq.trans (((hb.cos.const_mul (c * (Complex.I^k).re - e * (Complex.I^k).im)).sub
      (hb.sin.const_mul (c * (Complex.I^k).im + e * (Complex.I^k).re))).const_mul
        ((W 1).re * b^k)).deriv ?_
    simp only [pow_succ, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring

theorem jet_zero (W : ℂ → ℂ) (k : ℕ) (hk : 1 ≤ k) (b c e : ℝ) :
    jet W k 0 b c e 0 = (W 1).re * b^k *
      (c * (Complex.I^k).re - e * (Complex.I^k).im) := by
  simpa only [jet, mul_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero] using
    rotate W k hk b c e 0

end BV
