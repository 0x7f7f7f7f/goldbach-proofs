import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedPeriodSmooth
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open scoped ContDiff

namespace P61.Base.Seed
noncomputable section

private theorem glue_hasDeriv (n : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv n expNegInvGlue) (iteratedDeriv (n+1) expNegInvGlue x) x := by
  have hc : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  rw [iteratedDeriv_succ]
  exact ((contDiff_infty.mp hc (n+1)).differentiable_iteratedDeriv n
    (Nat.cast_lt.mpr n.lt_succ_self) x).hasDerivAt

theorem glue_ode (x : ℝ) : x^2 * iteratedDeriv 1 expNegInvGlue x = expNegInvGlue x := by
  have hd : HasDerivAt expNegInvGlue ((x⁻¹)^2 * expNegInvGlue x) x := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  rw [iteratedDeriv_one, hd.deriv]
  by_cases hx : x = 0
  · subst x
    simp
  · field_simp

theorem glue_recurrence (n : ℕ) (x : ℝ) :
    x^2 * iteratedDeriv (n+1) expNegInvGlue x =
      (1 - 2 * n * x) * iteratedDeriv n expNegInvGlue x -
        (n:ℝ) * (n - 1 : ℝ) * iteratedDeriv (n-1) expNegInvGlue x := by
  induction n generalizing x with
  | zero =>
    simpa using glue_ode x
  | succ n ih =>
    have hl := ((hasDerivAt_id' x).pow 2).mul (glue_hasDeriv (n+1) x)
    have hr := (((hasDerivAt_const x (1:ℝ)).sub
      ((hasDerivAt_id' x).const_mul (2 * (n:ℝ)))).mul (glue_hasDeriv n x)).sub
      ((glue_hasDeriv (n-1) x).const_mul ((n:ℝ) * (n - 1 : ℝ)))
    have hd := hl.unique (hr.congr_of_eventuallyEq (Filter.Eventually.of_forall ih))
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Nat.cast_succ] at hd ⊢
    cases n with
    | zero => norm_num at hd ⊢; linarith
    | succ n =>
      simp only [Pi.pow_apply, Pi.sub_apply, Nat.succ_sub_one, Nat.cast_succ] at hd ⊢
      linarith

theorem glue_flat (n : ℕ) {x : ℝ} (hx : x ≤ 0) :
    iteratedDeriv n expNegInvGlue x = 0 := by
  rcases hx.eq_or_lt with rfl|h
  · induction n with
    | zero => simp
    | succ n ih =>
      have he := glue_recurrence (n+1) 0
      simpa [ih] using he.symm
  · have he : expNegInvGlue =ᶠ[nhds x] fun _ => (0:ℝ) := by
      filter_upwards [gt_mem_nhds h] with y hy
      exact expNegInvGlue.zero_of_nonpos hy.le
    rw [he.iteratedDeriv_eq n, iteratedDeriv_const]
    simp

end
end P61.Base.Seed
