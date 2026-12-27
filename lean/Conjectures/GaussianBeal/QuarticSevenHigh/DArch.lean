import Conjectures.GaussianBeal.CubeLargePair.PairLimits

/- When b is very small, compare c^7 to a^3 instead. The product of the
   two branches is then small, so their joint term at infinity loses
   only one third of log 2. -/
noncomputable section

namespace G347D
open SeventeenThreeHighMaster

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical
open PairN

open GaussDSharp (pair_split Estimate)


private lemma cube23 (z : ℂ) : (‖z‖ ^ ((2:ℝ)/3)) ^ (3:ℕ) = ‖z‖ ^ (2:ℕ) := by
  rw [← Real.rpow_mul_natCast (norm_nonneg z),
    show (2:ℝ)/3*↑(3:ℕ) = ↑(2:ℕ) by norm_num, Real.rpow_natCast]

set_option maxHeartbeats 1200000 in
private lemma cube_sum {a b U V A : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 < U) (hv : 0 < V) (hA : 0 < A)
    (hp : a^3*b^3 = U) (hs : a^3+b^3 = 2*(Real.sqrt A + Real.sqrt V))
    (ht : Real.sqrt A ≤ Real.sqrt V + Real.sqrt U)
    (hc : 2048*Real.sqrt U ≤ Real.sqrt V) :
    log (a+b)/2 ≤ log V/12 + log 2/3 + 0.006 := by
  have h1 : (a+b)^3 ≥ Real.sqrt V := by
    have p := Real.sqrt_nonneg A
    have q := Real.sqrt_nonneg V
    linarith only [p,q,hs,show 0 ≤ a^2*b by positivity,show 0 ≤ a*b^2 by positivity]
  have h2 : V ≤ ((a+b)^3)^2 := by
    simpa only [Real.sq_sqrt hv.le] using pow_le_pow_left₀ (Real.sqrt_nonneg V) h1 2
  have h3 : 2048^2 * U ≤ V := by
    have h := pow_le_pow_left₀ (by positivity) hc 2
    rwa [mul_pow, Real.sq_sqrt hu.le, Real.sq_sqrt hv.le] at h
  have h4 : 128 * (a*b) ≤ (a+b)^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
    rw [mul_pow, mul_pow, hp]
    linarith only [h2,h3,hu]
  have h5 : (a+b)^3 ≤ (1+1/32)*2^2*Real.sqrt V := by
    linarith only [hs,ht,hc,Real.sqrt_nonneg V,mul_le_mul_of_nonneg_right h4 (add_nonneg ha hb)]
  have h6 := log_le_log ((Real.sqrt_pos.mpr hv).trans_le h1) h5
  rw [log_pow,log_mul (by norm_num) (by positivity),log_mul (by norm_num) (by norm_num),
    log_pow,log_sqrt hv.le] at h6
  push_cast at h6
  linarith only [h6,Real.log_le_sub_one_of_pos (show (0:ℝ)<1+1/32 by norm_num)]

set_option maxHeartbeats 1200000 in
lemma skew {U V A : ℝ} (hu : 0 < U) (hv : 0 < V) (ha : 0 < A)
    (hsmall : log U + 22*log 2 ≤ log V) {x y : ℂ}
    (hx : ‖x‖^2 = Real.sqrt A) (hy : ‖y‖^2 = Real.sqrt V)
    (hxy : ‖x^2-y^2‖ = Real.sqrt U) :
    termInfinity (x+y) (x-y) ≤ log V/12 + log 2/3 + 0.006 +
      0.01718 * (log A - log V + log 2) := by
  have hsmall' : (2:ℝ)^11*Real.sqrt U ≤ Real.sqrt V := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_sqrt hu.le, log_sqrt hv.le]
    push_cast
    linarith
  have hc : 2048*Real.sqrt U ≤ Real.sqrt V := by norm_num at hsmall'; exact hsmall'
  have ht : Real.sqrt A ≤ Real.sqrt V + Real.sqrt U := by
    have h := norm_add_le (x^2-y^2) (y^2)
    rw [sub_add_cancel,hxy,norm_pow,norm_pow,hx,hy] at h
    linarith only [h]
  have hrev : Real.sqrt V ≤ Real.sqrt A + Real.sqrt U := by
    have h := norm_sub_le (x^2) (x^2-y^2)
    rw [sub_sub_cancel,hxy,norm_pow,norm_pow,hx,hy] at h
    exact h
  have htwo : V ≤ 2*A := by
    have h : Real.sqrt V ≤ 1.4*Real.sqrt A := by linarith only [hc,hrev,Real.sqrt_nonneg A]
    have p := pow_le_pow_left₀ (Real.sqrt_nonneg V) h 2
    rw [mul_pow,Real.sq_sqrt hv.le,Real.sq_sqrt ha.le] at p
    linarith only [p,ha]
  have hlog := log_le_log hv htwo
  rw [log_mul (by norm_num) ha.ne'] at hlog
  apply le_add_of_le_of_nonneg _ (mul_nonneg (by norm_num) (by linarith only [hlog]))
  unfold termInfinity
  refine cube_sum (by positivity) (by positivity) hu hv ha ?_ ?_ ht hc
  · rw [cube23,cube23,← mul_pow,← norm_mul,← sq_sub_sq,hxy,Real.sq_sqrt hu.le]
  · rw [cube23,cube23,parallelogram_law_with_norm ℂ,hx,hy]

end G347D
end
