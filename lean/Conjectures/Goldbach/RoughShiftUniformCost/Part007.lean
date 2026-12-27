import Conjectures.Goldbach.RoughShiftUniformCost.Part006
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! 上界筛在 3 到 3.09 这段的积分。双曲正弦估计也见研究台
ChenG3SwitchedUpper6633800.Sieve 的 upper_log。这里再积分一个三次多项式上界。 -/

namespace UniformCostResearch.RoughShift
open MeasureTheory Real
noncomputable section

def majorPoly (t : ℝ) := ((t-2) - (t-2)^2 + (t-2)^3) / 2
def majorPrim (t : ℝ) := (t-2)^2/4 - (t-2)^3/6 + (t-2)^4/8

theorem log_poly {t : ℝ} (ht : 2 ≤ t) : log (t-1) / t ≤ majorPoly t := by
  have hp : 0 < t-1 := by linarith
  have hl := Real.self_le_sinh_iff.mpr (log_nonneg (show 1 ≤ t-1 by linarith))
  rw [sinh_eq,exp_neg,exp_log hp] at hl
  apply (div_le_iff₀ (by linarith : 0 < t)).mpr
  refine hl.trans ?_
  have id : majorPoly t * t - (t-1-(t-1)⁻¹)/2 = t*(t-2)^4 / (2*(t-1)) := by
    unfold majorPoly
    field_simp
    ring
  apply sub_nonneg.mp
  rw [id]
  have : 0 < t := by linarith
  positivity

theorem major_deriv (t : ℝ) : HasDerivAt majorPrim (majorPoly t) t := by
  have h := (hasDerivAt_id' t).sub_const 2
  have d := (((h.pow 2).div_const 4).sub ((h.pow 3).div_const 6)).add ((h.pow 4).div_const 8)
  unfold majorPrim majorPoly
  convert d using 1
  push_cast
  ring

theorem integral_upper {s : ℝ} (hs : 3 ≤ s) :
    (∫ t in (2:ℝ)..(s-1), log (t-1) / t) ≤ majorPrim (s-1) := by
  have h : 2 ≤ s-1 := by linarith
  have hlog : ContinuousOn (fun t : ℝ => log (t-1)/t) (Set.Icc 2 (s-1)) := by
    apply ContinuousOn.div
    · exact (continuousOn_id.sub continuousOn_const).log
        (by intro t ht; change t-1 ≠ 0; linarith [ht.1])
    · exact continuousOn_id
    · intro t ht
      linarith [ht.1]
  have hint : IntervalIntegrable majorPoly volume 2 (s-1) := by
    exact (show Continuous majorPoly by unfold majorPoly; fun_prop).intervalIntegrable ..
  apply (intervalIntegral.integral_mono_on h (hlog.intervalIntegrable_of_Icc h) hint
    (fun _ ht => log_poly ht.1)).trans
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => major_deriv t) hint]
  norm_num [majorPrim]

/-- 与欧拉常数相消后的上筛因子。所有常数为有理数。 -/
def upperCoeff : ℝ := 2/param * (1+majorPrim (param-1))
def rawConst : ℝ := 4007649 / 1000000
def windowConst : ℝ := 400765 / 100000

theorem coeff_pos : 0 < upperCoeff := by norm_num [upperCoeff,majorPrim,param]

theorem coeff_check :
    (1+slack) * (upperCoeff+slack) ≤ rawConst * (1-slack) * (alpha-2*slack) := by
  norm_num [upperCoeff,majorPrim,param,slack,alpha,rawConst]

theorem window_check : rawConst + 20000*allowance ≤ windowConst := by
  norm_num [rawConst,windowConst,allowance]

end
end UniformCostResearch.RoughShift

/-! 高筛层的上因子。用对数变量的三次式控制第二段积分。 -/

namespace UniformCostResearch.RoughShift
open Real MeasureTheory Set Finset
noncomputable section

def logGap (x : ℝ) := (x+1)*log x - 2*(x-1)

theorem logGap_deriv {x : ℝ} (h : 1 ≤ x) :
    HasDerivAt logGap (log x - 1 + x⁻¹) x := by
  have hx := zero_lt_one.trans_le h
  have he := (((hasDerivAt_id' x).add_const 1).mul (hasDerivAt_log hx.ne')).sub
    (((hasDerivAt_id' x).sub_const 1).const_mul 2)
  unfold logGap
  convert he using 1
  field_simp
  ring

theorem logGap_nonneg {x : ℝ} (h : 1 ≤ x) : 0 ≤ logGap x := by
  have hg : MonotoneOn logGap (Ici 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (f' := fun t => log t - 1 + t⁻¹)
      (fun _ ht => (logGap_deriv ht).continuousAt.continuousWithinAt)
      (fun _ ht => (logGap_deriv (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have hp : 1 ≤ t := interior_subset ht
    have hl := log_le_sub_one_of_pos (inv_pos.mpr (zero_lt_one.trans_le hp))
    rw [log_inv] at hl
    linarith only [hl]
  simpa [logGap] using hg (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h

def logPoly (v : ℝ) := v^2/4 + v^3/12
def logSlope (t : ℝ) := (log (t-1)/2 + log (t-1)^2/4) / (t-1)

theorem logSlope_ge {t : ℝ} (h : 2 ≤ t) : log (t-1) / t ≤ logSlope t := by
  have ht : 0 < t := by linarith
  have hx : 1 ≤ t-1 := by linarith
  have hp : 0 < t-1 := by linarith
  have hg := logGap_nonneg hx
  unfold logGap at hg
  rw [logSlope,div_le_div_iff₀ ht hp]
  linarith only [mul_nonneg hg (log_nonneg hx)]

theorem logPoly_deriv {t : ℝ} (h : 2 ≤ t) :
    HasDerivAt (fun u => logPoly (log (u-1))) (logSlope t) t := by
  have ht : t-1 ≠ 0 := by linarith
  have hd := (hasDerivAt_id' t).sub_const 1
  have hl := (hasDerivAt_log ht).comp t hd
  have hs := ((hl.pow 2).div_const 4).add ((hl.pow 3).div_const 12)
  unfold logPoly logSlope
  convert hs using 1
  · rfl
  · simp only [Function.comp_apply]
    push_cast
    ring

theorem logIntegral_upper {s : ℝ} (hs : 3 ≤ s) :
    (∫ t in (2:ℝ)..(s-1), log (t-1) / t) ≤ logPoly (log (s-2)) := by
  have h : 2 ≤ s-1 := by linarith
  have hn (t : ℝ) (ht : t ∈ Icc 2 (s-1)) : t-1 ≠ 0 := by linarith [ht.1]
  have hl : ContinuousOn (fun t : ℝ => log (t-1)) (Icc 2 (s-1)) :=
    (continuousOn_id.sub continuousOn_const).log hn
  have hlog : ContinuousOn (fun t : ℝ => log (t-1)/t) (Icc 2 (s-1)) :=
    hl.div continuousOn_id (fun t ht => by change t ≠ 0; linarith [ht.1])
  have hp : ContinuousOn logSlope (Icc 2 (s-1)) :=
    ((hl.div_const _).add ((hl.pow 2).div_const _)).div (continuousOn_id.sub continuousOn_const) hn
  have hi : IntervalIntegrable logSlope volume 2 (s-1) := hp.intervalIntegrable_of_Icc h
  apply (intervalIntegral.integral_mono_on h (hlog.intervalIntegrable_of_Icc h) hi
    (fun _ ht => logSlope_ge ht.1)).trans
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht =>
    logPoly_deriv (by rw [uIcc_of_le h] at ht; exact ht.1)) hi]
  norm_num [logPoly,show s-1-1 = s-2 by ring]

end
end UniformCostResearch.RoughShift

/-! 筛层指数 0.5676。先给出足够的有理数余量，再处理趋于零的误差。 -/

namespace UniformCostResearch.RoughShift
open Real Finset
noncomputable section

def deepParam : ℝ := 3507768/1000000
def logCap : ℝ := 410631/1000000
def deepRate : ℝ := 369248/100000

theorem deepLevel_lt : (alpha-slack) * deepParam < 5676/10000 := by
  norm_num [alpha,slack,deepParam]

theorem cap_log : log (deepParam-2) ≤ logCap := by
  rw [Real.log_le_iff_le_exp (by norm_num [deepParam] : 0 < deepParam-2)]
  apply le_trans _ (sum_le_exp_of_nonneg (by norm_num [logCap]) 9)
  norm_num [sum_range_succ,logCap,deepParam,Nat.factorial]

theorem deep_integral :
    (∫ t in (2:ℝ)..(deepParam-1), log (t-1)/t) ≤ logPoly logCap := by
  apply (logIntegral_upper (by norm_num [deepParam] : 3 ≤ deepParam)).trans
  have hp := log_nonneg (by norm_num [deepParam] : 1 ≤ deepParam-2)
  unfold logPoly
  gcongr <;> exact cap_log

theorem deep_rate_lt :
    2 / (deepParam*(alpha-slack)) * (1+logPoly logCap) < deepRate := by
  norm_num [logPoly,logCap,deepParam,alpha,slack,deepRate]

end
end UniformCostResearch.RoughShift
