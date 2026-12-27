import Conjectures.Goldbach.RoughShiftExceptionalSet.Part008
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part010
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part019

/-! 直接比较逻辑函数与五次多项式，再积分得到第二段筛函数的七次上界。 -/

namespace ExceptionalSetResearch.RoughShift
open Real MeasureTheory Set
noncomputable section

def sigmoidUpper (u : ℝ) := 1/2 + u/4 - u^3/48 + u^5/480
def sigmoidDeriv (u : ℝ) := 1/4 - u^2/16 + u^4/96
def sigmoidGap (u : ℝ) := log (sigmoidUpper u) - log (1 - sigmoidUpper u) - u

theorem sigmoid_bounds {u : ℝ} (h : u ∈ Icc (0:ℝ) 1) :
    0 < sigmoidUpper u ∧ 0 < 1 - sigmoidUpper u := by
  have h₁ : u^3 ≤ 1 := pow_le_one₀ h.1 h.2
  have h₂ : u^5 ≤ 1 := pow_le_one₀ h.1 h.2
  unfold sigmoidUpper
  constructor
  · linarith only [h.1,h₁,pow_nonneg h.1 5]
  · linarith only [h.2,h₂,pow_nonneg h.1 3]

theorem sigmoid_deriv (u : ℝ) : HasDerivAt sigmoidUpper (sigmoidDeriv u) u := by
  have h := hasDerivAt_id' u
  have hh := ((((h.div_const 4).const_add (1/2)).sub ((h.pow 3).div_const 48))).add
    ((h.pow 5).div_const 480)
  unfold sigmoidUpper sigmoidDeriv
  convert hh using 1
  push_cast
  ring

theorem sigmoid_gap_deriv {u : ℝ} (h : u ∈ Icc (0:ℝ) 1) :
    HasDerivAt sigmoidGap (sigmoidDeriv u / sigmoidUpper u -
      (-sigmoidDeriv u) / (1 - sigmoidUpper u) - 1) u := by
  obtain ⟨h₁,h₂⟩ := sigmoid_bounds h
  have hd := sigmoid_deriv u
  exact ((hd.log h₁.ne').sub ((hd.const_sub 1).log h₂.ne')).sub (hasDerivAt_id' u)

theorem sigmoid_gap_nonneg {u : ℝ} (h : u ∈ Icc (0:ℝ) 1) : 0 ≤ sigmoidGap u := by
  have hg : MonotoneOn sigmoidGap (Icc 0 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (f' := fun v =>
      sigmoidDeriv v / sigmoidUpper v - (-sigmoidDeriv v) / (1 - sigmoidUpper v) - 1)
      (fun _ ht => (sigmoid_gap_deriv ht).continuousAt.continuousWithinAt)
      (fun _ ht => (sigmoid_gap_deriv (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    obtain ⟨ha,hb⟩ := sigmoid_bounds (interior_subset ht)
    have he : 0 ≤ sigmoidDeriv t - (sigmoidUpper t)*(1 - sigmoidUpper t) := by
      have heq : sigmoidDeriv t - (sigmoidUpper t)*(1 - sigmoidUpper t) =
          (-t^3/48+t^5/480)^2 + t^6/960 := by
        unfold sigmoidUpper sigmoidDeriv
        ring
      rw [heq]
      positivity
    field_simp
    linarith only [he]
  have h₀ : sigmoidGap 0 = 0 := by norm_num [sigmoidGap,sigmoidUpper]
  exact h₀ ▸ hg (left_mem_Icc.mpr zero_le_one) h h.1

theorem sharpSlope_bound {t : ℝ} (h : 2 ≤ t) (hu : log (t-1) ≤ 1) :
    t-1 ≤ t * sigmoidUpper (log (t-1)) := by
  have ht : 0 < t-1 := by linarith
  have hmem : log (t-1) ∈ Icc (0:ℝ) 1 := ⟨log_nonneg (by linarith),hu⟩
  have hg := sigmoid_gap_nonneg hmem
  obtain ⟨h₁,h₂⟩ := sigmoid_bounds hmem
  unfold sigmoidGap at hg
  rw [sub_nonneg,← log_div h₁.ne' h₂.ne',log_le_log_iff ht (div_pos h₁ h₂),
    le_div_iff₀ h₂] at hg
  linarith only [hg]

def sharpPoly (v : ℝ) := logPoly v - v^5/240 + v^7/3360
def sharpSlope (t : ℝ) := log (t-1) * sigmoidUpper (log (t-1)) / (t-1)

theorem sharp_deriv (v : ℝ) : HasDerivAt sharpPoly (v * sigmoidUpper v) v := by
  have h := hasDerivAt_id' v
  have hd := ((((h.pow 2).div_const 4).add ((h.pow 3).div_const 12)).sub
    ((h.pow 5).div_const 240)).add ((h.pow 7).div_const 3360)
  unfold sharpPoly sigmoidUpper logPoly
  convert hd using 1
  push_cast
  ring

theorem sharp_mono : MonotoneOn sharpPoly (Icc 0 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (f' := fun t => t * sigmoidUpper t)
    (fun t _ => (sharp_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => (sharp_deriv t).hasDerivWithinAt) ?_
  intro t ht
  have hm : t ∈ Icc (0:ℝ) 1 := interior_subset ht
  exact mul_nonneg hm.1 (sigmoid_bounds hm).1.le

set_option maxHeartbeats 600000 in
theorem sharp_integral {s v : ℝ} (hs : 3 ≤ s) (hlv : log (s-2) ≤ v) (hv : v ≤ 1) :
    (∫ t in (2:ℝ)..(s-1), log (t-1) / t) ≤ sharpPoly v := by
  have h : 2 ≤ s-1 := by linarith
  have hn (t : ℝ) (ht : t ∈ Icc 2 (s-1)) : t-1 ≠ 0 := by linarith [ht.1]
  have hl : ContinuousOn (fun t : ℝ => log (t-1)) (Icc 2 (s-1)) :=
    (continuousOn_id.sub continuousOn_const).log hn
  have hlog : ContinuousOn (fun t : ℝ => log (t-1)/t) (Icc 2 (s-1)) :=
    hl.div continuousOn_id (fun t ht => by change t ≠ 0; linarith [ht.1])
  have hp : ContinuousOn sharpSlope (Icc 2 (s-1)) :=
    (hl.mul ((show Continuous sigmoidUpper by unfold sigmoidUpper; fun_prop).comp_continuousOn hl)).div
      (continuousOn_id.sub continuousOn_const) hn
  have hi : IntervalIntegrable sharpSlope volume 2 (s-1) := hp.intervalIntegrable_of_Icc h
  have hb (t : ℝ) (ht : t ∈ Icc 2 (s-1)) : log (t-1) / t ≤ sharpSlope t := by
    have h₀ : 0 < t-1 := by linarith [ht.1]
    have hu := (log_le_log h₀ (show t-1 ≤ s-2 by linarith [ht.2])).trans (hlv.trans hv)
    rw [sharpSlope,div_le_div_iff₀ (by linarith : 0 < t) h₀]
    linarith only [mul_le_mul_of_nonneg_left (sharpSlope_bound ht.1 hu)
      (log_nonneg (by linarith [ht.1] : 1 ≤ t-1))]
  apply (intervalIntegral.integral_mono_on h (hlog.intervalIntegrable_of_Icc h) hi hb).trans
  have hd (t : ℝ) (ht : t ∈ uIcc 2 (s-1)) :
      HasDerivAt (fun y => sharpPoly (log (y-1))) (sharpSlope t) t := by
    rw [uIcc_of_le h] at ht
    have hh := (hasDerivAt_log (hn t ht)).comp t ((hasDerivAt_id' t).sub_const 1)
    rw [mul_one] at hh
    rw [sharpSlope,div_eq_mul_inv]
    have ht' := (sharp_deriv (log (t-1))).comp t hh
    exact ht'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,show s-1-1 = s-2 by ring,
    show sharpPoly (log (2-1)) = 0 by norm_num [sharpPoly,logPoly],sub_zero]
  have hv₀ : 0 ≤ log (s-2) := log_nonneg (by linarith)
  exact sharp_mono ⟨hv₀,hlv.trans hv⟩ ⟨hv₀.trans hlv,hv⟩ hlv

end
end ExceptionalSetResearch.RoughShift

/-! 全段共用一组奇素数，因而在段的右端留出第二个指数余量。 -/

namespace ExceptionalSetResearch.RoughShift
open Real Filter Finset Wang2 WangSieve Dyadic2k.RI
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology
noncomputable section

def broadParam : ℝ := 4119996/1000000
def broadCap : ℝ := 751415/1000000
def broadRate : ℝ := 3526666/1000000
def broadZ : ℝ := alpha - 2*slack

theorem broadZ_pos : 0 < broadZ := by norm_num [broadZ,alpha,slack]

theorem broad_density_pos : 0 < densityLimit broadZ := by
  have := broadZ_pos
  unfold densityLimit
  positivity

theorem broadLevel_lt : (alpha-slack) * broadParam < broadExponent := by
  norm_num [alpha,slack,broadParam,broadExponent]

theorem broad_cap_log : log (broadParam-2) ≤ broadCap := by
  rw [Real.log_le_iff_le_exp (by norm_num [broadParam] : 0 < broadParam-2)]
  apply le_trans _ (sum_le_exp_of_nonneg (by norm_num [broadCap]) 11)
  norm_num [sum_range_succ,broadCap,broadParam,Nat.factorial]

theorem broad_integral :
    (∫ t in (2:ℝ)..(broadParam-1), log (t-1)/t) ≤ sharpPoly broadCap :=
  sharp_integral (by norm_num [broadParam]) broad_cap_log (by norm_num [broadCap])

theorem broad_rate_lt :
    2 / (broadParam*broadZ) * (1+sharpPoly broadCap) < broadRate := by
  norm_num [sharpPoly,logPoly,broadCap,broadParam,broadZ,alpha,slack,broadRate]

theorem broad_factor :
    densityLimit broadZ * suzukiContinuousUpperFactor broadParam < 2 * broadRate := by
  have h₃ : 3 ≤ broadParam := by norm_num [broadParam]
  have h₅ : broadParam ≤ 5 := by norm_num [broadParam]
  rw [suzukiContinuousUpperFactor_eq_second_source_formula jr1965Section13HatSourceContract h₃ h₅,
    rosserSieveAmplitude_eq]
  have hx : 0 ≤ 2 * exp eulerMascheroniConstant / broadParam :=
    div_nonneg (by positivity) (by linarith)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add_right broad_integral 1) hx)
    broad_density_pos.le)
  apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left broad_rate_lt (show (0:ℝ)<2 by norm_num))
  rw [densityLimit,Real.exp_neg]
  change 2 * (exp eulerMascheroniConstant)⁻¹ / broadZ * _ = _
  have hp : 0 < broadZ := broadZ_pos
  have hd : 0 < broadParam := by linarith
  field_simp

def broadEnvelope (e : ℝ) := (suzukiContinuousUpperFactor broadParam + e)

theorem broad_factor_pos : 0 < suzukiContinuousUpperFactor broadParam := by
  have h₃ : 3 ≤ broadParam := by norm_num [broadParam]
  have h₅ : broadParam ≤ 5 := by norm_num [broadParam]
  rw [suzukiContinuousUpperFactor_eq_second_source_formula jr1965Section13HatSourceContract h₃ h₅,
    rosserSieveAmplitude_eq]
  have h₀ : 0 ≤ (∫ t in (2:ℝ)..(broadParam-1), log (t-1) / t) := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro x hx
    exact div_nonneg (log_nonneg (by linarith [hx.1])) (by linarith [hx.1])
  have hp : 0 < broadParam := by linarith
  positivity

theorem broad_margin :
    ∃ e : ℝ, 0 < e ∧ (densityLimit broadZ+e)*broadEnvelope e ≤ 2*broadRate := by
  have hc : Continuous (fun e : ℝ => (densityLimit broadZ+e)*broadEnvelope e) := by
    unfold broadEnvelope
    fun_prop
  have h₀ : (densityLimit broadZ+0)*broadEnvelope 0 < 2*broadRate := by
    simpa [broadEnvelope] using broad_factor
  have h : ∀ᶠ e : ℝ in 𝓝[>] 0, (densityLimit broadZ+e)*broadEnvelope e < 2*broadRate :=
    (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually (gt_mem_nhds h₀)
  have hp : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he,hb⟩ := (hp.and h).exists
  exact ⟨e,he,hb.le⟩


end
end ExceptionalSetResearch.RoughShift
