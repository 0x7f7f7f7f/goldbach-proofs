import Conjectures.Goldbach.RoughShiftUniformCost.Part007
import Conjectures.Goldbach.RoughShiftUniformCost.Part013

/-! 直接比较逻辑函数与五次多项式，再积分得到第二段筛函数的七次上界。 -/

namespace UniformCostResearch.RoughShift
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
end UniformCostResearch.RoughShift

/-! 一个截止指数用于原题，另一个用于控制同一窗口内的真素数对。 -/

namespace UniformCostResearch.RoughShift
open Real Finset
noncomputable section

structure SiftPlan where
  z : ℝ
  s : ℝ
  v : ℝ
  rate : ℝ
  zlo : 1/10 ≤ z
  zhi : z ≤ 201/1000
  slo : 3 ≤ s
  shi : s ≤ 4
  cut : z*s < prunedLevel
  log_cap : log (s-2) ≤ v
  cap : v ≤ 1
  bound : 2/(s*z)*(1+sharpPoly v) + cutCharge/2 < rate
  pos : 0 < rate
  top : rate ≤ 4

theorem SiftPlan.zpos (p : SiftPlan) : 0 < p.z := by linarith only [p.zlo]

theorem SiftPlan.integral (p : SiftPlan) :
    (∫ t in (2:ℝ)..(p.s-1), log (t-1)/t) ≤ sharpPoly p.v :=
  sharp_integral p.slo p.log_cap p.cap

def raisedParam : ℝ := 3529089/1000000
def raisedCap : ℝ := 424673/1000000
def raisedRate : ℝ := 3682998/1000000

theorem raisedLevel_lt : (alpha-slack) * raisedParam < prunedLevel := by
  norm_num [alpha,slack,raisedParam,prunedLevel]

theorem raised_cap_log : log (raisedParam-2) ≤ raisedCap := by
  rw [Real.log_le_iff_le_exp (by norm_num [raisedParam] : 0 < raisedParam-2)]
  apply le_trans _ (sum_le_exp_of_nonneg (by norm_num [raisedCap]) 9)
  norm_num [sum_range_succ,raisedCap,raisedParam,Nat.factorial]

def roughPlan : SiftPlan where
  z := alpha-slack
  s := raisedParam
  v := raisedCap
  rate := raisedRate
  zlo := by norm_num [alpha,slack]
  zhi := by norm_num [alpha,slack]
  slo := by norm_num [raisedParam]
  shi := by norm_num [raisedParam]
  cut := raisedLevel_lt
  log_cap := raised_cap_log
  cap := by norm_num [raisedCap]
  bound := by norm_num [sharpPoly,logPoly,raisedCap,raisedParam,alpha,slack,raisedRate,cutCharge]
  pos := by norm_num [raisedRate]
  top := by norm_num [raisedRate]

def pairPlan : SiftPlan where
  z := 19034999/100000000
  s := 3
  v := 0
  rate := 3502935/1000000
  zlo := by norm_num
  zhi := by norm_num
  slo := le_rfl
  shi := by norm_num
  cut := by norm_num [prunedLevel]
  log_cap := by norm_num
  cap := zero_le_one
  bound := by norm_num [sharpPoly,logPoly,cutCharge]
  pos := by norm_num
  top := by norm_num

end
end UniformCostResearch.RoughShift

/-! 合并主项与剪枝费用，留有正的吸收误差空间。 -/

namespace UniformCostResearch.RoughShift
open Real Filter Finset Wang2 WangSieve Dyadic2k.RI
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology
noncomputable section

namespace SiftPlan
variable (p : SiftPlan)

theorem density_pos : 0 < densityLimit p.z := by
  have := p.zpos
  unfold densityLimit
  positivity

def raisedUpper := suzukiContinuousUpperFactor p.s + cutCharge/densityLimit p.z

theorem raised_factor :
    densityLimit p.z * p.raisedUpper < 2 * p.rate := by
  rw [raisedUpper,mul_add,mul_div_cancel₀ _ p.density_pos.ne']
  have h₃ := p.slo
  have h₅ : p.s ≤ 5 := by linarith only [p.shi]
  rw [suzukiContinuousUpperFactor_eq_second_source_formula jr1965Section13HatSourceContract h₃ h₅,
    rosserSieveAmplitude_eq]
  have hx : 0 ≤ 2 * exp eulerMascheroniConstant / p.s :=
    div_nonneg (by positivity) (by linarith)
  apply lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add_right p.integral 1) hx)
    p.density_pos.le) cutCharge)
  apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left p.bound (show (0:ℝ)<2 by norm_num))
  rw [densityLimit,Real.exp_neg]
  change 2 * (exp eulerMascheroniConstant)⁻¹ / p.z * _ + cutCharge = _
  have hp := p.zpos
  have hd : 0 < p.s := by linarith
  field_simp

def raisedEnvelope (e : ℝ) := exp e * (p.raisedUpper + e)

theorem raised_factor_pos : 0 < p.raisedUpper := by
  apply add_pos_of_pos_of_nonneg _ (div_nonneg (by norm_num [cutCharge]) p.density_pos.le)
  have h₃ := p.slo
  have h₅ : p.s ≤ 5 := by linarith only [p.shi]
  rw [suzukiContinuousUpperFactor_eq_second_source_formula jr1965Section13HatSourceContract h₃ h₅,
    rosserSieveAmplitude_eq]
  have h₀ : 0 ≤ (∫ t in (2:ℝ)..(p.s-1), log (t-1) / t) := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro x hx
    exact div_nonneg (log_nonneg (by linarith [hx.1])) (by linarith [hx.1])
  have hp : 0 < p.s := by linarith
  positivity

theorem raised_margin :
    ∃ e : ℝ, 0 < e ∧ (densityLimit p.z+e)*p.raisedEnvelope e ≤ 2*p.rate := by
  have hc : Continuous (fun e : ℝ => (densityLimit p.z+e)*p.raisedEnvelope e) := by
    unfold raisedEnvelope
    fun_prop
  have h₀ : (densityLimit p.z+0)*p.raisedEnvelope 0 < 2*p.rate := by
    simpa [raisedEnvelope] using p.raised_factor
  have h : ∀ᶠ e : ℝ in 𝓝[>] 0, (densityLimit p.z+e)*p.raisedEnvelope e < 2*p.rate :=
    (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually (gt_mem_nhds h₀)
  have hp : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he,hb⟩ := (hp.and h).exists
  exact ⟨e,he,hb.le⟩

theorem raised_full {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ,
      oddTotientMass (prunedD N) (rosserArithmeticWeight (band η p.z N) (prunedD N) true) ≤
        rosserDensityProduct (band η p.z N) * (suzukiContinuousUpperFactor p.s + e) := by
  have h₁ := rosser_upper_density (s := p.s) (by linarith only [p.slo]) p.shi he
  have h₂ := band_cut p.zpos.le (by linarith only [p.slo] : 0 < p.s)
    p.cut
  filter_upwards [(floor_power_tendsto
    (show 0 < prunedLevel by norm_num [prunedLevel])).eventually h₁,h₂]
    with N hm hc
  intro η
  exact hm _ (fun _ hp => band_gt hp) (hc η)

theorem raised_band {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ {k : ℕ} {η : ℝ}, N ≤ 2^k → 100000 ≤ k → η ≤ 1/10^10 →
      oddTotientMass (prunedD N) (prunedTested p.z k η N) ≤
        rosserDensityProduct (band η p.z N) * (p.raisedUpper + e) := by
  filter_upwards [p.raised_full he,pruned_charge p.z (by linarith only [p.zhi])] with N hf hc k η hu hk hη
  have h := hc hu hk hη
  rw [prunedTested, pruned_mass_eq k (band η p.z N) (prunedD N) (fun _ hp => band_info hp)]
  dsimp only at h
  have hb := (le_div_iff₀ p.density_pos).mpr h
  refine (add_le_add (hf η) hb).trans_eq ?_
  unfold raisedUpper
  ring

end SiftPlan
end
end UniformCostResearch.RoughShift
