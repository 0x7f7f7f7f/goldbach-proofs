import Conjectures.Goldbach.RoughShiftUniformCost.Part010
import Conjectures.Goldbach.RoughShiftUniformCost.Part011
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveLayers
import Conjectures.Goldbach.RoughShiftUniformCost.Part009
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.LayerMass
import Conjectures.Goldbach.RoughShiftUniformCost.Part004
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutReady

/-! 相消欧拉常数并把筛质量上界写成题面采用的归一化。 -/

namespace UniformCostResearch.RoughShift
open Filter Real
open scoped Topology
noncomputable section

def ProductInput (A : ℝ) : Prop :=
  Tendsto (fun z : ℕ => log z * euler (oddPrefix z)) atTop (𝓝 (2 * A⁻¹ * twins))

def DensityInput (A : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ w : ℕ → ℝ,
    Majorant N (level N) w ∧
    density (level N) w ≤ euler (sieving N) * ((upperCoeff+slack) * A)

theorem density_main {A : ℝ} {N : ℕ} (ha : 0 < A) (ht : 0 < twins) (hn : 2 ≤ N)
    (hl : (alpha-2*slack) * log N ≤ log (cutoff N))
    (hp : log (cutoff N) * euler (oddPrefix (cutoff N)) ≤ (1+slack) * (2 * A⁻¹ * twins)) :
    euler (sieving N) * ((upperCoeff+slack) * A) ≤ mainTerm N := by
  have hα : 0 < alpha-2*slack := by norm_num [alpha,slack]
  have hlog : 0 < log N := log_pos (by exact_mod_cast hn)
  have hprod := euler_nonneg (P := oddPrefix (cutoff N)) (fun _ h => (prefix_mem h).2.1)
  have hcor : 0 ≤ correction N := zero_le_one.trans (correction_ge N)
  have hf := mul_pos (add_pos coeff_pos slack_pos) ha
  have hv : (alpha-2*slack) * log N * euler (sieving N) ≤
      (1+slack) * (2 * A⁻¹ * twins) * correction N := by
    refine (mul_le_mul_of_nonneg_left (euler_correction (by omega : 0 < N))
      (mul_pos hα hlog).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hl hprod).trans hp) hcor
  have he : (1+slack) * (2 * A⁻¹ * twins) * correction N * ((upperCoeff+slack) * A) =
      (1+slack) * (upperCoeff+slack) * singular N := by
    unfold singular
    field_simp
  have hm := (mul_le_mul_of_nonneg_right hv hf.le).trans_eq he
  have hc := hm.trans (mul_le_mul_of_nonneg_right coeff_check (singular_pos ht N).le)
  rw [mainTerm,le_div_iff₀ hlog]
  apply le_of_mul_le_mul_left _ hα
  linarith only [hc]

theorem weights_eventually {A : ℝ} (ha : 0 < A) (ht : 0 < twins)
    (hp : ProductInput A) (hd : DensityInput A) :
    ∀ᶠ N : ℕ in atTop, HasWeights N := by
  have hi : 2 * A⁻¹ * twins < (1 + slack) * (2 * A⁻¹ * twins) :=
    lt_mul_of_one_lt_left (by positivity) (by linarith only [slack_pos])
  have hu := (Tendsto.comp hp cutoff_tendsto).eventually (gt_mem_nhds hi)
  filter_upwards [hu,hd,log_cutoff_lower,eventually_ge_atTop 2] with N h hd' hl hn
  obtain ⟨w,hw,hb⟩ := hd'
  exact ⟨w,hw,hb.trans (density_main ha ht hn hl h.le)⟩

end
end UniformCostResearch.RoughShift

/-! 用研究台已经核验的 Rosser 上权和第二段线性筛公式构造实际筛权。 -/

namespace UniformCostResearch.RoughShift
open Filter Real Dyadic2k.RI
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
noncomputable section

theorem rosser_factor :
    suzukiContinuousUpperFactor param ≤ upperCoeff * exp eulerMascheroniConstant := by
  have h₃ : 3 ≤ param := by norm_num [param]
  have h₅ : param ≤ 5 := by norm_num [param]
  rw [suzukiContinuousUpperFactor_eq_second_source_formula jr1965Section13HatSourceContract h₃ h₅,
    rosserSieveAmplitude_eq]
  have h := add_le_add_right (integral_upper h₃) (1:ℝ)
  have hx : 0 ≤ 2 * exp eulerMascheroniConstant / param :=
    div_nonneg (by positivity) (by linarith)
  refine (mul_le_mul_of_nonneg_left h hx).trans_eq ?_
  unfold upperCoeff
  ring

theorem rosser_majorant {N : ℕ} (hn : 2 ≤ N) (hD : 1 < level N) :
    Majorant N (level N) (rosserArithmeticWeight (sieving N) (level N) true) := by
  have hpr : ∀ p ∈ sieving N, Nat.Prime p ∧ Odd p :=
    fun _ hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  apply majorant_of_sandwich hn (rosserArithmeticWeight_abs_le_one _ _ _)
  · intro d hd
    have h := rosserArithmeticWeight_support _ _ _ hpr hd
    have hodd := Nat.odd_iff.mp h.2.1
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,h.2.2.1.le⟩,h.2.1⟩,h.2.2.2⟩
  · intro m hm
    exact (rosser_divisor_sum_sandwich _ _ hm (fun p hp => (hpr p hp).1)
      (fun _ hp => (sieve_mem hp).2.2.trans_lt (cutoff_level hn).1) hD).2

theorem rosser_density : DensityInput (exp eulerMascheroniConstant) := by
  have hε := mul_pos slack_pos (exp_pos eulerMascheroniConstant)
  have hup := rosser_upper_density (s := param) (by norm_num [param])
    (by norm_num [param]) hε
  filter_upwards [level_tendsto.eventually hup,level_tendsto.eventually (eventually_gt_atTop 1),
    eventually_ge_atTop 2] with N h hd hn
  have hp : ∀ p ∈ sieving N, Nat.Prime p ∧ 2 < p := fun _ h' =>
    ⟨(sieve_mem h').1,(sieve_mem h').2.1⟩
  have hlow : ∀ p ∈ sieving N, p < ⌈(level N:ℝ)^(1/param)⌉₊ := fun _ h' =>
    (sieve_mem h').2.2.trans_lt (cutoff_level hn).2
  refine ⟨_,rosser_majorant hn hd,?_⟩
  have hden := h (sieving N) hp hlow
  apply le_trans hden
  change euler (sieving N) * _ ≤ _
  apply mul_le_mul_of_nonneg_left _ (euler_nonneg (fun _ h' => (hp _ h').2))
  rw [add_mul]
  exact add_le_add_left rosser_factor _

end
end UniformCostResearch.RoughShift

/-! 在指数 0.5676 上使用未剪枝的上筛权，按题面的 2 倍奇异级数归一化。 -/

namespace UniformCostResearch.RoughShift
open Real Filter Finset Wang2 WangSieve Dyadic2k.RI
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology
noncomputable section

/-- 下层参数只用于满足分层定义。上筛的实际指数由 Layer.level true 确定。 -/
def stage : Wang2.Layer where
  Θ := 58/100
  z := alpha-slack
  δ := 0
  l := 3
  rate := 1
  zlo := by norm_num [alpha,slack]
  zhi := by norm_num [alpha,slack]
  θlo := by norm_num
  θhi := by norm_num
  δnn := le_rfl
  llo := by norm_num
  lhi := by norm_num
  cut := by norm_num [alpha,slack]
  pos := zero_lt_one
  room := by
    norm_num [alpha,slack]
    linarith only [Real.log_two_gt_d9]

theorem stage_sing (N : ℕ) : singular N = 2 * WangSieve.sing N := by
  rw [singular,twins_nat,mul_assoc]
  rfl

theorem high_factor :
    densityLimit stage.z * suzukiContinuousUpperFactor deepParam < 2 * deepRate := by
  have h₃ : 3 ≤ deepParam := by norm_num [deepParam]
  have h₅ : deepParam ≤ 5 := by norm_num [deepParam]
  rw [suzukiContinuousUpperFactor_eq_second_source_formula jr1965Section13HatSourceContract h₃ h₅,
    rosserSieveAmplitude_eq]
  have hx : 0 ≤ 2 * exp eulerMascheroniConstant / deepParam :=
    div_nonneg (by positivity) (by linarith)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add_right deep_integral 1) hx)
    stage.density_pos.le)
  apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left deep_rate_lt (show (0:ℝ)<2 by norm_num))
  rw [densityLimit,Real.exp_neg]
  change 2 * (exp eulerMascheroniConstant)⁻¹ / (alpha-slack) * _ = _
  have hp : 0 < alpha-slack := by norm_num [alpha,slack]
  have hd : 0 < deepParam := by linarith
  field_simp

def highEnvelope (e : ℝ) := exp e * (suzukiContinuousUpperFactor deepParam + e)

theorem high_factor_pos : 0 < suzukiContinuousUpperFactor deepParam := by
  have h₃ : 3 ≤ deepParam := by norm_num [deepParam]
  have h₅ : deepParam ≤ 5 := by norm_num [deepParam]
  rw [suzukiContinuousUpperFactor_eq_second_source_formula jr1965Section13HatSourceContract h₃ h₅,
    rosserSieveAmplitude_eq]
  have h₀ : 0 ≤ (∫ t in (2:ℝ)..(deepParam-1), log (t-1) / t) := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro x hx
    exact div_nonneg (log_nonneg (by linarith [hx.1])) (by linarith [hx.1])
  have hp : 0 < deepParam := by linarith
  positivity

theorem high_margin :
    ∃ e : ℝ, 0 < e ∧ (densityLimit stage.z+e)*highEnvelope e ≤ 2*deepRate := by
  have hc : Continuous (fun e : ℝ => (densityLimit stage.z+e)*highEnvelope e) := by
    unfold highEnvelope
    fun_prop
  have h₀ : (densityLimit stage.z+0)*highEnvelope 0 < 2*deepRate := by
    simpa [highEnvelope] using high_factor
  have h : ∀ᶠ e : ℝ in 𝓝[>] 0, (densityLimit stage.z+e)*highEnvelope e < 2*deepRate :=
    (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually (gt_mem_nhds h₀)
  have hp : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he,hb⟩ := (hp.and h).exists
  exact ⟨e,he,hb.le⟩

theorem high_band {e : ℝ} (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, ∀ η : ℝ,
      oddTotientMass (stage.D true N) (stage.large true η N) ≤
        rosserDensityProduct (stage.primes η N) * (suzukiContinuousUpperFactor deepParam + e) := by
  have h₁ := rosser_upper_density (s := deepParam) (by norm_num [deepParam])
    (by norm_num [deepParam]) he
  have h₂ := band_cut stage.zpos.le (by norm_num [deepParam] : 0 < deepParam)
    (show stage.z * deepParam < stage.level true from deepLevel_lt)
  filter_upwards [(floor_power_tendsto (stage.range_level true).1).eventually h₁,h₂]
    with N hm hc
  intro η
  exact hm _ (fun _ hp => band_gt hp) (hc η)

end
end UniformCostResearch.RoughShift

/-!
将剪枝后的上筛权接入分层分布估计，沿用原有小素数筛。
由 Goldbach-Proofs 贡献者的 WeakChenLi2026S2SieveLower.CutReady 改写。
来源为研究台 f2c997a6 版本，原始筛层来自 logtrusoul 等贡献者。
按 Apache License 2.0 授权，见 tools/rough_shift/LICENSE-GOLDBACH.txt。
-/

namespace UniformCostResearch.RoughShift
open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open Wang2 Wang2.Sort
open scoped Classical
noncomputable section

open Filter
open Wang2.Pack (Weight Ready)
open WangS1.Split (block_half rough_cut block_cost liftSeed)
variable {k L : ℕ} {s : Weight} {η : ℝ}

def prunedD (L : ℕ) := ⌊(L:ℝ)^prunedLevel⌋₊

theorem prunedD_le {L : ℕ} (hL : 1 ≤ L) : prunedD L ≤ stage.D false L :=
  Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hL : (1:ℝ) ≤ L) (by norm_num [stage, Layer.level, prunedLevel]))

def prunedTested (z : ℝ) (k : ℕ) (η : ℝ) (L : ℕ) : Weight :=
  prunedWeight k (prunedD L) (band η z L)

variable {z : ℝ}

theorem pruned_prime : HasPrimeSupport (band η z L) (prunedTested z k η L) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (fun _ hp => band_info hp) (pruned_ne hn)).2.2.2

theorem pruned_support :
    Supported (prunedD L) (prunedTested z k η L) := by
  intro d hd
  by_contra hn
  exact pruned_ne hn (rosser_support (fun _ hp => band_info hp) le_rfl d hd)

theorem pruned_unit (hs : Seed η L s) : Pack.Unit L (s * prunedTested z k η L) := by
  have hP : HasPrimeSupport (band η z L) (prunedTested z k η L) := pruned_prime
  exact Pack.Unit.times (fun _ hd => prime_support_coprime
    (fun _ hp => (primeSet_mem.mp hp).2.2.1) hs.prime hd)
    (fun _ hd => prime_support_coprime (fun _ hp => (band_mem.mp hp).2.2.1) hP hd)

theorem pruned_small (hs : Seed η L s) : Pack.Small 1 (s * prunedTested z k η L) :=
  convolution_abs_le_divisors_pow (J:=0) (K:=0)
    (fun n => by simpa only [pow_zero] using hs.bounded n)
    (fun n => by rw [pow_zero]; exact pruned_le _ _ _ _)

theorem pruned_supported (hL : 1 ≤ L) (hu : L ≤ 2^k) (hs : Seed η L s) :
    Supported (total k) (s * prunedTested z k η L) := by
  intro d hd
  by_contra hn
  obtain ⟨x,y,rfl,hx,hy⟩ := Pack.mul_item (f:=s) (g:=prunedTested z k η L) hn
  have hl := not_not.mp (mt (hs.support x) hx)
  have hr := not_not.mp (mt (pruned_support (k := k) (z := z) (η := η) (L := L) y) hy)
  exact hd ⟨hl.1.mul hr.1,(Nat.mul_le_mul hl.2 hr.2).trans ((Nat.mul_le_mul_left _ (prunedD_le hL)).trans (stage.total_budget false hu))⟩

theorem pruned_capped (hL : 1 ≤ L) (hu : L ≤ 2^k) (hs : Seed η L s) :
    Pack.Capped (2^k) (58205/100000) (s * prunedTested z k η L) := by
  intro n hn
  have hh := not_not.mp (mt (pruned_supported hL hu hs n) hn)
  exact ⟨by positivity,(Nat.cast_le.mpr hh.2).trans (Nat.floor_le (by positivity))⟩

theorem pruned_frame (hz : 0 < z) (hcap : z ≤ 201/1000) (η : ℝ) (hu : L ≤ 2^k) (hd : 2 ≤ prunedD L) :
    RoomFrame prunedCeiling k (prunedD L) (band η z L) := by
  have h1 := dyadic_one k
  have hm : (L:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hu
  have ht : (1:ℝ) ≤ (2:ℝ)^k := by simpa using h1
  have hl : 0 < prunedLevel := by norm_num [prunedLevel]
  have hD : (prunedD L:ℝ) ≤ (2^k:ℝ)^prunedLevel :=
    (Nat.floor_le (by positivity : 0 ≤ (L:ℝ)^prunedLevel)).trans
      (Real.rpow_le_rpow (by positivity) hm hl.le)
  have hs {a : ℝ} (ha : a ≤ 1) : (2^k:ℝ)^a ≤ ((2^k : ℕ) : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le ht ha).trans_eq (by simp)
  have hp (p : ℕ) (h : p ∈ band η z L) : (p:ℝ) ≤ (2^k:ℝ)^z :=
    (band_mem.mp h).2.2.2.2.trans (Real.rpow_le_rpow (by positivity) hm hz.le)
  exact ⟨hd,hD.trans (Real.rpow_le_rpow_of_exponent_le ht (by norm_num [prunedCeiling,prunedLevel])),
    Nat.cast_le.mp (hD.trans (hs (by norm_num [prunedLevel]))),
    fun _ h => (band_info h).1,fun p h =>
      (hp p h).trans (Real.rpow_le_rpow_of_exponent_le ht hcap),
    fun p h => Nat.cast_le.mp ((hp p h).trans (hs (by linarith [hcap])))⟩

theorem pruned_ready (hz : 0 < z) (hcap : z ≤ 201/1000) (hη : 0 < η) :
    ∃ J, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop,
      ∀ L : ℕ, 2 ≤ L → 2^k ≤ 2*L → L ≤ 2^k →
      ∀ (s : Weight), Seed η L s → Ready k L J (s * prunedTested z k η L) := by
  let R := ⌈1/(η/2)⌉₊
  obtain ⟨J,hJ,hcost⟩ := block_cost R
  refine ⟨J,by omega,?_⟩
  have hd : ∀ᶠ L : ℕ in atTop, 2 ≤ prunedD L :=
    (floor_power_tendsto (show 0 < prunedLevel by norm_num [prunedLevel])).eventually_ge_atTop 2
  have hη' := half_pos hη
  filter_upwards [hcost,rough_cut hη', eventually_ge_atTop ((R+2)*100000),
    eventually_on_block hd] with k hc hr hk hd' L h2 hl hu s hs
  have hp (p : ℕ) (hm : p ∈ band η z L) : ((2^k:ℕ) : ℝ)^(η/2) < p :=
    (block_half h2 hl hη.le).trans_lt (band_mem.mp hm).2.2.2.1
  refine ⟨pruned_unit hs,pruned_small hs,pruned_capped (by omega) hu hs,?_⟩
  refine pruned_raw (pruned_frame hz hcap η hu (hd' L hl)) hk hη' (le_refl R)
    (fun p hm => (hp p hm).le) ?_ (by omega) hc s ?_ ?_
  · intro p hm he
    exact (hr.trans_lt (hp p hm)).not_ge (Nat.cast_le.mpr (Nat.mem_primesLE.mp he).1)
  · intro n
    change ‖(s n:ℂ)‖ ≤ _
    simpa using hs.bounded n
  intro n hn
  have he : n ≤ smallLevel L := le_of_not_gt (fun h => hn
    (by simp [liftSeed,hs.support n (by omega)]))
  exact (Nat.cast_le.mpr he).trans
    ((Nat.floor_le (by positivity : 0 ≤ (L:ℝ)^(1/100000:ℝ))).trans
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)))
end
end UniformCostResearch.RoughShift
