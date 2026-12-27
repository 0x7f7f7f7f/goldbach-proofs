import Conjectures.Goldbach.RoughShiftExceptionalSet.Part004
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part009
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveLayers
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part008
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.LayerMass

/-! 相消欧拉常数并把筛质量上界写成题面采用的归一化。 -/

namespace ExceptionalSetResearch.RoughShift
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
end ExceptionalSetResearch.RoughShift

/-! 用研究台已经核验的 Rosser 上权和第二段线性筛公式构造实际筛权。 -/

namespace ExceptionalSetResearch.RoughShift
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
end ExceptionalSetResearch.RoughShift

/-! 在指数 0.5676 上使用未剪枝的上筛权，按题面的 2 倍奇异级数归一化。 -/

namespace ExceptionalSetResearch.RoughShift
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
end ExceptionalSetResearch.RoughShift

/-!
将上筛密度估计用于超过四的固定参数。直接用全深度估计，
误差项用固定参数下的极限，所以有限层估计不需要参数上限。
由 Goldbach-Proofs 的 Cuts.Taske724d7d203de1af512de02c5 内 A2Sieve 及
PortWangSieveS1BaseCountLowerPremise.SieveLayers 改写，来源为 f2c997a6。
后者来自 logtrusoul 等贡献者，Apache License 2.0 见 tools/rough_shift/LICENSE-GOLDBACH.txt。
-/

namespace ExceptionalSetResearch.RoughShift
open Filter Finset Dyadic2k.RI
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open Taske724d7d203de1af512de02c5_chen_A2_upper_aux.A2Sieve
noncomputable section

theorem fixed_upper_density
    (H : Section13HatLayers) (hH : Section13HatSourceContract H)
    (S : BoundingSieve)
    {C K d Δ : ℝ} (hall : ∀ N : ℕ, 1 ≤ N →
      Lemma144MovingDomainNatCeilAt S H C K d Δ N 2)
    (D : ℕ) (s : ℝ)
    (hD : 2 ≤ D) (hslo : 3 / 2 ≤ s)
    (hsSigma : s ≤ sourceSigma (D : ℝ) d)
    (hz2 : 2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hcut : ∀ p ∈ S.prodPrimes.primeFactors,
      p < ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
        (suzukiContinuousUpperFactor s +
          C * Real.exp (Real.sqrt K) *
            errorEnvelope H
              (2 * S.prodPrimes.primeFactors.card + 1)
              (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let m : ℕ := S.prodPrimes.primeFactors.card
  let N : ℕ := 2 * m + 1
  have hNodd : Odd N := by dsimp [N]; exact ⟨m, by omega⟩
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hsdom : s ∈ KappaOneModel.parityDomain 2 N := by
    simp [KappaOneModel.parityDomain, Nat.odd_iff.mp hNodd]
    linarith
  have hSuzuki := hall N hN1 D (by omega) hD s hsdom hsSigma hz2
  have hfinite := finiteSourceLayer_odd_le_suzukiContinuousUpperFactor_sub_one
    H hH m (by linarith : 1 < s)
  have hVeq : suzukiVProduct S (z : ℝ) =
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S := by
    unfold suzukiVProduct
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
    congr 1
    ext p
    simp only [Finset.mem_filter]
    constructor
    · exact fun hp => hp.1
    · intro hp
      exact ⟨hp, by simpa [z] using hcut p hp⟩
  have hzD : z ≤ D := by
    apply Nat.ceil_le.mpr
    have hbase : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
    have hexp : 1 / s ≤ (1 : ℝ) := by
      rw [div_le_one (by linarith : 0 < s)]
      linarith
    simpa [z] using Real.rpow_le_rpow_of_exponent_le hbase hexp
  have hlevel : ∀ p ∈ S.prodPrimes.primeFactors, p < D := by
    intro p hp
    exact lt_of_lt_of_le (hcut p hp) hzD
  have hexact := upperRosserSuzukiExactBridge S D z (by omega) hlevel
    (by simpa [z] using hcut)
  dsimp only [N, m, z] at hSuzuki hexact ⊢
  rw [hVeq] at hSuzuki
  have hprod : 0 ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S := by
    rw [← hVeq]
    exact (suzukiVProduct_pos S (z : ℝ)).le
  calc
    S.mainSum (LinearSieve.upperRosserWeight S.prodPrimes D) ≤
        AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S +
          suzukiActualT S
            (2 * S.prodPrimes.primeFactors.card + 1) D z := by
              simpa [z] using hexact
    _ ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S +
        AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
          (finiteSourceLayer 1 2
              (2 * S.prodPrimes.primeFactors.card + 1) s +
            C * Real.exp (Real.sqrt K) *
              errorEnvelope H
                (2 * S.prodPrimes.primeFactors.card + 1)
                (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
          gcongr
    _ ≤ AnalyticNumberTheory.Sieve.sieveProductPrimeFactors S *
        (suzukiContinuousUpperFactor s +
          C * Real.exp (Real.sqrt K) *
            errorEnvelope H
              (2 * S.prodPrimes.primeFactors.card + 1)
              (D : ℝ) d s * (Real.log (D : ℝ)) ^ (-Δ)) := by
          have hf := hfinite
          dsimp [m] at hf
          nlinarith

theorem broad_upper_density {s ε : ℝ} (hs : 3 / 2 ≤ s) (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ 2 < p) → (∀ p ∈ P, p < ⌈(D : ℝ) ^ (1 / s)⌉₊) →
      oddTotientMass D (rosserArithmeticWeight P D true) ≤
        rosserDensityProduct P * (suzukiContinuousUpperFactor s + ε) := by
  classical
  obtain ⟨K, hK, hlocal⟩ := rosser_band_local
  have hsrc : SuzukiClaim145SourceParameters (16 : ℝ) (1 / 2 : ℝ) (7 : ℝ) := by constructor <;> norm_num
  obtain ⟨C₁, _, h₁⟩ := exists_lemma14_4_movingRange_rounded_allDepth_uniform_in_S_of_source
    jr1965Section13HatLayers jr1965Section13HatSourceContract hsrc
  obtain ⟨_, _, A, _, _, hA, hup⟩ := h₁ C₁ le_rfl
  obtain ⟨Dσ, _, hσ⟩ := exists_sourceSigma_fixed_lower_threshold (16 : ℝ) s (by norm_num)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hUB := ht.eventually (eventually_all_depth_suzuki_error_half
    jr1965Section13HatLayers (K := K) (s := s) jr1965Section13HatSourceContract.toSection13HatContract
    (show 0 ≤ A by linarith) (by linarith) ε hε)
  filter_upwards [hUB, ht.eventually_ge_atTop Dσ, eventually_ge_atTop (2 : ℕ)] with D hUB hD hD₂
  intro P hp hcut
  let S := rosserBand P hp
  let V := rosserDensityProduct P
  let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
  have hf : S.prodPrimes.primeFactors = P := Nat.primeFactors_prod fun p hp' => (hp p hp').1
  have hz : 2 ≤ z := Nat.lt_ceil.mpr (by
    change (1 : ℝ) < (D : ℝ) ^ (1 / s)
    exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < D)) (by positivity : 0 < 1 / s))
  have hc (p : ℕ) (h : p ∈ S.prodPrimes.primeFactors) : p < z := hcut p (hf ▸ h)
  have he : suzukiVProduct S (z : ℝ) = V := by
    unfold suzukiVProduct
    rw [filter_eq_self.mpr (fun p h => by exact_mod_cast hc p h), hf]
    apply prod_congr rfl
    intro p h
    change 1 - GoldbachRoughFifth.progressionDensity p = _
    rw [GoldbachRoughFifth.progressionDensity_prime (hp p h).1]
  have hV : 0 ≤ V := he ▸ (suzukiVProduct_pos S (z : ℝ)).le
  have h := fixed_upper_density jr1965Section13HatLayers jr1965Section13HatSourceContract
    S (hup S K hK (hlocal P hp)) D s hD₂ hs (hσ _ hD) hz hc
  have hp' := suzukiVProduct_eq_sieveProductPrimeFactors_of_all_lt S (z := (z : ℝ))
    (fun p h => by exact_mod_cast hc p h)
  rw [← hp', he] at h
  have hmass := rosserBand_mainSum_eq_oddTotientMass P D true hp
  change S.mainSum (MathlibNt.SieveTheory.LinearSieve.upperRosserWeight S.prodPrimes D) = _ at hmass
  rw [hmass] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hUB _).2.le) hV)

end
end ExceptionalSetResearch.RoughShift
