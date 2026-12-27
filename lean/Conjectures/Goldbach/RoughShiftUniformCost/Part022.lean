import Conjectures.Goldbach.RoughShiftUniformCost.Part020
import Conjectures.Goldbach.RoughShiftPricedSidon
import Conjectures.Goldbach.RoughShiftUniformCost.Part012
import Conjectures.Goldbach.RoughShiftUniformCost.Part021
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveBlocks
import Conjectures.Goldbach.RoughShiftUniformCost.Part017
import Conjectures.Goldbach.RoughShiftUniformCost.Part018
import Conjectures.Goldbach.RoughShiftUniformCost.Part015

/-! 从受信的加权 Sidon 选择中取 L=k+1，额外的有限抽样系数完全被非对角因子抵消。 -/

namespace UniformCostResearch.RoughShift
open Finset
noncomputable section

theorem priced_sparse : SparseSelection := by
  intro P B k hk hP
  have hp : 0 < P.card := lt_of_lt_of_le (by positivity) hP
  by_cases hk' : 2 ≤ k
  · have h₁ : (2*(k+1)+2)*k^3 ≤ P.card := by
      apply le_trans _ hP
      rw [show 4*k^4 = (4*k)*k^3 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    have hn : min ((2*(k+1)+2)*k^3) (400*(k+1)*(max k (2*(k+1)))^2) ≤ P.card :=
      (min_le_left _ _).trans h₁
    obtain ⟨A,ha,he,hs,hc⟩ :=
      Conjectures.Goldbach.RoughShiftPricedSidon P k (k+1) hk' (by omega) hn (overlap B)
        (fun _ _ _ _ => Nat.cast_nonneg _)
    refine ⟨A,ha,he,hs,?_⟩
    change ((k+1:ℕ):ℝ) * (P.card:ℝ)^2 * cost B A ≤
      (((k+1:ℕ):ℝ)+1) * (k:ℝ) * ((k:ℝ)-1) * cost B P at hc
    push_cast at hc
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+1 by positivity)
    linarith only [hc,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (cost_nonneg B P)]
  · have hk₁ : k = 1 := by omega
    obtain ⟨a,ha⟩ := card_pos.mp hp
    refine ⟨{a},singleton_subset_iff.mpr ha,by simp [hk₁],?_,?_⟩
    · intro i hi j hj _ _ _ _ hij
      exact (hij.ne ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm)).elim
    · have hz : cost B {a} = 0 := by simp [cost]
      simpa only [hk₁,hz,mul_zero,Nat.cast_one,one_pow,one_mul] using cost_nonneg B P

end
end UniformCostResearch.RoughShift

/-! 已核验的欧拉乘积极限、筛权和等差数列误差在这里合并。 -/

namespace UniformCostResearch.RoughShift
open Filter Real Finset
noncomputable section

theorem twins_pos : 0 < twins := by
  rw [twins_nat]
  exact Dyadic2k.P3star.twinConstant_pos

theorem product_input : ProductInput (exp eulerMascheroniConstant) := by
  have h := Dyadic2k.RI.goldbachEulerProduct_log_tendsto
  rw [Real.exp_neg] at h
  unfold ProductInput
  rw [twins_nat]
  exact h

/-- 所有充分大的 N 同时控制全部区间，B 还可以换成粗反射集的任意子集。 -/
theorem local_bound : ∀ᶠ N : ℕ in atTop, LocalBound N := by
  obtain ⟨c,hc,hap⟩ := progression_input
  exact local_of_weights twins_pos hc hap
    (weights_eventually (exp_pos _) twins_pos product_input rosser_density)

/-- 实际取得的平移构造，含最小基数、正差互异和原题的有序计数方式。 -/
theorem relaxed_search : ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ B ⊆ reflected N,
    ∃ A : Finset ℕ, Witness N B A ∧
      (N:ℝ) * cost B A ≤ 1598175/100000 * ((A.card:ℝ)*scale N)^2 := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (local_bound.and (ample twins_pos))
  refine ⟨max M 4,le_max_right _ _,?_⟩
  intro N hn B hb
  obtain ⟨hl,hk⟩ := hM N ((le_max_left _ _).trans hn)
  obtain ⟨A,ha⟩ := hl.select priced_sparse hk hb
  exact ⟨A,ha,ha.relaxed hl hb⟩

theorem sufficient : (∀ᶠ N : ℕ in atTop, Even N → SmallMass N) → Target :=
  target_of_small local_bound

theorem necessary : Target →
    ∀ᶠ N : ℕ in atTop, Even N → ((bad N).card:ℝ) < cap * scale N :=
  necessary_of_target local_bound

theorem sparse_if_small : ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, SmallMass N →
    ∃ A : Finset ℕ, A.card = quota N (scale N) ∧ UniqueDiff A ∧ Fits N (scale N) (bad N) A := by
  obtain ⟨M,h,hM⟩ := relaxed_search
  refine ⟨M,h,?_⟩
  intro N hn hm
  obtain ⟨A,ha,_⟩ := hM N hn _ (bad_subset N)
  exact ⟨A,ha.2.1,ha.2.2.1,ha.fits hm⟩

end
end UniformCostResearch.RoughShift

/-! 一条任意移动区间上的估计推出全部区间同时成立。 -/

namespace UniformCostResearch.RoughShift
open Filter Finset Real Wang2 WangSieve Dyadic2k.RI
open Wang2.Blocks UniformCostResearch.Moving Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight save clean)
open private Wang2.Count.error_bound from
  Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CentralCount
noncomputable section

theorem price_ratio {N k J : ℕ} {w : Weight} (hn : 0 < N) (hw : HighCertificate k N J w) :
    Wang2.Count.Price k w ≤ deepRate * singular N / log N := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < N)
  apply hw.price.trans_eq
  rw [WangSieve.base,stage_sing]
  ring

theorem scale_log {N : ℕ} (hn : 2 ≤ N) : scale N * log N = 2 * WangSieve.base N := by
  have hp : 0 < log N := log_pos (by exact_mod_cast hn)
  rw [scale_eq,stage_sing,WangSieve.base]
  field_simp

theorem moving_upper (bounds : ℕ → ℕ × ℕ) (e : ℝ) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, Even N →
      psift N (bounds N).1 (bounds N).2 ≤
        pvolume N (bounds N).1 (bounds N).2 * (deepRate * singular N / log N) +
          e * (scale N * log N) := by
  obtain ⟨J,_,hJ⟩ := high_certificates
  have ht : Tendsto (fun L : ℕ => log (L:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_of_block
  filter_upwards [hJ,clip_theta bounds LFunction_eq_zero_re J 2,dyadic.eventually r6_large,
    eventually_on_block (ht.eventually_ge_atTop (12/e)),
    eventually_on_block (eventually_ge_atTop 8)] with k hb hs hh hl hn N h₁ h₂ hN
  have : R6Large (2^k) := hh
  have s : Site k N := ⟨hN,h₁,h₂,hn N h₁⟩
  have hn' : 2 ≤ N := by have := s.big; omega
  obtain ⟨w,hw⟩ := hb N hn' h₁ h₂
  have h := (abs_le.mp (hs N s w hw.ready)).2
  rw [crop_price bounds s (Wang2.Count.scope s hw.ready)] at h
  have hd := Wang2.Count.error_bound s he (hl N h₁)
  have hg := mul_pos he (base_pos universal_half hn')
  have hp := mul_le_mul_of_nonneg_left (price_ratio s.pos hw)
    (pvolume_nonneg N (bounds N).1 (bounds N).2)
  rw [scale_log hn']
  apply (revenue_upper hn' hw).trans
  linarith only [h,hd,hg,hp]

theorem center_input : CenterInput := by
  intro e he
  let P (N U V : ℕ) := psift N U V ≤ pvolume N U V * (deepRate * singular N / log N) +
    e * (scale N * log N)
  have hc : ∀ N, ∃ p : ℕ × ℕ, P N p.1 p.2 → ∀ U V, P N U V := by
    intro N
    by_cases ha : ∀ U V, P N U V
    · exact ⟨(0,0),fun _ => ha⟩
    push Not at ha
    obtain ⟨u,v,h⟩ := ha
    exact ⟨(u,v),fun h' => (h h').elim⟩
  choose f hf using hc
  filter_upwards [moving_upper f e he] with N h hN
  exact hf N (h hN)

theorem high_intervals :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ B ⊆ center N, UpperOn N B localRate allowance := by
  obtain ⟨_,hc,hap⟩ := progression_input
  exact central_bound twins_pos center_input hc hap

end
end UniformCostResearch.RoughShift

/-! 把剪枝证书的实际价格带入任意移动区间的素数和。 -/

namespace UniformCostResearch.RoughShift
open Filter Finset Real Wang2 WangSieve Dyadic2k.RI
open Wang2.Blocks UniformCostResearch.Moving Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight save clean)
open private Wang2.Count.error_bound from
  Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CentralCount
noncomputable section

namespace SiftPlan
open WangSieve Dyadic2k.RI
open scoped Classical
variable (p : SiftPlan)

def survives (N m : ℕ) : Prop := ∀ q ∈ primeSet p.z N, ¬q ∣ m

def income (N U V : ℕ) := ∑ r ∈ (pband N U V).filter (fun r => p.survives N (N-r)), log r

theorem revenue_bound {k N J U V : ℕ} {w : Weight} (hw : p.Certificate k N J w) :
    p.income N U V ≤ cropRevenue N U V w := by
  rw [income,sum_filter,cropRevenue]
  refine sum_le_sum fun r hr => ?_
  have h := Wang2.Count.mem_pool.mp (pband_subset _ _ _ hr)
  have hl : 0 ≤ log r := log_nonneg (Nat.one_le_cast.mpr h.2.1.one_le)
  have ht := Nat.sub_pos_of_lt h.1.2
  apply le_trans _ (mul_le_mul_of_nonneg_left (hw.point _ ht.ne') hl)
  rw [sieveSetIndicator]
  by_cases hh : p.survives N (N-r)
  · rw [ite_eq_left hh]
    unfold survives at hh
    rw [ite_eq_left hh,mul_one]
  rw [ite_eq_right hh]
  unfold survives at hh
  rw [ite_eq_right hh,mul_zero]

theorem raised_ratio {N k J : ℕ} {w : Weight} (hn : 0 < N) (hw : p.Certificate k N J w) :
    Wang2.Count.Price k w ≤ p.rate * singular N / log N := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0:ℝ) < N)
  apply hw.tight.trans_eq
  rw [WangSieve.base,stage_sing]
  ring


def RaisedInput : Prop :=
  ∀ e : ℝ, 0 < e → ∀ᶠ N : ℕ in atTop, Even N → ∀ U V : ℕ,
    p.income N U V ≤ pvolume N U V * (p.rate * singular N / log N) +
      e * (scale N * log N)

theorem raised_moving (bounds : ℕ → ℕ × ℕ) (e : ℝ) (he : 0 < e) :
    ∀ᶠ N : ℕ in atTop, Even N →
      p.income N (bounds N).1 (bounds N).2 ≤
        pvolume N (bounds N).1 (bounds N).2 * (p.rate * singular N / log N) +
          e * (scale N * log N) := by
  obtain ⟨J,_,hJ⟩ := p.raised_certificates
  have ht : Tendsto (fun L : ℕ => log (L:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_of_block
  filter_upwards [hJ,clip_theta bounds LFunction_eq_zero_re J 2,dyadic.eventually r6_large,
    eventually_on_block (ht.eventually_ge_atTop (12/e)),
    eventually_on_block (eventually_ge_atTop 8)] with k hb hs hh hl hn N h₁ h₂ hN
  have : R6Large (2^k) := hh
  have s : Site k N := ⟨hN,h₁,h₂,hn N h₁⟩
  have hn' : 2 ≤ N := by have := s.big; omega
  obtain ⟨w,hw⟩ := hb N hn' h₁ h₂
  have h := (abs_le.mp (hs N s w hw.ready)).2
  rw [crop_price bounds s (Wang2.Count.scope s hw.ready)] at h
  have hd := Wang2.Count.error_bound s he (hl N h₁)
  have hg := mul_pos he (base_pos universal_half hn')
  have hp := mul_le_mul_of_nonneg_left (p.raised_ratio s.pos hw)
    (pvolume_nonneg N (bounds N).1 (bounds N).2)
  rw [scale_log hn']
  apply (p.revenue_bound hw).trans
  linarith only [h,hd,hg,hp]

theorem raised_input : p.RaisedInput := by
  intro e he
  let P (N U V : ℕ) := p.income N U V ≤ pvolume N U V * (p.rate * singular N / log N) +
    e * (scale N * log N)
  have hc : ∀ N, ∃ r : ℕ × ℕ, P N r.1 r.2 → ∀ U V, P N U V := by
    intro N
    by_cases ha : ∀ U V, P N U V
    · exact ⟨(0,0),fun _ => ha⟩
    push Not at ha
    obtain ⟨u,v,h⟩ := ha
    exact ⟨(u,v),fun h' => (h h').elim⟩
  choose f hf using hc
  filter_upwards [p.raised_moving f e he] with N h hN
  exact hf N (h hN)

end SiftPlan
end
end UniformCostResearch.RoughShift

/-! 由移动区间上界控制每一个中心区间。系数中保留恢复普通计数时的对数损失。 -/

namespace UniformCostResearch.RoughShift
open Filter Finset Real
noncomputable section

namespace SiftPlan
open scoped Classical
variable (p : SiftPlan)

def localUpper := p.rate+1/1000000

theorem income_lower {N a b : ℕ} {B : Finset ℕ} (h : B ⊆ center N) (hb' : ∀ m ∈ B, p.survives N m) (hn : 0 < N) :
    ((slice B a b).card:ℝ) * (log N - log 100000) ≤ p.income N (N-b) (N-a) := by
  have hr {m} (hm : m ∈ slice B a b) : 2 ≤ m ∧ m < N :=
    rough_range (mem_filter.mp (center_reflect (h (mem_filter.mp hm).1))).1
  have hi : Set.InjOn (fun m => N-m) ↑(slice B a b) := by
    intro m hm n hn he
    have := hr hm
    have := hr hn
    dsimp at he
    omega
  have him : (slice B a b).image (fun m => N-m) ⊆
      (pband N (N-b) (N-a)).filter (fun r => p.survives N (N-r)) := by
    intro r hx
    refine mem_filter.mpr ⟨(mem_filter.mp (center_map h hx)).1,?_⟩
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    rw [Nat.sub_sub_self (hr hm).2.le]
    exact hb' m (mem_filter.mp hm).1
  unfold income
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg him
    (f := fun p : ℕ => log p) (fun p hp _ => log_nonneg
      (Nat.one_le_cast.mpr (mem_filter.mp (mem_filter.mp hp).1).2.2.2.1.one_le)))
  rw [sum_image hi,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun m hm => ?_
  have ht : 0 < ((N-m:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt (hr hm).2)
  have hh : (N:ℝ) ≤ 100000*((N-m:ℕ):ℝ) := by
    exact_mod_cast (mem_filter.mp (h (mem_filter.mp hm).1)).2.1.le
  have hl := log_le_log (Nat.cast_pos.mpr hn) hh
  rw [log_mul (by norm_num) ht.ne'] at hl
  linarith only [hl]
theorem raised_center_ratio {N : ℕ} (ht : 0 < twins) (hn : 2 ≤ N) :
    0 ≤ p.rate*singular N/log N := by
  have hp := singular_pos ht N
  have hl : 0 < log N := log_pos (by exact_mod_cast hn)
  have := p.pos
  positivity

theorem raised_center_arith {N : ℕ} {L T : ℝ} (ht : 0 < twins) (hn : 2 ≤ N) (hL : 0 ≤ L)
    (h : T * ((1-slack)*log N) ≤ (L + pinch*N) * (p.rate*singular N/log N) +
      pinch * (scale N * log N)) :
    (N:ℝ) * T ≤ (p.localUpper * L + allowance * N) * scale N := by
  have hp := singular_pos ht N
  have hl := log_pos (by exact_mod_cast hn : 1 < (N:ℝ))
  have h₁ : T * (1-slack) * (log N)^2 ≤
      (p.rate*L+(p.rate+1)*pinch*N) * singular N := by
    rw [scale_eq] at h
    field_simp at h
    linarith only [h]
  have h₂ : p.rate*L+(p.rate+1)*pinch*N ≤ (1-slack)*(p.localUpper*L+allowance*N) := by
    have ha : p.rate ≤ (1-slack)*p.localUpper := by
      norm_num [localUpper,slack]
      linarith only [p.top]
    have hb : (p.rate+1)*pinch ≤ (1-slack)*allowance := by
      norm_num [pinch,slack,allowance]
      linarith only [p.top]
    linarith only [mul_le_mul_of_nonneg_right ha hL,mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg N)]
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right h₂ hp.le)
  rw [scale_eq,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (log N)^2)]
  apply le_of_mul_le_mul_right _ (by norm_num [slack] : 0 < 1-slack)
  linarith only [mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg N)]

theorem raised_center_bound (ht : 0 < twins) (hi : p.RaisedInput) {c : ℝ} (hc : 0 < c)
    (hap : ProgressionInput c) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ B ⊆ center N, (∀ m ∈ B, p.survives N m) → UpperOn N B p.localUpper allowance := by
  have hl := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (log 100000 / slack))
  filter_upwards [hi pinch pinch_pos,budget_small hc,hl,eventually_ge_atTop 2]
    with N hi' hb hlog hn
  have hl' : log 100000 ≤ log N * slack := (div_le_iff₀ slack_pos).mp hlog
  intro he B hB hsurv a b
  by_cases h : a ≤ b
  · have h₁ := pvolume_upper (U := N-b) (V := N-a) (by omega : 1 ≤ N)
      (apControl_of_estimate hc hap hn) (by omega) (by omega)
    have h₂ : ((N-a-(N-b):ℕ):ℝ) ≤ ((b-a:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
    have h₃ := h₁.trans (add_le_add h₂ hb)
    apply p.raised_center_arith ht hn (Nat.cast_nonneg _)
    apply le_trans _ ((hi' he (N-b) (N-a)).trans (add_le_add_left
      (mul_le_mul_of_nonneg_right h₃ (p.raised_center_ratio ht hn)) _))
    apply le_trans _ (p.income_lower (a := a) (b := b) hB hsurv (by omega))
    exact mul_le_mul_of_nonneg_left (by linarith only [hl']) (Nat.cast_nonneg _)
  · have hz : slice B a b = ∅ := eq_empty_iff_forall_notMem.mpr (by
      intro m hm
      have := (mem_filter.mp hm).2
      omega)
    rw [hz,card_empty,Nat.cast_zero,mul_zero]
    have hy : 0 ≤ scale N := by
      rw [scale_eq]
      exact div_nonneg (mul_nonneg (singular_pos ht _).le (Nat.cast_nonneg _)) (sq_nonneg _)
    have := p.pos
    unfold localUpper allowance
    positivity

theorem intervals :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ B ⊆ center N, (∀ m ∈ B, p.survives N m) →
      UpperOn N B p.localUpper allowance := by
  obtain ⟨_,hc,hap⟩ := progression_input
  exact p.raised_center_bound twins_pos p.raised_input hc hap

end SiftPlan

def raisedLocal : ℝ := 3682999/1000000
def pairLocal : ℝ := 3502936/1000000

theorem raised_intervals :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ B ⊆ center N, UpperOn N B raisedLocal allowance := by
  filter_upwards [roughPlan.intervals,eventually_ge_atTop 2] with N hi hn he B hB
  rw [show raisedLocal = roughPlan.localUpper by norm_num
    [raisedLocal,SiftPlan.localUpper,roughPlan,raisedRate]]
  apply hi he B hB
  intro m hm q hq hd
  have h := (mem_filter.mp (center_reflect (hB hm))).1
  obtain ⟨hp,_,_,hu⟩ := WangSieve.primeSet_mem.mp hq
  have hm' : 0 < m := by have := rough_range h; omega
  have hl : (N:ℝ)^alpha ≤ q :=
    (mem_filter.mp h).2 q (Nat.mem_primeFactors.mpr ⟨hp,hd,hm'.ne'⟩)
  exact (hu.trans_lt (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hn : 1 < (N:ℝ))
    (show roughPlan.z < alpha by norm_num [roughPlan,alpha,slack]))).not_ge hl

def pairCore (N : ℕ) := (center N).filter fun m : ℕ => m.Prime ∧ (N:ℝ)^pairPlan.z < (m:ℝ)

theorem pair_intervals :
    ∀ᶠ N : ℕ in atTop, Even N → UpperOn N (pairCore N) pairLocal allowance := by
  filter_upwards [pairPlan.intervals] with N hi he
  rw [show pairLocal = pairPlan.localUpper by norm_num [pairLocal,SiftPlan.localUpper,pairPlan]]
  apply hi he _ (filter_subset _ _)
  intro m hm q hq hd
  have hv := (mem_filter.mp hm).2
  obtain ⟨hp,_,_,hu⟩ := WangSieve.primeSet_mem.mp hq
  have hh := (Nat.prime_dvd_prime_iff_eq hp hv.1).mp hd
  exact hv.2.not_ge (hh ▸ hu)

end
end UniformCostResearch.RoughShift
