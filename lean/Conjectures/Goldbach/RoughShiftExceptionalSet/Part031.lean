import Conjectures.Goldbach.RoughShiftExceptionalSet.Part016
import Conjectures.Goldbach.RoughShiftPricedSidon
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part029
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part010
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part030
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveBlocks
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part028
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part012

/-! 从受信的加权 Sidon 选择中取 L=k+1，额外的有限抽样系数完全被非对角因子抵消。 -/

namespace ExceptionalSetResearch.RoughShift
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
end ExceptionalSetResearch.RoughShift

/-! 已核验的欧拉乘积极限、筛权和等差数列误差在这里合并。 -/

namespace ExceptionalSetResearch.RoughShift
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
end ExceptionalSetResearch.RoughShift

/-! 一条任意移动区间上的估计推出全部区间同时成立。 -/

namespace ExceptionalSetResearch.RoughShift
open Filter Finset Real Wang2 WangSieve Dyadic2k.RI
open Wang2.Blocks ExceptionalSetResearch.Moving Goldbach.Dyadic2k.HighModulus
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
end ExceptionalSetResearch.RoughShift
