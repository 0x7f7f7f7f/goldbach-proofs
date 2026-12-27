import Mathlib
import Conjectures.Goldbach.RoughShiftExceptionalSet

private lemma fifthJ (N : ℕ) (C : Finset ℕ) (hc : ∀ p ∈ C, 1 < N-p) :
    C.sum (fun p => (ArithmeticFunction.liouville (N-p) : ℝ)) ≤
      (C.card : ℝ) - 2 * ((C.filter (fun p => Nat.Prime (N-p))).card : ℝ) := by
  have hs : (C.card : ℝ) = C.sum (fun _ => (1 : ℝ)) := by simp
  rw [hs, Finset.natCast_card_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hm := hc p hp
  rw [ArithmeticFunction.liouville_apply (n := N-p) (by omega : N-p ≠ 0)]
  push_cast
  by_cases h : Nat.Prime (N-p)
  · rw [if_pos h, ArithmeticFunction.cardFactors_eq_one_iff_prime.mpr h]
    norm_num
  · rw [if_neg h, mul_zero, sub_zero]
    apply le_of_abs_le
    simp [abs_pow]

-- Adapted from RoughShiftExceptionalSet Parts 004,020,021,025,038.
namespace ExceptionalSetResearch.RoughShift
open Finset
noncomputable section
def fifth_alpha : ℝ := 1/5
def fifth_rough (N : ℕ) : Finset ℕ := by
  classical
  exact (Ico 2 N).filter (fun m => ∀ p ∈ m.primeFactors, (N:ℝ)^fifth_alpha ≤ (p:ℝ))
def fifth_reflected (N : ℕ) : Finset ℕ := (fifth_rough N).filter fun m => (N-m).Prime
theorem fifth_rough_range {N m : ℕ} (h : m ∈ fifth_rough N) : 2 ≤ m ∧ m < N := by
  classical
  exact mem_Ico.mp (mem_filter.mp h).1
theorem fifth_reflected_small {N : ℕ} {S : Finset ℕ} {Q : ℝ}
    (hs : S ⊆ fifth_reflected N) (hq : 0 ≤ Q) :
    ((S.filter (fun m => ((N-m:ℕ):ℝ) ≤ Q)).card : ℝ) ≤ Q := by
  have c : (S.filter (fun m => ((N-m:ℕ):ℝ) ≤ Q)).card ≤ (Icc 1 ⌊Q⌋₊).card := by
    apply card_le_card_of_injOn (fun m => N-m)
    · intro m hm
      obtain ⟨h,hq'⟩ := mem_filter.mp hm
      have hp := (mem_filter.mp (hs h)).2
      exact mem_Icc.mpr ⟨hp.pos,Nat.le_floor hq'⟩
    · intro i hi j hj he
      have hi' := fifth_rough_range (mem_filter.mp (hs (mem_filter.mp hi).1)).1
      have hj' := fifth_rough_range (mem_filter.mp (hs (mem_filter.mp hj).1)).1
      dsimp at he
      omega
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at c
  exact (Nat.cast_le.mpr c).trans (Nat.floor_le hq)
end
end ExceptionalSetResearch.RoughShift
namespace ExceptionalSetResearch.RoughShift
open Real Filter Finset Wang2 WangSieve Dyadic2k.RI
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology
noncomputable section

def fifth_broadParam : ℝ := 3330000/1000000
def fifth_broadCap : ℝ := 286000/1000000
def fifth_broadRate : ℝ := 3090000/1000000
def fifth_broadZ : ℝ := fifth_alpha - 2*slack

theorem fifth_broadZ_pos : 0 < fifth_broadZ := by norm_num [fifth_broadZ,fifth_alpha,slack]

theorem fifth_broad_density_pos : 0 < densityLimit fifth_broadZ := by
  have := fifth_broadZ_pos
  unfold densityLimit
  positivity

theorem fifth_broadLevel_lt : (fifth_alpha-slack) * fifth_broadParam < broadExponent := by
  norm_num [fifth_alpha,slack,fifth_broadParam,broadExponent]

theorem fifth_broad_cap_log : log (fifth_broadParam-2) ≤ fifth_broadCap := by
  rw [Real.log_le_iff_le_exp (by norm_num [fifth_broadParam] : 0 < fifth_broadParam-2)]
  apply le_trans _ (sum_le_exp_of_nonneg (by norm_num [fifth_broadCap]) 6)
  norm_num [sum_range_succ,fifth_broadCap,fifth_broadParam,Nat.factorial]

theorem fifth_broad_integral :
    (∫ t in (2:ℝ)..(fifth_broadParam-1), log (t-1)/t) ≤ sharpPoly fifth_broadCap :=
  sharp_integral (by norm_num [fifth_broadParam]) fifth_broad_cap_log (by norm_num [fifth_broadCap])

theorem fifth_broad_rate_lt :
    2 / (fifth_broadParam*fifth_broadZ) * (1+sharpPoly fifth_broadCap) < fifth_broadRate := by
  norm_num [sharpPoly,logPoly,fifth_broadCap,fifth_broadParam,fifth_broadZ,fifth_alpha,slack,fifth_broadRate]

theorem fifth_broad_factor :
    densityLimit fifth_broadZ * suzukiContinuousUpperFactor fifth_broadParam < 2 * fifth_broadRate := by
  have h₃ : 3 ≤ fifth_broadParam := by norm_num [fifth_broadParam]
  have h₅ : fifth_broadParam ≤ 5 := by norm_num [fifth_broadParam]
  rw [suzukiContinuousUpperFactor_eq_second_source_formula jr1965Section13HatSourceContract h₃ h₅,
    rosserSieveAmplitude_eq]
  have hx : 0 ≤ 2 * exp eulerMascheroniConstant / fifth_broadParam :=
    div_nonneg (by positivity) (by linarith)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add_right fifth_broad_integral 1) hx)
    fifth_broad_density_pos.le)
  apply lt_of_eq_of_lt _ (mul_lt_mul_of_pos_left fifth_broad_rate_lt (show (0:ℝ)<2 by norm_num))
  rw [densityLimit,Real.exp_neg]
  change 2 * (exp eulerMascheroniConstant)⁻¹ / fifth_broadZ * _ = _
  have hp : 0 < fifth_broadZ := fifth_broadZ_pos
  have hd : 0 < fifth_broadParam := by linarith
  field_simp

def fifth_broadEnvelope (e : ℝ) := (suzukiContinuousUpperFactor fifth_broadParam + e)

theorem fifth_broad_factor_pos : 0 < suzukiContinuousUpperFactor fifth_broadParam := by
  have h₃ : 3 ≤ fifth_broadParam := by norm_num [fifth_broadParam]
  have h₅ : fifth_broadParam ≤ 5 := by norm_num [fifth_broadParam]
  rw [suzukiContinuousUpperFactor_eq_second_source_formula jr1965Section13HatSourceContract h₃ h₅,
    rosserSieveAmplitude_eq]
  have h₀ : 0 ≤ (∫ t in (2:ℝ)..(fifth_broadParam-1), log (t-1) / t) := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro x hx
    exact div_nonneg (log_nonneg (by linarith [hx.1])) (by linarith [hx.1])
  have hp : 0 < fifth_broadParam := by linarith
  positivity

theorem fifth_broad_margin :
    ∃ e : ℝ, 0 < e ∧ (densityLimit fifth_broadZ+e)*fifth_broadEnvelope e ≤ 2*fifth_broadRate := by
  have hc : Continuous (fun e : ℝ => (densityLimit fifth_broadZ+e)*fifth_broadEnvelope e) := by
    unfold fifth_broadEnvelope
    fun_prop
  have h₀ : (densityLimit fifth_broadZ+0)*fifth_broadEnvelope 0 < 2*fifth_broadRate := by
    simpa [fifth_broadEnvelope] using fifth_broad_factor
  have h : ∀ᶠ e : ℝ in 𝓝[>] 0, (densityLimit fifth_broadZ+e)*fifth_broadEnvelope e < 2*fifth_broadRate :=
    (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)).eventually (gt_mem_nhds h₀)
  have hp : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he,hb⟩ := (hp.and h).exists
  exact ⟨e,he,hb.le⟩


end
end ExceptionalSetResearch.RoughShift
namespace ExceptionalSetResearch.RoughShift
open Finset Filter Real WangSieve Dyadic2k.RI
open scoped Classical
noncomputable section

def fifth_broadPrimes (X : ℕ) := (range (⌊(X:ℝ)^(fifth_alpha-slack)⌋₊+1)).filter
  (fun p : ℕ => p.Prime ∧ Odd p)

def fifth_broadWeight (X : ℕ) := mainRosser (fifth_broadPrimes X) (broadD X) true

theorem fifth_broad_mem {X p : ℕ} :
    p ∈ fifth_broadPrimes X ↔ p.Prime ∧ Odd p ∧ (p:ℝ) ≤ (X:ℝ)^(fifth_alpha-slack) := by
  simp only [fifth_broadPrimes,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff
    (by positivity : 0 ≤ (X:ℝ)^(fifth_alpha-slack))]
  tauto

theorem fifth_broad_odd (X : ℕ) : ∀ p ∈ fifth_broadPrimes X, p.Prime ∧ Odd p :=
  fun _ hp => ⟨(fifth_broad_mem.mp hp).1,(fifth_broad_mem.mp hp).2.1⟩

theorem fifth_broad_gt {X n p : ℕ} (hp : p ∈ exclude (fifth_broadPrimes X) n) :
    p.Prime ∧ 2 < p := by
  obtain ⟨h,o⟩ := fifth_broad_odd X _ (mem_filter.mp hp).1
  have hne : p ≠ 2 := by rintro rfl; norm_num [Nat.odd_iff] at o
  exact ⟨h,lt_of_le_of_ne h.two_le hne.symm⟩

theorem fifth_broad_weight_abs (X d : ℕ) : |fifth_broadWeight X d| ≤ 1 :=
  rosserArithmeticWeight_abs_le_one (fifth_broadPrimes X) (broadD X) true d

theorem fifth_broad_cut :
    ∀ᶠ X : ℕ in atTop, ∀ p ∈ fifth_broadPrimes X,
      p < ⌈(broadD X : ℝ)^(1/fifth_broadParam)⌉₊ ∧ p < broadD X := by
  have hh := cut_level (by norm_num [fifth_alpha,slack]) (by norm_num [fifth_broadParam]) fifth_broadLevel_lt
  filter_upwards [hh,eventually_ge_atTop 1] with X hc hx p hp
  have h : (p:ℝ) < (broadD X:ℝ)^(1/fifth_broadParam) := (fifth_broad_mem.mp hp).2.2.trans_lt hc
  have hD : (1:ℝ) ≤ broadD X := by exact_mod_cast (broad_level hx).1
  have ht := Real.rpow_le_rpow_of_exponent_le hD (show 1/fifth_broadParam ≤ 1 by norm_num [fifth_broadParam])
  rw [Real.rpow_one] at ht
  exact ⟨Nat.lt_ceil.mpr h, Nat.cast_lt.mp (h.trans_le ht)⟩

theorem fifth_broad_subset :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, n ≤ 2*X →
      primeSet fifth_broadZ n ⊆ exclude (fifth_broadPrimes X) n := by
  have hh := (tendsto_rpow_atTop (show 0 < slack by norm_num [slack])).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hh.eventually_ge_atTop 2,eventually_ge_atTop 1] with X hc hx n hn p hp
  change 2 ≤ (X:ℝ)^slack at hc
  obtain ⟨h₁,h₂,h₃,h₄⟩ := primeSet_mem.mp hp
  refine mem_filter.mpr ⟨fifth_broad_mem.mpr ⟨h₁,h₂,h₄.trans ?_⟩,h₃⟩
  have hxp : 0 < (X:ℝ) := by exact_mod_cast hx
  calc
    _ ≤ ((2:ℝ)*X)^fifth_broadZ :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) fifth_broadZ_pos.le
    _ = (2:ℝ)^fifth_broadZ * (X:ℝ)^fifth_broadZ := Real.mul_rpow (by norm_num) hxp.le
    _ ≤ (X:ℝ)^slack * (X:ℝ)^fifth_broadZ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_trans _ hc
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
        (show fifth_broadZ ≤ 1 by norm_num [fifth_broadZ,fifth_alpha,slack])
    _ = _ := by rw [← Real.rpow_add hxp,show slack+fifth_broadZ=fifth_alpha-slack by unfold fifth_broadZ; ring]

structure fifth_BroadCover (X n : ℕ) : Prop where
  nonneg : ∀ m : ℕ, 0 < m → 0 ≤ rowValue (broadD X) (fifth_broadWeight X) m
  one_le : ∀ m ∈ fifth_rough n, 1 ≤ rowValue (broadD X) (fifth_broadWeight X) m

theorem fifth_broad_cover : ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, X ≤ n → fifth_BroadCover X n := by
  filter_upwards [fifth_broad_cut,(floor_power_tendsto broadExponent_pos).eventually_gt_atTop 1,
    eventually_gt_atTop 1] with X hc hd hx n hn
  have h (m : ℕ) (hm : 0 < m) :
      sieveSetIndicator (fifth_broadPrimes X) m ≤ rowValue (broadD X) (fifth_broadWeight X) m := by
    unfold fifth_broadWeight
    rw [row_divisor (fifth_broad_odd X) _ hm]
    exact (rosser_divisor_sum_sandwich _ _ hm.ne' (fun p hp => (fifth_broad_odd X p hp).1)
      (fun p hp => (hc p hp).2) hd).2
  constructor
  · intro m hm
    apply le_trans _ (h m hm)
    unfold sieveSetIndicator
    split <;> norm_num
  intro m hm
  have hm₀ := (fifth_rough_range hm).1
  apply le_trans _ (h m (by omega))
  refine le_of_eq (Eq.symm (ite_eq_left ?_))
  intro p hp hdvd
  have hf := (mem_filter.mp hm).2 p (Nat.mem_primeFactors.mpr
    ⟨(fifth_broad_odd X _ hp).1,hdvd,by omega⟩)
  have hr := Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hx : (1:ℝ) < X)
    (show fifth_alpha-slack < fifth_alpha by norm_num [slack])
  exact ((fifth_broad_mem.mp hp).2.2.trans_lt (hr.trans_le
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by norm_num [fifth_alpha])))).not_ge hf

end
end ExceptionalSetResearch.RoughShift
namespace ExceptionalSetResearch.RoughShift
open Real Filter Finset WangSieve Dyadic2k.RI
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable section

theorem fifth_broad_main (ht : 0 < twins) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ Icc X (2*X),
      log n * rowMain (broadD X) n (fifth_broadWeight X) ≤ fifth_broadRate * singular n := by
  obtain ⟨e,he,hm⟩ := fifth_broad_margin
  have hbound := broad_upper_density (show 3/2 ≤ fifth_broadParam by norm_num [fifth_broadParam]) he
  have hprod := densityRatio_bounds fifth_broadZ_pos (by norm_num [fifth_broadZ,fifth_alpha,slack]) he
  obtain ⟨N,hN⟩ := eventually_atTop.mp hprod
  filter_upwards [(floor_power_tendsto broadExponent_pos).eventually hbound,fifth_broad_subset,fifth_broad_cut,
    eventually_ge_atTop N,eventually_ge_atTop 1] with X hr hs hc hx hx₁ n hn
  obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
  let P := exclude (fifth_broadPrimes X) n
  have hsing : 0 < WangSieve.sing n := by
    have h := singular_pos ht n
    rw [stage_sing] at h
    linarith
  have hlog := log_nonneg (by exact_mod_cast hx₁.trans hn₁ : (1:ℝ) ≤ n)
  have hupper : 0 ≤ fifth_broadEnvelope e := add_nonneg fifth_broad_factor_pos.le he.le
  have h₀ : rowMain (broadD X) n (fifth_broadWeight X) ≤
      rosserDensityProduct P * fifth_broadEnvelope e := by
    rw [fifth_broadWeight,reduced_main (fifth_broad_odd X)]
    exact hr P (fun _ hp => fifth_broad_gt hp) (fun _ hp => (hc _ (mem_filter.mp hp).1).1)
  have h₁ := broad_product_le (fun p hp => (fifth_broad_gt (n := n) (X := X) (p := p) hp).2) (hs n hn₂)
  have h₂ : log n * rosserDensityProduct (primeSet fifth_broadZ n) ≤
      (densityLimit fifth_broadZ + e) * WangSieve.sing n :=
    (div_le_iff₀ hsing).mp (hN n (hx.trans hn₁)).2
  calc
    _ ≤ log n * (rosserDensityProduct (primeSet fifth_broadZ n) * fifth_broadEnvelope e) :=
      mul_le_mul_of_nonneg_left (h₀.trans (mul_le_mul_of_nonneg_right h₁ hupper)) hlog
    _ = log n * rosserDensityProduct (primeSet fifth_broadZ n) * fifth_broadEnvelope e := (mul_assoc ..).symm
    _ ≤ (densityLimit fifth_broadZ + e) * WangSieve.sing n * fifth_broadEnvelope e :=
      mul_le_mul_of_nonneg_right h₂ hupper
    _ = (densityLimit fifth_broadZ + e) * fifth_broadEnvelope e * WangSieve.sing n := by ring
    _ ≤ 2 * fifth_broadRate * WangSieve.sing n := mul_le_mul_of_nonneg_right hm hsing.le
    _ = _ := by rw [stage_sing]; ring

end
end ExceptionalSetResearch.RoughShift
namespace ExceptionalSetResearch.RoughShift
open Finset Filter RoughShiftExceptionalLibrary.Goldbach RoughShiftExceptionalLibrary.Goldbach.Linnik RoughShiftExceptionalLibrary.Goldbach.LinnikAssembly Real
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)
noncomputable section

theorem fifth_row_between {D U V n a b : ℕ} {w : ℕ → ℝ} {Q : ℝ}
    (hw : ∀ m : ℕ, 0 < m → 0 ≤ rowValue D w m)
    (hr : ∀ m ∈ fifth_rough n, 1 ≤ rowValue D w m)
    (hVU : V ≤ U) (ha : V ≤ a-1) (hb : min b n ≤ U) (hq : 1 ≤ Q) :
    ((slice (fifth_reflected n) a b).card:ℝ) * log Q ≤
      rowPrime D U n w - rowPrime D V n w + Q * log Q := by
  let S := slice (fifth_reflected n) a b
  have hs : S ⊆ fifth_reflected n := filter_subset _ _
  have hsub : rowEntries V n ⊆ rowEntries U n := by
    intro m hm
    obtain ⟨h,h'⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨h,h'.trans hVU⟩
  have ht : ∑ m ∈ S, rowTerm D n w m ≤ rowPrime D U n w - rowPrime D V n w := by
    rw [rowPrime_eq,rowPrime_eq,← sum_sdiff_eq_sub hsub]
    apply sum_le_sum_of_subset_of_nonneg
    · intro m hm
      have h := fifth_rough_range (mem_filter.mp (hs hm)).1
      have h' := (mem_filter.mp hm).2
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr (by omega),by omega⟩,?_⟩
      intro hV
      have h'' : m ≤ V := (mem_filter.mp hV).2
      omega
    · intro m hm _
      have h₀ := (mem_Icc.mp (mem_filter.mp (mem_sdiff.mp hm).1).1).1
      exact mul_nonneg (hw m h₀) vonMangoldt_nonneg
  have hq' := mul_le_mul_of_nonneg_right (fifth_reflected_small hs (zero_le_one.trans hq))
    (log_nonneg hq)
  apply le_trans _ (add_le_add ht hq')
  simp only [← nsmul_eq_mul,← sum_const,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨hm₁,hm₂⟩ := mem_filter.mp (hs hm)
  have h := fifth_rough_range hm₁
  split
  · exact le_add_of_nonneg_left (mul_nonneg (hw m (by omega)) vonMangoldt_nonneg)
  · rename_i hq₁
    rw [rowTerm,vonMangoldt_apply_prime hm₂,add_zero]
    have hl := log_le_log (zero_lt_one.trans_le hq) (le_of_not_ge hq₁)
    exact hl.trans (le_mul_of_one_le_left ((log_nonneg hq).trans hl) (hr m hm₁))

end
end ExceptionalSetResearch.RoughShift

/-! 在一个固定网格上要求行误差小。先换到目标自身的对数，再作差。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter Real RoughShiftExceptionalLibrary.Goldbach RoughShiftExceptionalLibrary.Goldbach.Linnik RoughShiftExceptionalLibrary.Goldbach.LinnikAssembly
noncomputable section

def fifth_rowErrors (X U n : ℕ) := rowDeviation X (broadD X) U (fifth_broadWeight X) n
def fifth_RowGood (X n : ℕ) : Prop :=
  ∀ U ∈ broadNodes (2*X), |fifth_rowErrors X U n| ≤ tolerance*x X

def fifth_prefixRow (X U n : ℕ) := rowPrime (broadD X) U n (fifth_broadWeight X)
def fifth_densityRow (X n : ℕ) := rowMain (broadD X) n (fifth_broadWeight X)

def fifth_RowAccurate (X n : ℕ) : Prop :=
  ∀ U ∈ broadNodes (2*X),
    |log n * (fifth_prefixRow X U n - (min U (n-1):ℕ) * fifth_densityRow X n)| ≤ 2*tolerance*x X

theorem fifth_row_accurate (ht : 0 < twins) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ Icc X (2*X), fifth_RowGood X n → fifth_RowAccurate X n := by
  filter_upwards [row_control (tolerance_pos ht),eventually_ge_atTop 1] with X hc hx n hn hg U hu
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
  have hn₁ := hx.trans h₁
  have hm := hc n hn₁ h₂ U _ (fifth_broad_weight_abs X) (hg U hu)
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn₁
  have hl : log n ≤ L X := by
    unfold L
    exact (log_le_log (zero_lt_one.trans_le hp)
      (show (n:ℝ) ≤ 2*x X by unfold x; exact_mod_cast h₂)).trans (le_add_of_nonneg_left zero_le_one)
  rw [← mul_sub,abs_mul,abs_of_nonneg ((log_nonneg hp).trans hl)] at hm
  rw [abs_mul,abs_of_nonneg (log_nonneg hp)]
  exact (mul_le_mul_of_nonneg_right hl (abs_nonneg _)).trans hm

theorem fifth_row_subtraction {X n U V : ℕ} (h : fifth_RowAccurate X n)
    (hU : U ∈ broadNodes (2*X)) (hV : V ∈ broadNodes (2*X)) (hVU : V ≤ U)
    (hd : log n * fifth_densityRow X n ≤ fifth_broadRate * singular n) :
    log n * (fifth_prefixRow X U n - fifth_prefixRow X V n) ≤
      (((min U (n-1):ℕ):ℝ) - ((min V (n-1):ℕ):ℝ)) * (fifth_broadRate * singular n) +
        4*tolerance*x X := by
  have hm := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr
    (Nat.cast_le.mpr (min_le_min_right (n-1) hVU) : ((min V (n-1):ℕ):ℝ) ≤ ((min U (n-1):ℕ):ℝ)))
  linarith only [hm,(abs_le.mp (h U hU)).2,(abs_le.mp (h V hV)).1]

end
end ExceptionalSetResearch.RoughShift

/-! 整个反射区间的计数上界。这里保留了所有反射素数，包括整除目标的素数。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter Real RoughShiftExceptionalLibrary.Goldbach
noncomputable section

def fifth_broadLocal : ℝ := 3091000/1000000
def fifth_broadError : ℝ := 30/meshSize

theorem fifth_broad_arith {n : ℕ} {T B : ℝ} (ht : 0 < twins) (hn : 2 ≤ n)
    (hB : 0 ≤ B) (h : T * ((1-slack)*log n) * log n ≤
      (B+6/meshSize*n) * (fifth_broadRate * singular n) + 5/meshSize*n*singular n +
        1/meshSize*n*singular n) :
    (n:ℝ)*T ≤ (fifth_broadLocal*B+fifth_broadError*n)*scale n := by
  have hs := singular_pos ht n
  have hl := log_pos (by exact_mod_cast hn : 1 < (n:ℝ))
  have h₁ : (B+6/meshSize*n) * fifth_broadRate + 5/meshSize*n + 1/meshSize*n ≤
      (1-slack)*(fifth_broadLocal*B+fifth_broadError*n) := by
    norm_num [fifth_broadRate,fifth_broadLocal,fifth_broadError,meshSize,slack]
    linarith only [hB,Nat.cast_nonneg (α := ℝ) n]
  have h₂ : T * ((1-slack)*log n) * log n ≤ (1-slack)*(fifth_broadLocal*B+fifth_broadError*n)*singular n :=
    by linarith only [h,mul_le_mul_of_nonneg_right h₁ hs.le]
  rw [scale_eq,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (log n)^2)]
  apply le_of_mul_le_mul_right _ (by norm_num [slack] : 0 < 1-slack)
  linarith only [mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg n)]

theorem fifth_broad_interval {X n : ℕ} (ht : 0 < twins) (hn : meshSize ≤ n) (hx : Shell (2*X) n)
    (h : fifth_RowAccurate X n) (hc : fifth_BroadCover X n)
    (hd : log n * fifth_densityRow X n ≤ fifth_broadRate * singular n)
    (hq : 1 ≤ smallRow n ∧ log n * (smallRow n * log (smallRow n)) ≤ 1/meshSize*n*singular n) :
    UpperOn n (fifth_reflected n) fifth_broadLocal fifth_broadError := by
  have hn₂ : 2 ≤ n := (show 2 ≤ meshSize by decide).trans hn
  have hnp : 1 < (n:ℝ) := by exact_mod_cast hn₂
  have hl := log_pos hnp
  have hr : 0 ≤ fifth_broadRate * singular n := mul_nonneg (by norm_num [fifth_broadRate]) (singular_pos ht n).le
  have ht' : 4*tolerance*x X ≤ 5/meshSize*n*singular n := by
    have he := tolerance_small ht hx
    push_cast at he
    unfold x
    linarith only [he,mul_nonneg (tolerance_pos ht).le (Nat.cast_nonneg X)]
  intro a b
  obtain ⟨U,hU,V,hV,hVU,ha,hb,hg⟩ := row_nodes (a := a) (b := b) hx.2
  have h₁ := fifth_row_between hc.nonneg hc.one_le hVU ha hb hq.1
  have h₂ := fifth_row_subtraction h hU hV hVU hd
  have h₃ := mul_le_mul_of_nonneg_right (node_gap hn hx hg) hr
  have h₄ : log (smallRow n) = (1-slack)*log n := log_rpow (zero_lt_one.trans hnp) _
  apply fifth_broad_arith ht hn₂ (Nat.cast_nonneg _)
  rw [← h₄]
  unfold fifth_prefixRow at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ hl.le,h₂,h₃,hq.2,ht']

theorem fifth_broad_intervals (ht : 0 < twins) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, X < n → n ≤ 2*X → fifth_RowGood X n →
      UpperOn n (fifth_reflected n) fifth_broadLocal fifth_broadError := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (smallRow_err ht)
  filter_upwards [fifth_row_accurate ht,fifth_broad_cover,fifth_broad_main ht,eventually_ge_atTop meshSize,
    eventually_ge_atTop N] with X ha hc hd hm hX n hn h₂ hg
  have hi := mem_Icc.mpr ⟨hn.le,h₂⟩
  exact fifth_broad_interval ht (hm.trans hn.le) ⟨by omega,h₂⟩ (ha _ hi hg)
    (hc n hn.le) (hd n hi) (hN n (hX.trans hn.le))
end
end ExceptionalSetResearch.RoughShift
namespace ExceptionalSetResearch.RoughShift
open Finset Filter RoughShiftExceptionalLibrary.Goldbach RoughShiftExceptionalLibrary.Goldbach.GeneralTargets
open scoped Classical
noncomputable section

def fifth_irregularRows (X : ℕ) := (Icc X (2*X)).filter fun n => ¬fifth_RowGood X n

theorem fifth_count_rows {θ : ℝ} (hθ : 1/3 < θ) :
    ∀ᶠ X : ℕ in atTop, ((fifth_irregularRows X).card:ℝ) ≤
      ((meshSize:ℝ)+2)*2*(X:ℝ)^θ := by
  filter_upwards [row_rare hθ (tolerance_pos twins_pos)] with X hc
  have hn : ((broadNodes (2*X)).card:ℝ) ≤ (meshSize:ℝ)+2 := by
    exact_mod_cast broad_nodes_card (2*X)
  rw [mul_assoc]
  exact (count_checks (Icc X (2*X)) (broadNodes (2*X)) (fifth_irregularRows X) (fifth_rowErrors X)
    (u := tolerance*x X) (C := 2*x X ^ θ)
    (fun U => hc (broadD X) U _ (fifth_broad_weight_abs X)) (fun _ h => mem_filter.mp h)).trans
    (mul_le_mul_of_nonneg_right hn (by unfold x; positivity))

theorem fifth_broad_blocks {θ : ℝ} (hθ : 1/3 < θ) :
    BlockThin θ (fun n => UpperOn n (fifth_reflected n) fifth_broadLocal fifth_broadError) := by
  refine ⟨1+((meshSize:ℝ)+2)*2,by positivity,?_⟩
  filter_upwards [fifth_count_rows hθ,fifth_broad_intervals twins_pos,eventually_ge_atTop 1] with X hc hd hx
  have hs : blockBad (fun n => UpperOn n (fifth_reflected n) fifth_broadLocal fifth_broadError) X ⊆
      insert X (fifth_irregularRows X) := by
    intro n hn
    obtain ⟨hi,_,hf⟩ := member_block_bad.mp hn
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hi
    rcases h₁.eq_or_lt with h|h
    · exact mem_insert.mpr (Or.inl h.symm)
    exact mem_insert.mpr (.inr (mem_filter.mpr ⟨hi,fun hr => hf (hd n h h₂ hr)⟩))
  apply le_trans (Nat.cast_le.mpr ((card_le_card hs).trans (card_insert_le _ _)))
  rw [Nat.cast_add,Nat.cast_one]
  have h₀ := Real.one_le_rpow (Nat.one_le_cast.mpr hx) (show 0 ≤ θ by linarith)
  linarith only [h₀,hc]
end
end ExceptionalSetResearch.RoughShift
open ExceptionalSetResearch.RoughShift Finset Filter

private def fCandidates (N : ℕ) := (range N).filter (fun p => Nat.Prime p ∧ N < 3*p ∧
  3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)

private lemma fUpper (N : ℕ) :
    (fCandidates N).card ≤ (slice (fifth_reflected N) (N/3+1) ((2*N+2)/3)).card := by
  classical
  apply card_le_card_of_injOn (fun p => N-p)
  · intro p hp
    obtain ⟨_,hpr,ha,hb,hm,hr⟩ := mem_filter.mp hp
    have hq : N-p ∈ fifth_rough N := by
      refine mem_filter.mpr ⟨mem_Ico.mpr (by omega),?_⟩
      intro r hr'
      obtain ⟨hprim,hdvd,_⟩ := Nat.mem_primeFactors.mp hr'
      have hle := Nat.minFac_le_of_dvd hprim.two_le hdvd
      have hpow : (N:ℝ) ≤ (r:ℝ)^5 := by
        exact_mod_cast hr.le.trans (Nat.pow_le_pow_left hle 5)
      apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity : (0:ℝ) ≤ r)
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg N), show fifth_alpha * (↑(5:ℕ):ℝ) = 1 by norm_num [fifth_alpha], Real.rpow_one]
      exact hpow
    change N-p ∈ slice (fifth_reflected N) (N/3+1) ((2*N+2)/3)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hq,?_⟩,?_⟩
    · rwa [show N-(N-p) = p by omega]
    · change N/3+1 ≤ N-p ∧ N-p < (2*N+2)/3
      omega
  · intro p hp q hq he
    have hp' := mem_range.mp (mem_filter.mp hp).1
    have hq' := mem_range.mp (mem_filter.mp hq).1
    change N-p = N-q at he
    omega

private lemma fLower (N : ℕ) (hn : 1000000 ≤ N) :
    (pairSlice N (N/3+1) ((2*N+2)/3)).card ≤
      ((fCandidates N).filter (fun p => Nat.Prime (N-p))).card := by
  apply card_le_card_of_injOn (fun m => N-m)
  · intro m hm
    obtain ⟨hs,hpr⟩ := mem_filter.mp hm
    obtain ⟨hf,ha,hb⟩ := mem_filter.mp hs
    have hp := (mem_filter.mp hf).2
    have he : N-(N-m) = m := by omega
    have h5 : N < m.minFac^5 := by
      rw [hpr.minFac_eq]
      have hh : m^2 ≤ m^5 := Nat.pow_le_pow_right hpr.pos (by decide)
      nlinarith [show N < 3*m by omega,show 4 ≤ m by omega]
    change N-m ∈ (fCandidates N).filter (fun p => Nat.Prime (N-p))
    simp only [fCandidates, mem_filter, mem_range, he]
    exact ⟨⟨by omega,hp,by omega,by omega,hpr.one_lt,h5⟩,hpr⟩
  · intro i hi j hj he
    have h1 := (mem_filter.mp (mem_filter.mp hi).1).2
    have h2 := (mem_filter.mp (mem_filter.mp hj).1).2
    change N-i = N-j at he
    omega

private lemma fCounts (N : ℕ) (hn : 1000000 ≤ N) (hy : 0 < scale N)
    (hd : DensePairs N) (hu : UpperOn N (fifth_reflected N) fifth_broadLocal fifth_broadError) :
    ((fCandidates N).card:ℝ) ≤ 311/100*(scale N/3) ∧
    999/1000*(scale N/3) ≤ (((fCandidates N).filter (fun p => Nat.Prime (N-p))).card:ℝ) := by
  let a := N/3+1
  let b := (2*N+2)/3
  have hl : (N:ℝ) ≤ 3*((b-a:ℕ):ℝ)+6 := by exact_mod_cast (show N ≤ 3*(b-a)+6 by unfold a b; omega)
  have hh : 3*((b-a:ℕ):ℝ) ≤ (N:ℝ)+3 := by exact_mod_cast (show 3*(b-a) ≤ N+3 by unfold a b; omega)
  have hn' : (1000000:ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : 0 < (N:ℝ) := by linarith
  constructor
  · have h : fifth_broadLocal*((b-a:ℕ):ℝ)+fifth_broadError*N ≤ (N:ℝ)*(311/100/3) := by
      norm_num [fifth_broadLocal,fifth_broadError,meshSize]
      linarith only [hh,hn']
    apply le_of_mul_le_mul_left _ hn0
    apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (fUpper N)) hn0.le)
    apply (hu a b).trans
    linarith only [mul_le_mul_of_nonneg_right h hy.le]
  · have h : (N:ℝ)*(999/1000/3) ≤ ((b-a:ℕ):ℝ)-edgeLoss*N := by
      norm_num [edgeLoss,meshSize]
      linarith only [hl,hn']
    apply le_of_mul_le_mul_left _ hn0
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (fLower N hn)) hn0.le)
    apply le_trans _ (hd a b (by unfold b; omega))
    linarith only [mul_le_mul_of_nonneg_right h hy.le]

theorem Conjectures.Goldbach.RoughFifthJointExceptions : (by
  classical
  exact
    let Good : ℕ → Prop := fun N =>
      let C := (Finset.range N).filter (fun p => Nat.Prime p ∧ N < 3*p ∧
        3*p < 2*N ∧ 1 < N-p ∧ N < (N-p).minFac^5)
      let S := (C.card : ℝ)
      let P := ((C.filter (fun p => Nat.Prime (N-p))).card : ℝ)
      let J := C.sum (fun p => (ArithmeticFunction.liouville (N-p) : ℝ))
      let U := 2 * (∏' r : Nat.Primes, if 2 < r.1 then
        1 - 1 / ((r.1 : ℝ) - 1)^2 else 1) *
        (∏ r ∈ N.primeFactors.filter (fun r => 2 < r), ((r : ℝ)-1)/((r : ℝ)-2)) *
        (N : ℝ) / (Real.log (N : ℝ))^2 / 3
      0 < S ∧ S ≤ (311/100)*U ∧ (999/1000)*U ≤ P ∧ J ≤ (2/5-1/25)*S
    ∀ θ : ℝ, 1/3 < θ → ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 4 X).filter (fun N => Even N ∧ ¬ Good N)).card : ℝ) ≤
        K * (X : ℝ)^θ) := by
  classical
  intro Good θ hθ
  have h : BlockThin θ Good := by
    apply ((third_regular hθ).both (fifth_broad_blocks hθ)).transfer
    filter_upwards [prepared,eventually_ge_atTop 1000000] with N hp hn he hh
    have hy : 0 < scale N := by linarith only [(hp he).big]
    obtain ⟨hu,hl⟩ := fCounts N hn hy hh.1.1 hh.2
    have hj := fifthJ N (fCandidates N) (fun p h => (mem_filter.mp h).2.2.2.2.1)
    have hsub : (((fCandidates N).filter (fun p => Nat.Prime (N-p))).card:ℝ) ≤ ((fCandidates N).card:ℝ) :=
      Nat.cast_le.mpr (card_le_card (filter_subset _ _))
    have hs : 0 < ((fCandidates N).card:ℝ) := by linarith only [hy,hl,hsub]
    have hj' : (fCandidates N).sum (fun p => (ArithmeticFunction.liouville (N-p) : ℝ)) ≤
        (2/5-1/25)*((fCandidates N).card:ℝ) := by linarith only [hj,hu,hl,hy]
    exact ⟨hs,hu,hl,hj'⟩
  obtain ⟨K,hk,hX⟩ := h.global_bound (by linarith)
  refine ⟨K,hk,?_⟩
  intro X hx
  apply le_trans _ (hX X hx)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro N hN
  simp only [failures, mem_filter, mem_range, mem_Icc] at hN ⊢
  exact ⟨Nat.lt_succ_of_le hN.1.2,hN.2⟩
