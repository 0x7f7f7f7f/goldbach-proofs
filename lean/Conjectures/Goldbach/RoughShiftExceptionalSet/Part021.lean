import Conjectures.Goldbach.RoughShiftExceptionalSet.Part018
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part003
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part010
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part020

/-! 先对与目标无关的全部奇素数筛。模型主项出现互素条件时，才删去目标的素因子。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter WangSieve Dyadic2k.RI
open scoped Classical
noncomputable section

def exclude (P : Finset ℕ) (n : ℕ) := P.filter (fun p => ¬p ∣ n)

theorem reduced_support {P : Finset ℕ} (hP : PrimeSet P) (n d : ℕ) :
    d ∈ (den (exclude P n)).divisors ↔ d ∈ (den P).divisors ∧ n.Coprime d := by
  have hsub : exclude P n ⊆ P := filter_subset _ _
  have hp := hP.mono hsub
  have hc : n.Coprime (den (exclude P n)) := Nat.coprime_prod_right_iff.mpr fun p h =>
    ((hp p h).coprime_iff_not_dvd.mpr (mem_filter.mp h).2).symm
  constructor
  · intro h
    have hd := (Nat.mem_divisors.mp h).1
    exact ⟨Nat.mem_divisors.mpr ⟨hd.trans (den_dvd hsub),hP.pos.ne'⟩,hc.of_dvd_right hd⟩
  rintro ⟨h,hn⟩
  have hd := (Nat.mem_divisors.mp h).1
  have he : d.primeFactors ⊆ P := by
    rw [← hP.factors]
    exact Nat.primeFactors_mono hd hP.pos.ne'
  have hs : d.primeFactors ⊆ exclude P n := by
    intro p hp
    refine mem_filter.mpr ⟨he hp,?_⟩
    exact (hP p (he hp)).coprime_iff_not_dvd.mp
      (hn.of_dvd_right (Nat.dvd_of_mem_primeFactors hp)).symm
  have hv : den d.primeFactors = d :=
    Nat.prod_primeFactors_of_squarefree (hP.squarefree.squarefree_of_dvd hd)
  exact Nat.mem_divisors.mpr ⟨hv ▸ den_dvd hs,hp.pos.ne'⟩

theorem reduced_value {P : Finset ℕ} (hP : PrimeSet P) (D n d : ℕ) :
    mainRosser (exclude P n) D true d =
      if n.Coprime d then mainRosser P D true d else 0 := by
  have he : rosserPermitted (exclude P n) D true d ↔
      n.Coprime d ∧ rosserPermitted P D true d := by
    simp only [rosserPermitted, ← show ∀ S, den S = ∏ p ∈ S, p from fun _ => rfl,
      reduced_support hP]
    tauto
  rw [rosser_signed_indicator,rosser_signed_indicator P]
  by_cases h : n.Coprime d
  · rw [ite_eq_left h]
    simp only [he.trans (and_iff_right h)]
  · rw [ite_eq_right h,ite_eq_right (fun hp => h (he.mp hp).1)]

theorem reduced_main {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ Odd p) (D n : ℕ) :
    rowMain D n (mainRosser P D true) =
      oddTotientMass D (rosserArithmeticWeight (exclude P n) D true) := by
  have hp : PrimeSet P := fun _ h => (hP _ h).1
  let Q := exclude P n
  have hq : ∀ p ∈ Q, p.Prime ∧ Odd p := fun _ h => hP _ (mem_filter.mp h).1
  let w := rosserArithmeticWeight Q D true
  calc
    _ = ∑ d ∈ Icc 1 D, w d / (d.totient:ℝ) := by
      apply sum_congr rfl
      intro d _
      change mainRosser P D true d * _ = mainRosser (exclude P n) D true d / _
      rw [reduced_value hp]
      split <;> simp [div_eq_mul_inv]
    _ = _ := by
      symm
      apply sum_subset (filter_subset _ _)
      intro d hd h
      have hw : w d = 0 := by
        by_contra hh
        exact h (mem_filter.mpr ⟨hd,(rosserArithmeticWeight_support Q D true hq hh).2.1⟩)
      rw [hw,zero_div]

theorem row_divisor {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ Odd p) (D : ℕ)
    {m : ℕ} (hm : 0 < m) :
    rowValue D (mainRosser P D true) m = divisorSum (mainRosser P D true) m := by
  apply sum_subset
  · exact fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hm.ne'⟩
  intro d hd h
  by_contra hne
  have hh := rosserArithmeticWeight_support P D true hP (n := d) hne
  exact h (mem_filter.mpr ⟨mem_Icc.mpr
    ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hm,hh.2.2.1.le⟩,
      Nat.dvd_of_mem_divisors hd⟩)

end
end ExceptionalSetResearch.RoughShift

/-! 筛集只取决于分块左端。在段内全部目标上给出非负性及粗数上的覆盖。 -/

namespace ExceptionalSetResearch.RoughShift
open Finset Filter Real WangSieve Dyadic2k.RI
open scoped Classical
noncomputable section

def broadPrimes (X : ℕ) := (range (⌊(X:ℝ)^(alpha-slack)⌋₊+1)).filter
  (fun p : ℕ => p.Prime ∧ Odd p)

def broadWeight (X : ℕ) := mainRosser (broadPrimes X) (broadD X) true

theorem broad_mem {X p : ℕ} :
    p ∈ broadPrimes X ↔ p.Prime ∧ Odd p ∧ (p:ℝ) ≤ (X:ℝ)^(alpha-slack) := by
  simp only [broadPrimes,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff
    (by positivity : 0 ≤ (X:ℝ)^(alpha-slack))]
  tauto

theorem broad_odd (X : ℕ) : ∀ p ∈ broadPrimes X, p.Prime ∧ Odd p :=
  fun _ hp => ⟨(broad_mem.mp hp).1,(broad_mem.mp hp).2.1⟩

theorem broad_gt {X n p : ℕ} (hp : p ∈ exclude (broadPrimes X) n) :
    p.Prime ∧ 2 < p := by
  obtain ⟨h,o⟩ := broad_odd X _ (mem_filter.mp hp).1
  have hne : p ≠ 2 := by rintro rfl; norm_num [Nat.odd_iff] at o
  exact ⟨h,lt_of_le_of_ne h.two_le hne.symm⟩

theorem broad_weight_abs (X d : ℕ) : |broadWeight X d| ≤ 1 :=
  rosserArithmeticWeight_abs_le_one (broadPrimes X) (broadD X) true d

theorem broad_cut :
    ∀ᶠ X : ℕ in atTop, ∀ p ∈ broadPrimes X,
      p < ⌈(broadD X : ℝ)^(1/broadParam)⌉₊ ∧ p < broadD X := by
  have hh := cut_level (by norm_num [alpha,slack]) (by norm_num [broadParam]) broadLevel_lt
  filter_upwards [hh,eventually_ge_atTop 1] with X hc hx p hp
  have h : (p:ℝ) < (broadD X:ℝ)^(1/broadParam) := (broad_mem.mp hp).2.2.trans_lt hc
  have hD : (1:ℝ) ≤ broadD X := by exact_mod_cast (broad_level hx).1
  have ht := Real.rpow_le_rpow_of_exponent_le hD (show 1/broadParam ≤ 1 by norm_num [broadParam])
  rw [Real.rpow_one] at ht
  exact ⟨Nat.lt_ceil.mpr h, Nat.cast_lt.mp (h.trans_le ht)⟩

theorem broad_subset :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, n ≤ 2*X →
      primeSet broadZ n ⊆ exclude (broadPrimes X) n := by
  have hh := (tendsto_rpow_atTop (show 0 < slack by norm_num [slack])).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hh.eventually_ge_atTop 2,eventually_ge_atTop 1] with X hc hx n hn p hp
  change 2 ≤ (X:ℝ)^slack at hc
  obtain ⟨h₁,h₂,h₃,h₄⟩ := primeSet_mem.mp hp
  refine mem_filter.mpr ⟨broad_mem.mpr ⟨h₁,h₂,h₄.trans ?_⟩,h₃⟩
  have hxp : 0 < (X:ℝ) := by exact_mod_cast hx
  calc
    _ ≤ ((2:ℝ)*X)^broadZ :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) broadZ_pos.le
    _ = (2:ℝ)^broadZ * (X:ℝ)^broadZ := Real.mul_rpow (by norm_num) hxp.le
    _ ≤ (X:ℝ)^slack * (X:ℝ)^broadZ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_trans _ hc
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
        (show broadZ ≤ 1 by norm_num [broadZ,alpha,slack])
    _ = _ := by rw [← Real.rpow_add hxp,show slack+broadZ=alpha-slack by unfold broadZ; ring]

structure BroadCover (X n : ℕ) : Prop where
  nonneg : ∀ m : ℕ, 0 < m → 0 ≤ rowValue (broadD X) (broadWeight X) m
  one_le : ∀ m ∈ rough n, 1 ≤ rowValue (broadD X) (broadWeight X) m

theorem broad_cover : ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, X ≤ n → BroadCover X n := by
  filter_upwards [broad_cut,(floor_power_tendsto broadExponent_pos).eventually_gt_atTop 1,
    eventually_gt_atTop 1] with X hc hd hx n hn
  have h (m : ℕ) (hm : 0 < m) :
      sieveSetIndicator (broadPrimes X) m ≤ rowValue (broadD X) (broadWeight X) m := by
    unfold broadWeight
    rw [row_divisor (broad_odd X) _ hm]
    exact (rosser_divisor_sum_sandwich _ _ hm.ne' (fun p hp => (broad_odd X p hp).1)
      (fun p hp => (hc p hp).2) hd).2
  constructor
  · intro m hm
    apply le_trans _ (h m hm)
    unfold sieveSetIndicator
    split <;> norm_num
  intro m hm
  have hm₀ := (rough_range hm).1
  apply le_trans _ (h m (by omega))
  refine le_of_eq (Eq.symm (ite_eq_left ?_))
  intro p hp hdvd
  have hf := (mem_filter.mp hm).2 p (Nat.mem_primeFactors.mpr
    ⟨(broad_odd X _ hp).1,hdvd,by omega⟩)
  have hr := Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hx : (1:ℝ) < X)
    (show alpha-slack < alpha by norm_num [slack])
  exact ((broad_mem.mp hp).2.2.trans_lt (hr.trans_le
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by norm_num [alpha])))).not_ge hf

end
end ExceptionalSetResearch.RoughShift

/-! 在整个分块同时控制模型主项。乘积比较沿用 Wang2.Reverse.MertensGrid 的方法。 -/

namespace ExceptionalSetResearch.RoughShift
open Real Filter Finset WangSieve Dyadic2k.RI
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable section

theorem broad_product_le {P Q : Finset ℕ} (hP : ∀ p ∈ P, 2 < p) (hQ : Q ⊆ P) :
    rosserDensityProduct P ≤ rosserDensityProduct Q := by
  unfold rosserDensityProduct
  rw [← prod_sdiff hQ]
  refine mul_le_of_le_one_left (prod_nonneg fun p hp =>
    sub_nonneg.mpr (phiWeight_bounds (hP p (hQ hp))).2) ?_
  exact prod_le_one₀ (fun p hp => sub_nonneg.mpr
      (phiWeight_bounds (hP p (mem_sdiff.mp hp).1)).2)
    (fun p hp => sub_le_self _ (phiWeight_bounds (hP p (mem_sdiff.mp hp).1)).1)

theorem broad_main (ht : 0 < twins) :
    ∀ᶠ X : ℕ in atTop, ∀ n ∈ Icc X (2*X),
      log n * rowMain (broadD X) n (broadWeight X) ≤ broadRate * singular n := by
  obtain ⟨e,he,hm⟩ := broad_margin
  have hbound := broad_upper_density (show 3/2 ≤ broadParam by norm_num [broadParam]) he
  have hprod := densityRatio_bounds broadZ_pos (by norm_num [broadZ,alpha,slack]) he
  obtain ⟨N,hN⟩ := eventually_atTop.mp hprod
  filter_upwards [(floor_power_tendsto broadExponent_pos).eventually hbound,broad_subset,broad_cut,
    eventually_ge_atTop N,eventually_ge_atTop 1] with X hr hs hc hx hx₁ n hn
  obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
  let P := exclude (broadPrimes X) n
  have hsing : 0 < WangSieve.sing n := by
    have h := singular_pos ht n
    rw [stage_sing] at h
    linarith
  have hlog := log_nonneg (by exact_mod_cast hx₁.trans hn₁ : (1:ℝ) ≤ n)
  have hupper : 0 ≤ broadEnvelope e := add_nonneg broad_factor_pos.le he.le
  have h₀ : rowMain (broadD X) n (broadWeight X) ≤
      rosserDensityProduct P * broadEnvelope e := by
    rw [broadWeight,reduced_main (broad_odd X)]
    exact hr P (fun _ hp => broad_gt hp) (fun _ hp => (hc _ (mem_filter.mp hp).1).1)
  have h₁ := broad_product_le (fun p hp => (broad_gt (n := n) (X := X) (p := p) hp).2) (hs n hn₂)
  have h₂ : log n * rosserDensityProduct (primeSet broadZ n) ≤
      (densityLimit broadZ + e) * WangSieve.sing n :=
    (div_le_iff₀ hsing).mp (hN n (hx.trans hn₁)).2
  calc
    _ ≤ log n * (rosserDensityProduct (primeSet broadZ n) * broadEnvelope e) :=
      mul_le_mul_of_nonneg_left (h₀.trans (mul_le_mul_of_nonneg_right h₁ hupper)) hlog
    _ = log n * rosserDensityProduct (primeSet broadZ n) * broadEnvelope e := (mul_assoc ..).symm
    _ ≤ (densityLimit broadZ + e) * WangSieve.sing n * broadEnvelope e :=
      mul_le_mul_of_nonneg_right h₂ hupper
    _ = (densityLimit broadZ + e) * broadEnvelope e * WangSieve.sing n := by ring
    _ ≤ 2 * broadRate * WangSieve.sing n := mul_le_mul_of_nonneg_right hm hsing.le
    _ = _ := by rw [stage_sing]; ring

end
end ExceptionalSetResearch.RoughShift
