import Conjectures.Goldbach.RoughShiftUniformCost.Part024
import Conjectures.Goldbach.RoughShiftUniformCost.Part008
import Conjectures.Goldbach.RoughShiftUniformCost.Part018
import Conjectures.Goldbach.RoughShiftUniformCost.Part011

/-! 二阶矩估计的统一形式。 -/

namespace UniformCostResearch.RoughShift
open Filter Real Finset
noncomputable section

def excSize (X : ℕ) := sqrt X * ell X ^ 3

def MomentInput : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ U : ℕ, U ≤ X →
    ∑ N ∈ range (X+1), discrepancy (depth X) N U ^ 2 ≤ K * excSize X * (X:ℝ)^2

end
end UniformCostResearch.RoughShift

/-! 固定数量的网格前缀同时有效。网格间距与 X 成比例，网格点总数独立于 X。 -/

namespace UniformCostResearch.RoughShift
open Filter Real Finset
noncomputable section

def meshSize : ℕ := 1000000000000
def meshStep (X : ℕ) := X/meshSize+1
def nodes (X : ℕ) : Finset ℕ :=
  ((range (meshSize+1)).image (fun i => i*meshStep X)).filter (fun U => U ≤ X)

def aligned (X k : ℕ) := k/meshStep X * meshStep X

def Regular (X N : ℕ) (ε : ℝ) : Prop :=
  ∀ U ∈ nodes X, |discrepancy (depth X) N U| ≤ ε * X

def offGrid (X : ℕ) (ε : ℝ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter fun N => ¬ Regular X N ε

theorem nodes_card (X : ℕ) : (nodes X).card ≤ meshSize+1 :=
  (card_filter_le _ _).trans (card_image_le.trans (card_range _).le)

theorem aligned_bounds (X k : ℕ) :
    aligned X k ≤ k ∧ k < aligned X k + meshStep X := by
  have hs : 0 < meshStep X := Nat.succ_pos _
  refine ⟨Nat.div_mul_le_self _ _,?_⟩
  have ht := Nat.mod_lt k hs
  have he := Nat.div_add_mod k (meshStep X)
  unfold aligned
  rw [Nat.mul_comm]
  omega

theorem aligned_mem {X k : ℕ} (hk : k ≤ X) : aligned X k ∈ nodes X := by
  have ht : X < meshSize * meshStep X := by
    have h : 0 < meshSize := by decide
    rw [meshStep,mul_add,mul_one]
    have h₁ := Nat.mod_lt X h
    have h₂ := Nat.mod_add_div X meshSize
    omega
  have h : k/meshStep X < meshSize :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (hk.trans_lt ht)
  exact mem_filter.mpr ⟨mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_lt h),rfl⟩,
    (aligned_bounds _ _).1.trans hk⟩

theorem step_small {X N : ℕ} (hn : meshSize ≤ N) (h : Shell X N) :
    (meshSize:ℝ) * meshStep X ≤ 3 * N := by
  have h₁ := Nat.div_mul_le_self X meshSize
  have h₂ := h.1
  exact_mod_cast (show meshSize * meshStep X ≤ 3*N by
    rw [meshStep,mul_add,mul_one,mul_comm meshSize (X/meshSize)]
    omega)

theorem grid_fails {X N : ℕ} {ε : ℝ} (he : 0 < ε) (h : N ∈ offGrid X ε) :
    (ε*X)^2 ≤ ∑ U ∈ nodes X, discrepancy (depth X) N U ^ 2 := by
  classical
  have hn := (mem_filter.mp h).2
  unfold Regular at hn
  push Not at hn
  obtain ⟨U,hu,h₁⟩ := hn
  apply le_trans (b := discrepancy (depth X) N U ^ 2)
  · simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) h₁.le 2
  exact single_le_sum (f := fun U => discrepancy (depth X) N U ^ 2) (fun _ _ => sq_nonneg _) hu

theorem grid_bound (hm : MomentInput) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ((offGrid X ε).card:ℝ) ≤ K * excSize X := by
  classical
  obtain ⟨C,hc,h⟩ := hm
  refine ⟨((meshSize:ℝ)+1)*C/ε^2,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with X hh hx
  have hb : offGrid X ε ⊆ range (X+1) := filter_subset _ _
  have h₁ := sum_le_sum (fun N hn => grid_fails he (X := X) (N := N) hn)
  rw [sum_const,nsmul_eq_mul,sum_comm] at h₁
  have h₂ : ∀ U ∈ nodes X, ∑ N ∈ offGrid X ε, discrepancy (depth X) N U ^ 2 ≤
      C * excSize X * (X:ℝ)^2 := fun U hu =>
    (sum_le_sum_of_subset_of_nonneg hb (fun _ _ _ => sq_nonneg _)).trans
      (hh U (mem_filter.mp hu).2)
  have h₃ := h₁.trans (sum_le_sum h₂)
  rw [sum_const,nsmul_eq_mul] at h₃
  have hn : ((nodes X).card:ℝ) ≤ (meshSize:ℝ)+1 := by exact_mod_cast nodes_card X
  have hs : 0 ≤ excSize X := mul_nonneg (sqrt_nonneg _)
    (pow_nonneg (zero_le_one.trans (ell_one hx)) _)
  apply le_of_mul_le_mul_right _ (show 0 < (ε*X)^2 by positivity)
  apply (h₃.trans (mul_le_mul_of_nonneg_right hn (by positivity))).trans_eq
  field_simp

end
end UniformCostResearch.RoughShift

/-! 同一个良好网格上的两个前缀相减。这样只需要截断奇异级数的下界。 -/

namespace UniformCostResearch.RoughShift
open Finset Filter Real
noncomputable section

def tolerance := twins / (meshSize:ℝ)

def GridControl (X N : ℕ) : Prop :=
  ∀ U ∈ nodes X, ∀ V ∈ nodes X, V ≤ U → U ≤ N →
    (((U-V:ℕ):ℝ) * singular N - 5*tolerance*X) ≤ primePrefix N U - primePrefix N V

theorem mesh_pos : (0:ℝ) < meshSize := by norm_num [meshSize]

theorem tolerance_pos (ht : 0 < twins) : 0 < tolerance := div_pos ht mesh_pos

theorem shell_lift {P : ℕ → Prop} (hp : ∀ᶠ N : ℕ in atTop, P N) :
    ∀ᶠ X : ℕ in atTop, ∀ N : ℕ, Shell X N → P N := by
  obtain ⟨M,h⟩ := eventually_atTop.mp hp
  filter_upwards [eventually_ge_atTop (2*M)] with X hx
  intro N hn
  exact h N (by have := hn.1; omega)

theorem control_eventually (ht : 0 < twins) (hm : Multipliable twinAt) (hs : SeriesInput)
    (hr : RatioInput) {c : ℝ} (hc : 0 < c) (hp : ProgressionInput c) :
    ∀ᶠ X : ℕ in atTop, ∀ N : ℕ, Shell X N → Even N → Regular X N tolerance → GridControl X N := by
  have he := tolerance_pos ht
  obtain ⟨K,hk,hk'⟩ := powers_bound
  filter_upwards [series_lower hm hs tolerance he,cost_vanishes hr hc hk he,
    root4_tendsto.eventually (eventually_ge_atTop 2),
    shell_lift (eventually_ge_atTop 2)] with X h₁ h₂ h₃ h₄
  intro N hn heven hg
  have hlow := h₁ N hn heven
  have hnear : ∀ U ∈ nodes X, U ≤ N →
      |primePrefix N U - (U:ℝ) * partialSeries N (depth X)| ≤ 2*tolerance*X := by
    intro U hu hu'
    have h := prime_error hc hp hk hk' (h₄ N hn) hn.2 hu' (depth_le h₃ hn)
    linarith only [h,hg U hu,h₂]
  intro U hu V hv hvu hun
  have hlen : ((U-V:ℕ):ℝ) ≤ X := Nat.cast_le.mpr (by have := hn.2; omega)
  have h₅ := mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α := ℝ) (U-V))
  rw [Nat.cast_sub hvu] at h₅ hlen ⊢
  linarith only [(abs_le.mp (hnear U hu hun)).1,(abs_le.mp (hnear V hv (hvu.trans hun))).2,
    h₅,mul_le_mul_of_nonneg_right hlen he.le]

def lowCut (N : ℕ) := ⌊(N:ℝ)^alpha⌋₊

theorem lowCut_small : ∀ᶠ N : ℕ in atTop, (meshSize:ℝ) * lowCut N ≤ N := by
  have h := eventually_pow_log (a := 1-alpha) (by norm_num [alpha]) mesh_pos zero_lt_one 0
  filter_upwards [h] with N hn
  rw [sub_sub_cancel,pow_zero,mul_one,one_mul] at hn
  exact (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^alpha))
    mesh_pos.le).trans hn

theorem nodes_inside {X N a b : ℕ} (hn : N ≤ X) (hb : b ≤ N)
    (ha : a + lowCut N + 2*meshStep X < b) :
    ∃ U ∈ nodes X, ∃ V ∈ nodes X, a ≤ V ∧ (N:ℝ)^alpha ≤ V ∧ V ≤ U ∧ U < b ∧
      b-a ≤ U-V + lowCut N + 2*meshStep X := by
  let k := a + lowCut N + meshStep X
  obtain ⟨hu,hu'⟩ := aligned_bounds X (b-1)
  obtain ⟨hv,hv'⟩ := aligned_bounds X k
  have hk : k ≤ X := by unfold k; omega
  have h₁ : lowCut N + 1 ≤ aligned X k := by unfold k at hv' ⊢; omega
  have h₂ : (N:ℝ)^alpha ≤ (aligned X k:ℝ) := by
    apply (Nat.lt_floor_add_one _).le.trans
    exact_mod_cast h₁
  exact ⟨_,aligned_mem (by omega : b-1 ≤ X),_,aligned_mem hk,by unfold k at hv' ⊢; omega,
    h₂,by unfold k at hv ⊢; omega,by omega,by unfold k at hv ⊢; omega⟩

end
end UniformCostResearch.RoughShift

/-! 只在粗数筛限以上计算真素数对。所有区间是左闭右开。 -/

namespace UniformCostResearch.RoughShift
open Finset Real
open ArithmeticFunction (vonMangoldt_nonneg)
noncomputable section

def pairSlice (N a b : ℕ) := (slice (reflected N) a b).filter Nat.Prime

theorem split_slice (N a b : ℕ) :
    (slice (bad N) a b).card + (pairSlice N a b).card =
      (slice (reflected N) a b).card := by
  have h : slice (bad N) a b = (slice (reflected N) a b).filter (fun k => ¬ k.Prime) := by
    ext k
    simp only [slice,bad,reflected,mem_filter]
    tauto
  rw [h,add_comm,pairSlice]
  exact card_filter_add_card_filter_not _

theorem pair_inside {N a b U V k : ℕ} (hb : b ≤ N) (ha : a ≤ V)
    (hz : (N:ℝ)^alpha ≤ V) (hu : U < b)
    (hk : k ∈ range (U+1) \ range (V+1)) (h : k.Prime ∧ (N-k).Prime) :
    k ∈ pairSlice N a b := by
  classical
  simp only [mem_sdiff,mem_range] at hk
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨?_,h.2⟩,by omega,by omega⟩,h.1⟩
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨h.1.two_le,by omega⟩,?_⟩
  intro p hp
  have heq : p = k := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp)
    h.1).mp (Nat.dvd_of_mem_primeFactors hp)
  rw [heq]
  exact hz.trans (Nat.cast_le.mpr (by omega))

theorem prefix_slice {N a b U V : ℕ} (hn : 1 ≤ N) (hb : b ≤ N) (ha : a ≤ V)
    (hz : (N:ℝ)^alpha ≤ V) (hvu : V ≤ U) (hu : U < b) :
    primePrefix N U - primePrefix N V ≤ ((pairSlice N a b).card:ℝ) * (log N)^2 := by
  let D := range (U+1) \ range (V+1)
  let S := D.filter fun k => k.Prime ∧ (N-k).Prime
  have hsub : S ⊆ pairSlice N a b := by
    intro k hk
    obtain ⟨hk,hp⟩ := mem_filter.mp hk
    exact pair_inside hb ha hz hu hk hp
  have he : ∑ k ∈ S, primePay N k = ∑ k ∈ D, primePay N k := by
    refine sum_subset (filter_subset _ _) ?_
    intro k hk hk'
    have h : ¬ (k.Prime ∧ (N-k).Prime) := fun hp => hk' (mem_filter.mpr ⟨hk,hp⟩)
    simp only [primePay,ite_eq_right h]
  have hr : range (V+1) ⊆ range (U+1) := range_mono (Nat.succ_le_succ hvu)
  rw [primePrefix,primePrefix,← sum_sdiff_eq_sub hr,← he]
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => (pay_bounds N k).1)).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro k hk
  have hk' := (mem_filter.mp (mem_filter.mp hk).1).2.2
  apply (pay_bounds N k).2.trans
  rw [pow_two]
  exact mul_le_mul (lambda_log hn (by omega)) (lambda_log hn (Nat.sub_le _ _))
    vonMangoldt_nonneg (log_nonneg (by exact_mod_cast hn : 1 ≤ (N:ℝ)))

end
end UniformCostResearch.RoughShift

/-! 良好网格给出所有区间内的真素数对下界。损失不随区间的位置而变。 -/

namespace UniformCostResearch.RoughShift
open Filter Finset Real
noncomputable section

def edgeLoss : ℝ := 12 / meshSize

def DensePairs (N : ℕ) : Prop :=
  ∀ a b : ℕ, b ≤ N →
    (((b-a:ℕ):ℝ) - edgeLoss*N) * scale N ≤ (N:ℝ) * (pairSlice N a b).card

theorem buffer_small {X N : ℕ} (hn : meshSize ≤ N) (hx : Shell X N)
    (hc : (meshSize:ℝ) * lowCut N ≤ N) :
    ((lowCut N:ℝ) + 2*meshStep X) ≤ 7/meshSize*N := by
  apply le_of_mul_le_mul_left _ mesh_pos
  rw [← mul_assoc (meshSize:ℝ) (7/meshSize),mul_div_cancel₀ _ mesh_pos.ne']
  linarith only [hc,step_small hn hx]

theorem tolerance_small {X N : ℕ} (ht : 0 < twins) (hx : Shell X N) :
    5 * tolerance * X ≤ 5/meshSize*N*singular N := by
  have h : (X:ℝ) ≤ 2*N := by exact_mod_cast (show X ≤ 2*N by have := hx.1; omega)
  have h₁ := mul_le_mul_of_nonneg_left h ht.le
  have h₂ := mul_le_mul_of_nonneg_left (singular_ge ht N) (Nat.cast_nonneg N)
  unfold tolerance
  have hp := mesh_pos
  field_simp
  linarith only [h₁,h₂]

theorem weighted_slice_lower {X N a b : ℕ} (ht : 0 < twins)
    (hn : meshSize ≤ N) (hx : Shell X N) (hc : (meshSize:ℝ) * lowCut N ≤ N)
    (hg : GridControl X N) (hb : b ≤ N) :
    (((b-a:ℕ):ℝ) - edgeLoss*N) * singular N ≤
      ((pairSlice N a b).card:ℝ) * (log N)^2 := by
  have hbuf := buffer_small hn hx hc
  have hs := singular_pos ht N
  have hn₁ : 1 ≤ N := (show 1 ≤ meshSize by decide).trans hn
  by_cases h : a + lowCut N + 2*meshStep X < b
  · obtain ⟨U,hu,V,hv,ha,hz,hvu,hu',hp⟩ := nodes_inside hx.2 hb h
    have h₁ := (hg U hu V hv hvu (hu'.le.trans hb)).trans
      (prefix_slice hn₁ hb ha hz hvu hu')
    have h₂ : ((b-a:ℕ):ℝ) ≤ ((U-V:ℕ):ℝ) + lowCut N + 2*meshStep X := by exact_mod_cast hp
    have h₃ : ((b-a:ℕ):ℝ) - edgeLoss*N ≤ ((U-V:ℕ):ℝ) - 5/meshSize*N := by
      rw [show edgeLoss = 7/(meshSize:ℝ)+5/meshSize by unfold edgeLoss; ring]
      linarith only [h₂,hbuf]
    linarith only [h₁,tolerance_small ht hx,mul_le_mul_of_nonneg_right h₃ hs.le]
  · have h₁ : ((b-a:ℕ):ℝ) ≤ (lowCut N:ℝ)+2*meshStep X := by
      exact_mod_cast (show b-a ≤ lowCut N + 2*meshStep X by omega)
    have h₂ : ((b-a:ℕ):ℝ) ≤ edgeLoss*N := (h₁.trans hbuf).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) mesh_pos.le)
        (Nat.cast_nonneg N))
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h₂) hs.le).trans (by positivity)

theorem dense_of_grid {X N : ℕ} (ht : 0 < twins) (hn : meshSize ≤ N) (hx : Shell X N)
    (hc : (meshSize:ℝ) * lowCut N ≤ N) (hg : GridControl X N) : DensePairs N := by
  have hn₂ : 2 ≤ N := (show 2 ≤ meshSize by decide).trans hn
  have hl := log_pos (by exact_mod_cast hn₂ : 1 < (N:ℝ))
  intro a b hb
  have h := weighted_slice_lower (a := a) ht hn hx hc hg hb
  rw [scale_eq,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (log N)^2)]
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg N)]

end
end UniformCostResearch.RoughShift

/-! 恢复中心区间中整除 N 的素数。保留一小段尾部，单独估计二次费用。 -/

namespace UniformCostResearch.RoughShift
open Finset
noncomputable section

def trimEnd (N : ℕ) := N - N/100000

def trim (N : ℕ) (B : Finset ℕ) := slice B 0 (trimEnd N)

def tailRate : ℝ := 41/1000000

def trimError : ℝ := 1/10000000000

structure HighLocal (N : ℕ) : Prop extends LocalBound N where
  big : 10000000000000000 ≤ scale N
  central : ∀ B ⊆ center N, UpperOn N B localRate allowance

theorem trim_sub {N : ℕ} {B : Finset ℕ} : trim N B ⊆ B := filter_subset _ _

theorem trim_slice (N a b : ℕ) (B : Finset ℕ) :
    slice (trim N B) a b = slice B a (min b (trimEnd N)) := by
  ext m
  simp only [trim,slice,mem_filter,lt_min_iff]
  exact ⟨fun h => ⟨h.1.1,h.2.1,h.2.2,h.1.2.2⟩,
    fun h => ⟨⟨h.1,Nat.zero_le _,h.2.2.2⟩,h.2.1,h.2.2.1⟩⟩

theorem large_divisors {N : ℕ} {D : Finset ℕ} (hd : D ⊆ reflected N)
    (hs : ∀ m ∈ D, m < trimEnd N) (hc : ∀ m ∈ D, m ∉ center N) :
    D.card ≤ 100000 := by
  have aux (m : ℕ) (hm : m ∈ D) : N-m ∣ N ∧ N/(N-m) < 100000 ∧ m < N := by
    have hh := hs m hm
    unfold trimEnd at hh
    have hp := (mem_filter.mp (hd hm)).2
    have hv : N < 100000*(N-m) := by omega
    have hu : ¬ N.Coprime (N-m) := fun h => hc m hm (mem_filter.mpr ⟨hd hm,hv,h⟩)
    have hm' : N-m ∣ N := by
      by_contra h
      exact hu (hp.coprime_iff_not_dvd.mpr h).symm
    exact ⟨hm',(Nat.div_lt_iff_lt_mul hp.pos).mpr hv,by omega⟩
  rw [← card_range 100000]
  refine card_le_card_of_injOn (fun m => N/(N-m)) (fun m hm =>
    mem_range.mpr (aux _ hm).2.1) ?_
  intro a ha b hb he
  have h₁ := aux a ha
  have h₂ := aux b hb
  have hh := Nat.mul_div_cancel' h₁.1
  have hz : 0 < N/(N-a) := Nat.div_pos (Nat.sub_le ..) (by omega)
  have h : N-a = N-b := by
    apply Nat.eq_of_mul_eq_mul_right hz
    change N/(N-a) = N/(N-b) at he
    exact hh.trans (by rw [he,Nat.mul_div_cancel' h₂.1])
  omega

theorem HighLocal.raw {N a b : ℕ} (h : HighLocal N) (hb : b ≤ trimEnd N) :
    (N:ℝ) * (slice (reflected N) a b).card ≤
      (localRate * ((b-a:ℕ):ℝ) + 2*allowance*N) * scale N := by
  let E := slice (reflected N) a b \ center N
  have hh : E.card ≤ 100000 := large_divisors
    (fun _ hm => (mem_filter.mp (mem_sdiff.mp hm).1).1)
    (fun _ hm => ((mem_filter.mp (mem_sdiff.mp hm).1).2.2).trans_le hb)
    (fun _ hm => (mem_sdiff.mp hm).2)
  have hi : slice (reflected N) a b ⊆ slice (center N) a b ∪ E := by
    intro m hm
    by_cases hc : m ∈ center N
    · exact mem_union_left _ (mem_filter.mpr ⟨hc,(mem_filter.mp hm).2⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hm,hc⟩)
  have hm : ((slice (reflected N) a b).card:ℝ) ≤ (slice (center N) a b).card + 100000 := by
    exact_mod_cast (card_le_card hi).trans
      ((card_union_le ..).trans (Nat.add_le_add_left hh _))
  have hc : 100000 ≤ allowance*scale N := by
    norm_num [allowance]
    linarith only [h.big]
  have hn := Nat.cast_nonneg (α := ℝ) N
  linarith only [h.central _ (Subset.refl _) a b,mul_le_mul_of_nonneg_left hm hn,
    mul_le_mul_of_nonneg_left hc hn]

theorem HighLocal.trimmed {N : ℕ} (h : HighLocal N) {B : Finset ℕ} (hb : B ⊆ reflected N) :
    UpperOn N (trim N B) localRate trimError := by
  intro a b
  rw [trim_slice]
  have hi : slice B a (min b (trimEnd N)) ⊆ slice (reflected N) a (min b (trimEnd N)) :=
    fun _ hm => mem_filter.mpr ⟨hb (mem_filter.mp hm).1,(mem_filter.mp hm).2⟩
  have hg := h.raw (a := a) (min_le_right b (trimEnd N))
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hi))
    (Nat.cast_nonneg (α := ℝ) N)).trans
  apply hg.trans
  refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (by linarith only [h.big])
  · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (by norm_num [localRate])
  · exact mul_le_mul_of_nonneg_right (by norm_num [allowance,trimError]) (Nat.cast_nonneg _)

theorem HighLocal.trimmed_dense {N : ℕ} (h : HighLocal N) (hd : DensePairs N) :
    UpperOn N (trim N (bad N)) (localRate-1) trimError := by
  intro a b
  rw [trim_slice]
  have hy : 0 ≤ scale N := by linarith only [h.big]
  have hh := h.raw (a := a) (min_le_right b (trimEnd N))
  rw [← split_slice,Nat.cast_add] at hh
  have hv := hd a (min b (trimEnd N)) ((min_le_right ..).trans (Nat.sub_le ..))
  have ht : ((min b (trimEnd N)-a:ℕ):ℝ) ≤ ((b-a:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
  have hp : 2*allowance+edgeLoss ≤ trimError := by
    norm_num [edgeLoss,meshSize,allowance,trimError]
  have hk : 0 ≤ localRate - 1 := by norm_num [localRate]
  linarith only [hv,hh,mul_le_mul_of_nonneg_right hp (mul_nonneg (Nat.cast_nonneg N) hy),
    mul_le_mul_of_nonneg_right ht (mul_nonneg hk hy)]

theorem HighLocal.tail {N : ℕ} (h : HighLocal N) {B : Finset ℕ} (hb : B ⊆ reflected N) :
    ((B \ trim N B).card:ℝ) ≤ tailRate * scale N := by
  have hi : B \ trim N B ⊆ slice B (trimEnd N) N := by
    intro m hm
    obtain ⟨hm,hh⟩ := mem_sdiff.mp hm
    have hv : trimEnd N ≤ m := le_of_not_gt fun ht =>
      hh (mem_filter.mpr ⟨hm,Nat.zero_le _,ht⟩)
    exact mem_filter.mpr ⟨hm,hv,(rough_range (mem_filter.mp (hb hm)).1).2⟩
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by have := h.large; omega)
  have hg : 100000*((N-trimEnd N:ℕ):ℝ) ≤ N := by
    exact_mod_cast (show 100000*(N-trimEnd N) ≤ N by unfold trimEnd; omega)
  have hc : rawConst*((N-trimEnd N:ℕ):ℝ)+allowance*N ≤ tailRate*N := by
    norm_num [rawConst,allowance,tailRate]
    linarith only [hg,hn]
  apply le_of_mul_le_mul_left _ hn
  apply (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hi)) hn.le).trans
  apply (h.intervals B hb _ _).trans
  rw [← mul_assoc,mul_comm (N:ℝ)]
  exact mul_le_mul_of_nonneg_right hc (by linarith only [h.big])

end
end UniformCostResearch.RoughShift
