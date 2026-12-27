import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.PrimeDistribution
import Conjectures.Goldbach.RoughShiftUniformCost.Part016
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CentralCount
import Conjectures.Goldbach.RoughShiftUniformCost.Part015

/-! 将移动窗口的估计合并到芒戈尔特权。
改写自 Goldbach-Proofs 的 WeakChenLi2026S2SieveLower/PrimeDistribution.lean，
版本 f2c997a61645ec38b09bbebaa1357c0f20103dbd，采用 Apache-2.0。
原文中有关固定区间的步骤改为任意两个随 L 变化的端点，其余估计直接引用。
-/

namespace UniformCostResearch.Moving
open Goldbach.Dyadic2k.HighModulus Finset Filter Wang2 Wang2.Blocks
open Wang2.Pack (Weight Ready assess save keep keep_ne clean clean_apply)
open scoped Classical
noncomputable section

open ArithmeticFunction (vonMangoldt)

variable (bounds : ℕ → ℕ × ℕ) {ι : Type*} {s : Finset ι} {H L k J a : ℕ} {X : ι → Weight} {w : Weight}

lemma clip_empty [R6Large (2^k)] (h : Site k L) (w : Weight)
    (hs : s.card ≤ 6) (ht : ∀ i ∈ s, Pack.Capped (2^k) bottom (X i)) :
    cropProbe bounds (2^k) L w (∏ i ∈ s, X i) = 0 := by
  have he : cropped bounds L (∏ i ∈ s, X i) = 0 := by
    ext n
    change _ = (0:ℝ)
    by_contra hn
    have hm := (crop_mem bounds (cut_mem hn).1).1
    have hu : (s.card:ℝ) ≤ 6 := by exact_mod_cast hs
    have h₁ := ((r6_cst (H:=2^k) (by norm_num : (0:ℝ) ≤ 64) (by norm_num)).power 3).times
      (tiny_prod ht n (cut_mem hn).2)
    have h₂ : 64^3*n ≤ 2^k := by
      exact_mod_cast (h₁.raise (b:=1) (by unfold bottom r6ι;linarith)).le.trans_eq (Real.rpow_one _)
    have := h.low
    omega
  simp [cropProbe,he,action,assess,hbCentered]

structure CropCases (H L a : ℕ) (w : Weight) : Prop where
  middle : ∀ (i : Kind) (V : Weight), Tame H 5 4 V →
      |cropProbe bounds H L w (centralLeaf H L i * V)| ≤ save H a
  paired : ∀ A B V : Weight, R3Increasing A → R3Increasing B →
      Tame H 1 0 A → Tame H 1 0 B → Tame H 5 4 V → Pack.Unit L V →
      ShortRest H V → |cropProbe bounds H L w (big H L A * big H L B * V)| ≤ save H a
  single : ∀ A V : Weight, R3Increasing A → Tame H 5 4 V → Pack.Unit L V →
      Pack.Capped H (125/1000) V → ∀ b c : ℕ, |cropProbe bounds H L w (smooth L b c A * V)| ≤ save H a

lemma crop_cases (hgrh : DirichletGRH) (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L, Site k L → ∀ w : Weight, Ready k L J w →
      CropCases bounds (2^k) L a w := by
  filter_upwards [clip_medium bounds hgrh J a,crop_wide bounds a,crop_single bounds a]
    with k hm hp hs L h w hw
  exact ⟨hm L h w hw,hp L J h w hw,hs L J h w hw⟩

lemma CropCases.placed [R6Large H] (hc : CropCases bounds H L a w) (hl : 1 ≤ Real.log H)
    {F : Weight} (hf : Wide H L F) (hs : s.card ≤ 5)
    (h : ∀ i ∈ s, Leaf H L (X i)) (hm : ∀ i ∈ s, ¬ Mid H L (X i)) :
    |cropProbe bounds H L w (F * ∏ i ∈ s, X i)| ≤ save H a := by
  obtain ⟨A,ha,ht,rfl⟩ := hf
  by_cases hw : ∃ i ∈ s, Wide H L (X i)
  · obtain ⟨i,hi,B,hb,hb',he⟩ := hw
    rw [← mul_prod_erase s X hi,he,← mul_assoc]
    have hh (j) (hj : j ∈ s.erase i) := h j (mem_of_mem_erase hj)
    exact hc.paired _ _ _ ha hb ht hb'
      (tame_five hl ((card_le_card (erase_subset i s)).trans hs) (fun j hj => (hh j hj).tame))
      (unit_prod (fun j hj => (hh j hj).unit))
      (short_rest_of_leaves (by rw [card_erase_of_mem hi]; omega) hh
        (fun j hj => hm j (mem_of_mem_erase hj)))
  have he (i) (hi : i ∈ s) : Pack.Capped H bottom (X i) :=
    ((h i hi).range.resolve_left (hm i hi)).resolve_left (fun ht => hw ⟨i,hi,ht⟩)
  exact hc.single _ _ ha (tame_five hl hs (fun j hj => (h j hj).tame))
    (unit_prod (fun j hj => (h j hj).unit)) (tiny_five hs he) _ _

lemma CropCases.enough [R6Large (2^k)] (hc : CropCases bounds (2^k) L a w) (h : Site k L)
    (hl : 1 ≤ Real.log ((2^k:ℕ):ℝ)) (hs : s.card ≤ 6)
    (he : ∀ i ∈ s, Leaf (2^k) L (X i)) :
    |cropProbe bounds (2^k) L w (∏ i ∈ s, X i)| ≤ save (2^k) a := by
  have hv (i) (hi : i ∈ s) : (s.erase i).card ≤ 5 := by rw [card_erase_of_mem hi];omega
  by_cases hm : ∃ i ∈ s, Mid (2^k) L (X i)
  · obtain ⟨i,hi,j,hj⟩ := hm
    rw [← mul_prod_erase s X hi,hj]
    exact hc.middle _ _ (tame_five hl (hv i hi) (fun x hx => (he x (mem_of_mem_erase hx)).tame))
  push Not at hm
  by_cases hw : ∃ i ∈ s, Wide (2^k) L (X i)
  · obtain ⟨i,hi,hf⟩ := hw
    rw [← mul_prod_erase s X hi]
    exact hc.placed bounds hl hf (hv i hi) (fun _ hj => he _ (mem_of_mem_erase hj))
      (fun _ hj => hm _ (mem_of_mem_erase hj))
  rw [clip_empty bounds h w hs (fun i hi =>
    ((he i hi).range.resolve_left (hm i hi)).resolve_left (fun hx => hw ⟨i,hi,hx⟩)),abs_zero]
  exact save_nonneg _ _

section
variable {F G : Weight}

lemma clip_on (hl : L ≤ H) (w : Weight)
    (h : ∀ d ∈ Ioc 0 H, F d = G d) : cropProbe bounds H L w F = cropProbe bounds H L w G := by
  apply action_congr
  intro n hn
  simp only [cropped,cut_apply,h n (mem_Ioc.mpr
    ⟨(mem_Ico.mp hn).1,(mem_Ico.mp hn).2.le.trans hl⟩)]

lemma clip_assemble [Fintype ι] [R6Large H] (hl : L ≤ H) (w : Weight) (t : ι → Kind) :
    cropProbe bounds H L w (clean L (∏ i, fullLeaf H (t i))) =
      ∑ x : ι → Fin 3, cropProbe bounds H L w (∏ i, leaves H L (t i) (x i)) := by
  rw [clean_prod]
  have he : cropProbe bounds H L w (∏ i, clean L (fullLeaf H (t i))) =
      cropProbe bounds H L w (∏ i, ∑ j, leaves H L (t i) j) := by
    apply clip_on bounds hl
    intro n hn
    exact prod_on (fun i _ d hd => (combine_leaves L (t i) d hd).symm) hn
  rw [he,Fintype.prod_sum (fun i j => leaves H L (t i) j)]
  simp only [cropProbe,cropped,cut_sum,action_sum]

theorem clip_full [Fintype ι] (hgrh : DirichletGRH) (J : ℕ) (t : ι → Kind)
    (ht : Fintype.card ι ≤ 6) :
    CropGood bounds J (fun H L => clean L (∏ i, fullLeaf H (t i))) := by
  intro a
  filter_upwards [crop_cases bounds hgrh J (a+1),logs.eventually_ge_atTop 1,
    logs.eventually_ge_atTop ((univ : Finset (ι → Fin 3)).card:ℝ),dyadic.eventually r6_large]
    with k hc hl hu hh H L h w hw
  have : R6Large H := hh
  rw [clip_assemble bounds h.high]
  refine sum_save _ _ (zero_lt_one.trans_le hl) (b:=1) (by rw [pow_one];exact hu) ?_
  intro x _
  exact (hc L h w hw).enough bounds h hl (by simpa using ht)
    (fun i _ => leafwise hl L (t i) (x i))

end

variable {F G : ℕ → ℕ → Weight}

lemma CropGood.add (h : CropGood bounds J F) (h' : CropGood bounds J G) : CropGood bounds J (fun H L => F H L + G H L) := by
  unfold CropGood
  simp only [clip_add]
  exact Saving.add h h'

lemma CropGood.sub (h : CropGood bounds J F) (h' : CropGood bounds J G) : CropGood bounds J (fun H L => F H L - G H L) := by
  unfold CropGood
  simp only [clip_sub]
  exact Saving.sub h h'

lemma clip_triples {X Y Z : ℕ → Weight}
    (h₂ : CropGood bounds J (fun H L => clean L (X H)))
    (h₄ : CropGood bounds J (fun H L => clean L (Y H)))
    (h₆ : CropGood bounds J (fun H L => clean L (Z H))) :
    CropGood bounds J (fun H L => clean L (triple (X H) - triple (Y H) + Z H)) := by
  unfold clean at h₂ h₄ h₆ ⊢
  simp only [triple,keep_add,keep_sub]
  exact CropGood.add bounds (CropGood.sub bounds (CropGood.add bounds (CropGood.add bounds h₂ h₂) h₂) (CropGood.add bounds (CropGood.add bounds h₄ h₄) h₄)) h₆

lemma clip_cubic (hgrh : DirichletGRH) (J : ℕ) :
    CropGood bounds J (fun H L => clean L (cubic (high H))) := by
  have h₂ := clip_full bounds hgrh J shapeTwo (by simp)
  have h₄ := clip_full bounds hgrh J shapeFour (by simp)
  have h₆ := clip_full bounds hgrh J shapeSix (by simp)
  simp only [productTwo] at h₂
  simp only [productFour] at h₄
  simp only [productSix] at h₆
  exact clip_triples bounds h₂ h₄ h₆

theorem clip_mangoldt (hgrh : DirichletGRH) (J : ℕ) :
    CropGood bounds J (fun _ L => clean L vonMangoldt) := by
  intro a
  filter_upwards [clip_cubic bounds hgrh J a,dyadic.eventually r6_large] with k hc hh H L h w hw
  have : R6Large H := hh
  have he : cropProbe bounds H L w (clean L vonMangoldt) = cropProbe bounds H L w (clean L (cubic (high H))) := by
    refine clip_on bounds h.high w fun n hn => ?_
    rw [clean_apply,clean_apply,cubic_here (mem_Ioc.mp hn).2]
  rw [he]
  exact hc L h w hw

end
end UniformCostResearch.Moving

/-! 去除高次素数幂，得到真素数权的移动区间误差。
改写自 Goldbach-Proofs 的 WeakChenLi2026S2SieveLower/CentralCount.lean，
版本 f2c997a61645ec38b09bbebaa1357c0f20103dbd，采用 Apache-2.0。
原文中有关固定区间的步骤改为任意两个随 L 变化的端点，其余估计直接引用。
-/

namespace UniformCostResearch.Moving
open Goldbach.Dyadic2k.HighModulus Finset Filter Wang2 Wang2.Blocks
open Wang2.Pack (Weight Ready assess save keep keep_ne clean clean_apply)
open scoped Classical
noncomputable section

open Wang2.Count
open Dyadic2k.P3star (properPowerCover mem_properPowerCover)
open ArithmeticFunction (vonMangoldt vonMangoldt_eq_zero_iff)

variable (bounds : ℕ → ℕ × ℕ)

lemma clip_powers (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2^k:ℕ)
      ∀ L, Site k L → ∀ w : Weight, Ready k L J w →
      |cropProbe bounds H L w (clean L thetaWeight) - cropProbe bounds H L w (clean L vonMangoldt)| ≤ save H a := by
  filter_upwards [proper_card (thinPower a),logs.eventually_ge_atTop 16,dyadic.eventually r6_large]
    with k hc hl hh H L h w hw
  have : R6Large H := hh
  have hm := (tame_mangoldt H).increase (by linarith : 1 ≤ Real.log H)
    (by decide : 1 ≤ 7) (by decide : 0 ≤ 6)
  refine sparse h hw hl (((hm.kept _).kept _).kept _) ((hm.kept _).kept _) _ hc fun n hn he => ?_
  have hp : thetaWeight n = vonMangoldt n := by
    by_cases hnp : n.Prime
    · simp [thetaWeight,keep,hnp]
    have hh' : vonMangoldt n = 0 := vonMangoldt_eq_zero_iff.mpr
      (fun hv => he (mem_properPowerCover ((mem_Ico.mp hn).2.le.trans h.high) hv hnp))
    simp [thetaWeight,keep,hnp,hh']
  simp only [cropped,cut_apply,clean_apply,hp]

theorem clip_theta (hgrh : Goldbach.Dyadic2k.HighModulus.DirichletGRH) (J : ℕ) :
    CropGood bounds J (fun _ L => clean L thetaWeight) := by
  intro a
  filter_upwards [clip_powers bounds J (a+1),clip_mangoldt bounds hgrh J (a+1),
    logs.eventually_ge_atTop 2] with k hu hv hl H L h w hw
  simpa only [sub_add_cancel] using (abs_add_le ..).trans
    ((add_le_add (hu L h w hw) (hv L h w hw)).trans (save_join hl a))

end
end UniformCostResearch.Moving

/-! 按原始反射方向恢复筛权收入。固定的核心区间换成任意两个端点截出的子区间。 -/

namespace UniformCostResearch.RoughShift
open Filter Finset Real Wang2 WangSieve Dyadic2k.RI
open Wang2.Blocks UniformCostResearch.Moving Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight assess save clean clean_apply)
open scoped Classical
noncomputable section

variable {k N J : ℕ} {w : Weight} (bounds : ℕ → ℕ × ℕ)

theorem pband_subset (N U V : ℕ) : pband N U V ⊆ Wang2.Count.pool N := by
  intro p hp
  obtain ⟨hn,hl,hc,hp,_,_⟩ := mem_filter.mp hp
  exact Wang2.Count.mem_pool.mpr ⟨⟨hl,mem_range.mp hn⟩,hp,hc⟩

theorem crop_theta_value (N n : ℕ) :
    cropped bounds N (clean N Wang2.Count.thetaWeight) n =
    if n ∈ pband N (bounds N).1 (bounds N).2 then log n else 0 := by
  have hr : n ∈ Ioc (cropLo bounds N) (cropHi bounds N) ↔
      n < N ∧ N < 100000*n ∧ (bounds N).1 < n ∧ n ≤ (bounds N).2 := by
    rw [mem_Ioc,cropLo,cropHi]
    omega
  simp only [cropped,cut_apply,hr,clean_apply,Wang2.Count.theta_apply,pband,mem_filter,mem_range]
  split_ifs <;> first | rfl | exfalso; tauto

theorem pband_kernel (s : Site k N) (d : ℕ) :
    hbCentered N d (cropped bounds N (clean N Wang2.Count.thetaWeight)) =
      ∑ p ∈ pband N (bounds N).1 (bounds N).2, log p * hbKernel N d p := by
  let S := pband N (bounds N).1 (bounds N).2
  have he : S ⊆ (Ico 1 N).filter Odd := by
    intro p hp
    have hh := Wang2.Count.mem_pool.mp (pband_subset _ _ _ hp)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hh.2.1.pos,hh.1.2⟩, Nat.coprime_two_right.mp
      (Nat.Coprime.of_dvd_right (even_iff_two_dvd.mp s.even) hh.2.2.symm)⟩
  have hf : ((Ico 1 N).filter Odd).filter (· ∈ S) = S := by
    ext p
    rw [mem_filter,and_iff_right_iff_imp]
    exact fun h => he h
  unfold hbCentered
  simp only [crop_theta_value,ite_mul,zero_mul,← sum_filter]
  rw [show ((Ico 1 N).filter Odd).filter (· ∈ pband N (bounds N).1 (bounds N).2) = _ from hf]

def cropRevenue (N U V : ℕ) (w : Weight) :=
  ∑ p ∈ pband N U V, log p * divisorSum w (N-p)

theorem crop_price [R6Large (2^k)] (s : Site k N) (hw : Wang2.Count.Scope k w) :
    cropProbe bounds (2^k) N w (clean N Wang2.Count.thetaWeight) =
      cropRevenue N (bounds N).1 (bounds N).2 w -
        pvolume N (bounds N).1 (bounds N).2 * Wang2.Count.Price k w := by
  simp only [cropProbe,action,assess,pband_kernel bounds s,mul_sum]
  rw [sum_comm,cropRevenue,pvolume,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  have h := pband_subset _ _ _ hp
  rw [← mul_sub,← Wang2.Count.kernel_reflection s hw (Wang2.Count.pool_lt h)
    (fun d hd => Wang2.Count.pool_unit s hw h hd),assess,mul_sum]
  exact sum_congr rfl fun d _ => by ring

theorem revenue_upper {U V : ℕ} (hn : 2 ≤ N) (hw : HighCertificate k N J w) :
    psift N U V ≤ cropRevenue N U V w := by
  rw [psift,sum_filter,cropRevenue]
  refine sum_le_sum fun p hp => ?_
  have h := Wang2.Count.mem_pool.mp (pband_subset _ _ _ hp)
  have hl : 0 ≤ log p := log_nonneg (Nat.one_le_cast.mpr h.2.1.one_le)
  have ht : 0 < N-p := Nat.sub_pos_of_lt h.1.2
  apply le_trans _ (mul_le_mul_of_nonneg_left (hw.point _ ht.ne') hl)
  by_cases hr : N-p ∈ rough N
  · have hav : ∀ q ∈ sieving N, ¬q ∣ N-p := by
      intro q hq hd
      have hq' := sieve_mem hq
      have hge : (N:ℝ)^alpha ≤ q := (mem_filter.mp hr).2 q
        (Nat.mem_primeFactors.mpr ⟨hq'.1,hd,ht.ne'⟩)
      exact (cutoff_lt hn).not_ge (hge.trans (Nat.cast_le.mpr hq'.2.2))
    rw [ite_eq_left hr,sieveSetIndicator,ite_eq_left hav,mul_one]
  · rw [ite_eq_right hr,sieveSetIndicator]
    apply mul_nonneg hl
    split <;> norm_num

end
end UniformCostResearch.RoughShift
