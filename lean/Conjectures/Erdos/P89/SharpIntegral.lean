import Mathlib
import Conjectures.Erdos.P89.CompactGap

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- SharpIntegral -/
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def rowSq (x : Row K) := ‖x.1‖^2 + ‖x.2‖^2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem rowSq_nn (x : Row K) : 0 ≤ rowSq x := by unfold rowSq; positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem rowSq_cont : Continuous (rowSq (K:=K)) := by unfold rowSq; fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem dim_cases (K : Type) [RCLike K] : dim K = 1 ∨ dim K = 2 := by
  have hp : 0 < dim K := Module.finrank_pos
  have hb : dim K ≤ 2 := RCLike.finrank_le_two _
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem rowSq_smul (x : Row K) (r : ℝ) : rowSq (r • x) = r^2 * rowSq x := by
  simp only [rowSq,Prod.smul_fst,Prod.smul_snd,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_add]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def rowUnit (K : Type) [RCLike K] :=
  volume {x : Row K | rowSq x < 1}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem rowUnit_reg (K : Type) [RCLike K] : Regular (rowUnit K) := by
  constructor
  · exact (isOpen_lt rowSq_cont continuous_const).measure_pos _ ⟨0,by simp [rowSq]⟩
  refine lt_of_le_of_lt (measure_mono ?_) (show volume (closedBall (0:Row K) 1) < ∞ from
    measure_closedBall_lt_top)
  intro x hx
  simp only [rowSq,mem_ofPred_eq] at hx
  simp only [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
  constructor <;> nlinarith [sq_nonneg ‖x.1‖,sq_nonneg ‖x.2‖]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem rowSq_lt {a : ℝ} (ha : 0 < a) :
    volume {x : Row K | rowSq x < a} =
      ENNReal.ofReal (a ^ dim K) * rowUnit K := by
  let r := Real.sqrt a
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  have e : r^2 = a := Real.sq_sqrt ha.le
  have he : {x : Row K | rowSq x < a} =
      (fun x => r⁻¹ • x) ⁻¹' {x : Row K | rowSq x < 1} := by
    ext x
    simp only [mem_ofPred_eq,mem_preimage,rowSq_smul,inv_pow,e,inv_mul_lt_iff₀ ha,mul_one]
  rw [he,Measure.addHaar_preimage_smul _ (inv_ne_zero hr.ne'),inv_pow,inv_inv,
    abs_of_pos (pow_pos hr _),Module.finrank_prod,← two_mul,pow_mul,e]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem tail_integral {s a : ℝ} (hs : 0 < s) (ha : 0 < a) :
    ∫⁻ t : ℝ in Ioi a, ENNReal.ofReal (s * t ^ (-s-1)) = ENNReal.ofReal (a ^ (-s)) := by
  have hi := integrableOn_Ioi_rpow_of_lt (show -s-1 < -1 by linarith) ha
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul s) ?_,
    integral_const_mul,integral_Ioi_rpow_of_lt (by linarith) ha,sub_add_cancel]
  · congr 1
    field_simp
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' := ha.trans ht
  change 0 ≤ s*t^(-s-1)
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def radialSize (K : Type) [RCLike K] (s : ℝ) :=
  ∫⁻ x : Row K, ENNReal.ofReal ((1+rowSq x)^(-s))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem radialLayer (K : Type) [RCLike K] {s : ℝ} (hs : 0 < s) :
    radialSize K s = (∫⁻ t : ℝ in Ioi 1, ENNReal.ofReal ((s * t ^ (-s-1)) *
      (t-1)^(dim K))) * rowUnit K := by
  let f := fun (x : Row K) (t : ℝ) => if 1+rowSq x < t then
    ENNReal.ofReal (s * t^(-s-1)) else 0
  have hm : Measurable (Function.uncurry f) := by
    apply Measurable.ite (measurableSet_lt
      (measurable_const.add (rowSq_cont.measurable.comp measurable_fst)) measurable_snd)
      _ measurable_const
    fun_prop
  have he (x : Row K) : ENNReal.ofReal ((1+rowSq x)^(-s)) = ∫⁻ t : ℝ in Ioi 1, f x t := by
    have hq := rowSq_nn x
    have hh : Ioi (1+rowSq x) ⊆ Ioi 1 := Ioi_subset_Ioi (by linarith)
    rw [← tail_integral hs (by linarith : 0 < 1+rowSq x)]
    change _ = ∫⁻ t in Ioi 1, (Ioi (1+rowSq x)).indicator
      (fun t => ENNReal.ofReal (s * t^(-s-1))) t
    rw [lintegral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr hh]
  unfold radialSize
  simp only [he]
  rw [lintegral_lintegral_swap hm.aemeasurable,← lintegral_mul_const _
    (show Measurable (fun t : ℝ => ENNReal.ofReal (s*t^(-s-1)*(t-1)^dim K)) by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 1 < t := ht
  have h0 : 0 < t := by linarith
  let U := {x : Row K | rowSq x < t-1}
  have hU : MeasurableSet U := (isOpen_lt rowSq_cont continuous_const).measurableSet
  have hf (x : Row K) : f x t = U.indicator (fun _ => ENNReal.ofReal (s*t^(-s-1))) x := by
    simp only [f,U,indicator,mem_ofPred_eq,lt_sub_iff_add_lt,add_comm (rowSq x)]
  simp only [hf,lintegral_indicator_const hU]
  unfold U
  rw [rowSq_lt (by linarith : 0 < t-1),← mul_assoc,← ENNReal.ofReal_mul (by positivity)]

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem oneLayer {s : ℝ} (h : 1 < s) :
    ∫⁻ t : ℝ in Ioi 1, ENNReal.ofReal (s * t ^ (-s-1) * (t-1)^1) =
      ENNReal.ofReal (1/(s-1)) := by
  let f := fun t : ℝ => s * (t^(-s) - t^(-s-1))
  have he : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 1), s * t ^ (-s-1) * (t-1)^1 = f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 < t := lt_trans zero_lt_one ht
    have he := Real.rpow_add_one hp.ne' (-s-1)
    rw [sub_add_cancel] at he
    unfold f
    rw [he]
    ring
  have h₁ := integrableOn_Ioi_rpow_of_lt (show -s < -1 by linarith) zero_lt_one
  have h₂ := integrableOn_Ioi_rpow_of_lt (show -s-1 < -1 by linarith) zero_lt_one
  have hi : IntegrableOn f (Ioi 1) := (h₁.sub h₂).const_mul s
  refine (lintegral_congr_ae (he.mono fun t ht => congrArg ENNReal.ofReal ht)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi ?_]
  · unfold f
    rw [integral_const_mul,integral_sub h₁ h₂,integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,
      integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,Real.one_rpow,Real.one_rpow,sub_add_cancel]
    congr 1
    rw [show -s+1 = -(s-1) by ring]
    have hs : 0 < s := by linarith
    have hp : 0 < s - 1 := by linarith
    field_simp
    ring
  filter_upwards [he,ae_restrict_mem measurableSet_Ioi] with t ht h'
  have hp : 0 < t := lt_trans zero_lt_one h'
  have hm : 0 < t-1 := sub_pos.mpr h'
  have hs : 0 < s := by linarith
  change 0 ≤ f t
  rw [← ht]
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem twoLayer {s : ℝ} (h : 2 < s) :
    ∫⁻ t : ℝ in Ioi 1, ENNReal.ofReal (s * t ^ (-s-1) * (t-1)^2) =
      ENNReal.ofReal (2/((s-1)*(s-2))) := by
  let f := fun t : ℝ => s * (t^(-s+1) - 2*t^(-s) + t^(-s-1))
  have he : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 1), s * t ^ (-s-1) * (t-1)^2 = f t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 < t := lt_trans zero_lt_one ht
    have he := Real.rpow_add_one hp.ne' (-s-1)
    rw [sub_add_cancel] at he
    unfold f
    rw [Real.rpow_add_one hp.ne',he]
    ring
  have h₁ := integrableOn_Ioi_rpow_of_lt (show -s+1 < -1 by linarith) zero_lt_one
  have h₂ := integrableOn_Ioi_rpow_of_lt (show -s < -1 by linarith) zero_lt_one
  have h₃ := integrableOn_Ioi_rpow_of_lt (show -s-1 < -1 by linarith) zero_lt_one
  have hi : IntegrableOn f (Ioi 1) := ((h₁.sub (h₂.const_mul 2)).add h₃).const_mul s
  refine (lintegral_congr_ae (he.mono fun t ht => congrArg ENNReal.ofReal ht)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi ?_]
  · unfold f
    rw [integral_const_mul,integral_add (show IntegrableOn (fun t : ℝ => t^(-s+1)-2*t^(-s)) (Ioi 1) volume from
      h₁.sub (h₂.const_mul 2)) h₃,
      integral_sub h₁ (h₂.const_mul 2),integral_const_mul]
    simp only [integral_Ioi_rpow_of_lt (show -s + 1 < -1 by linarith) zero_lt_one,
      integral_Ioi_rpow_of_lt (show -s < -1 by linarith) zero_lt_one,
      integral_Ioi_rpow_of_lt (show -s-1 < -1 by linarith) zero_lt_one,
      Real.one_rpow,sub_add_cancel]
    congr 1
    rw [show -s+1+1 = -(s-2) by ring,show -s+1 = -(s-1) by ring]
    have hs : 0 < s := by linarith
    have hp : 0 < s - 1 := by linarith
    have hq : 0 < s - 2 := by linarith
    field_simp
    ring
  filter_upwards [he,ae_restrict_mem measurableSet_Ioi] with t ht h'
  have hp : 0 < t := lt_trans zero_lt_one h'
  have hs : 0 < s := by linarith
  change 0 ≤ f t
  rw [← ht]
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
abbrev beta (K : Type) [RCLike K] : ℝ := dim K

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem beta_cases (K : Type) [RCLike K] : beta K = 1 ∨ beta K = 2 := by
  rcases dim_cases K with h | h <;> simp [beta,h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem beta_pos (K : Type) [RCLike K] : 0 < beta K := by
  rcases beta_cases K with h | h <;> rw [h] <;> norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem radial_formula (K : Type) [RCLike K] {s : ℝ} (hs : beta K < s) :
    radialSize K s =
      ENNReal.ofReal (if dim K = 1 then 1/(s-1) else 2/((s-1)*(s-2))) * rowUnit K := by
  rw [radialLayer K ((beta_pos K).trans hs)]
  unfold beta at hs
  rcases dim_cases K with h | h
  · rw [h,Nat.cast_one] at hs
    rw [h,oneLayer hs,if_pos rfl]
  rw [h,Nat.cast_ofNat] at hs
  rw [h,twoLayer hs,if_neg (by decide)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem radial_regular (K : Type) [RCLike K] {s : ℝ} (hs : beta K < s) :
    Regular (radialSize K s) := by
  rw [radial_formula K hs]
  refine Regular.mul ⟨ENNReal.ofReal_pos.mpr ?_,ENNReal.ofReal_lt_top⟩ (rowUnit_reg K)
  unfold beta at hs
  rcases dim_cases K with h | h
  · rw [h,Nat.cast_one] at hs
    rw [if_pos h]
    exact div_pos zero_lt_one (sub_pos.mpr hs)
  rw [h,Nat.cast_ofNat] at hs
  rw [if_neg (by omega)]
  exact div_pos (by norm_num) (mul_pos (by linarith) (sub_pos.mpr hs))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem radial_ratio (K : Type) [RCLike K] :
    radialSize K (3*beta K/2) =
    ENNReal.ofReal (beta K+1) * radialSize K (2*beta K) := by
  have hp := beta_pos K
  rw [radial_formula K (by linarith),radial_formula K (by linarith : beta K < 2*beta K),
    ← mul_assoc,← ENNReal.ofReal_mul (by positivity : 0 ≤ beta K+1)]
  unfold beta
  rcases dim_cases K with h | h <;> norm_num [h]

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

section Pair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace K E] [SecondCountableTopology E]
    [MeasureSpace E] [BorelSpace E] [SFinite (volume : Measure E)]
    [(volume : Measure E).IsAddLeftInvariant]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def block (a b c d : K) (z : E × E) := (a • z.1 + b • z.2, c • z.1 + d • z.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem shearBottom (a : K) :
    MeasurePreserving (fun z : E × E => (z.1,a • z.1 + z.2)) volume volume := by
  apply (MeasurePreserving.id (volume : Measure E)).skew_product
    (μc:=volume) (g:=fun x y => a • x + y)
  · unfold Function.uncurry
    fun_prop
  exact Eventually.of_forall fun x => (measurePreserving_add_left _ _).map_eq

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem shearTop (a : K) :
    MeasurePreserving (fun z : E × E => (z.1 + a • z.2,z.2)) volume volume := by
  have hh := Measure.measurePreserving_swap.comp
    ((shearBottom (E:=E) a).comp Measure.measurePreserving_swap)
  simp only [Function.comp_def,Prod.fst_swap,Prod.snd_swap,Prod.swap_prod_mk,add_comm] at hh
  exact hh

variable {n : ℕ} (hscale : ∀ r : K, r ≠ 0 →
    MeasurePreserving (fun x : E => r • x) (ENNReal.ofReal (‖r‖^n) • volume) volume)
include hscale

omit [SecondCountableTopology E] [BorelSpace E] [(volume : Measure E).IsAddLeftInvariant] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem diagonalVolume {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) :
    MeasurePreserving (fun z : E × E => (a • z.1,b • z.2))
      (ENNReal.ofReal (‖a*b‖^n) • volume) volume := by
  have h := (hscale a ha).prod (hscale b hb)
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,← ENNReal.ofReal_mul
    (by positivity),← mul_pow,← norm_mul] at h
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem blockVolumePivot {a b c d : K} (ha : a ≠ 0) (hd : ‖a*d-b*c‖ = 1) :
    MeasurePreserving (block (E:=E) a b c d) volume volume := by
  let r := (a*d-b*c)/a
  have he : a*r = a*d-b*c := mul_div_cancel₀ _ ha
  have hr : r ≠ 0 := by
    intro h
    rw [← he,h,mul_zero,norm_zero] at hd
    exact zero_ne_one hd
  have h := diagonalVolume hscale ha hr
  rw [he,hd,one_pow,ENNReal.ofReal_one,one_smul] at h
  have heq : block (E:=E) a b c d = (fun z => (z.1,(c/a) • z.1 + z.2)) ∘
      (fun z => (a • z.1,r • z.2)) ∘ (fun z : E × E => (z.1 + (b/a) • z.2,z.2)) := by
    ext1 z
    simp only [Function.comp_apply,block,smul_add,smul_smul,mul_div_cancel₀ _ ha,
      div_mul_cancel₀ _ ha]
    refine Prod.ext rfl ?_
    rw [add_assoc,← add_smul,show c/a*b+r=d by unfold r; field_simp;ring]
  rw [heq]
  exact (shearBottom _).comp (h.comp (shearTop _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem blockVolume {a b c d : K} (hd : ‖a*d-b*c‖ = 1) :
    MeasurePreserving (block (E:=E) a b c d) volume volume := by
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by intro h; simp [ha,h] at hd
    have he : ‖b*c-a*d‖ = 1 := by rw [norm_sub_rev,hd]
    have hh := (blockVolumePivot hscale hb he).comp Measure.measurePreserving_swap
    simp only [Function.comp_def,Prod.fst_swap,Prod.snd_swap,block,add_comm] at hh
    exact hh
  exact blockVolumePivot hscale ha hd

end Pair

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem area_apply (x y : Row K) : area x y = x.1 * y.2 - x.2 * y.1 := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def gram (z : Mat K) := 1 + rowSq z.1 + rowSq z.2 + ‖area z.1 z.2‖^2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem gram_cont : Continuous (gram (K:=K)) := by
  unfold gram
  simp only [area_apply]
  fun_prop [rowSq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem gram_pos (z : Mat K) : 0 < gram z := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg zero_lt_one
    (rowSq_nn _)) (rowSq_nn _)) (sq_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def normalRow (u : Row K) (z : Mat K) := u.1 • z.2 - u.2 • z.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def turn (u : Row K) := block (E:=K) (conj u.1) (conj u.2) (-u.2) u.1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def turnMat (u : Row K) := block (E:=Row K) (conj u.1) (conj u.2) (-u.2) u.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem turn_snd (u x : Row K) : (turn u x).2 = area u x := by
  simp [turn,block,area,sub_eq_neg_add]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem turnMat_snd (u : Row K) (z : Mat K) : (turnMat u z).2 = normalRow u z := by
  simp [turnMat,block,normalRow,sub_eq_neg_add]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem turn_det (u : Row K) :
    conj u.1 * u.1 - conj u.2 * (-u.2) = (rowSq u : K) := by
  simp [rowSq,RCLike.conj_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem turn_preserves {u : Row K} (hu : rowSq u = 1) :
    MeasurePreserving (turn u) volume volume := by
  apply blockVolume (n:=dim K) (fun r hr => mul_preserves r hr)
  rw [turn_det,hu,RCLike.ofReal_one,norm_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem turnMat_preserves {u : Row K} (hu : rowSq u = 1) :
    MeasurePreserving (turnMat u) volume volume := by
  apply blockVolume (n:=2*dim K) scale_row
  rw [turn_det,hu,RCLike.ofReal_one,norm_one]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem turn_size (u x : Row K) : rowSq (turn u x) = rowSq u * rowSq x := by
  apply RCLike.ofReal_injective (K:=K)
  simp only [rowSq,turn,block,smul_eq_mul,
    RCLike.ofReal_pow,← RCLike.mul_conj,map_add,map_mul,map_neg,starRingEnd_self_apply]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem turn_area (u : Row K) (z : Mat K) :
    area (turnMat u z).1 (turnMat u z).2 = (rowSq u : K) * area z.1 z.2 := by
  rw [← turn_det]
  simp only [turnMat,block,area_apply,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem turn_invariant {u : Row K} (hu : rowSq u = 1) (z : Mat K) :
    gram (turnMat u z) = gram z := by
  have h₁ := turn_size u (z.1.1,z.2.1)
  have h₂ := turn_size u (z.1.2,z.2.2)
  rw [hu,one_mul] at h₁ h₂
  unfold gram
  rw [turn_area,hu,RCLike.ofReal_one,one_mul]
  simp only [rowSq,turnMat,turn,block,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem rowSq_zero {y : Row K} (h : rowSq y = 0) : y = 0 := by
  unfold rowSq at h
  apply Prod.ext <;> apply norm_eq_zero.mp <;> nlinarith [sq_nonneg ‖y.1‖,sq_nonneg ‖y.2‖]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem unit_row (y : Row K) :
    ∃ (u : Row K) (a : ℝ), rowSq u = 1 ∧ y = a • u := by
  by_cases h : rowSq y = 0
  · exact ⟨(1,0),0,by simp [rowSq],by rw [rowSq_zero h,zero_smul]⟩
  have hp := lt_of_le_of_ne (rowSq_nn y) (Ne.symm h)
  have hs := Real.sqrt_pos.mpr hp
  exact ⟨(Real.sqrt (rowSq y))⁻¹ • y,Real.sqrt (rowSq y),by
    rw [rowSq_smul,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ h],
    (smul_inv_smul₀ hs.ne' y).symm⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem area_weight (x u : Row K) (a : ℝ) :
    ‖area x (a • u)‖^2 = a^2 * ‖area u x‖^2 := by
  have he : area x (a • u) = a • -(area u x) := by
    simp only [area_apply,Prod.smul_fst,Prod.smul_snd,RCLike.real_smul_eq_coe_mul]
    ring
  rw [he,norm_smul,norm_neg,mul_pow,Real.norm_eq_abs,sq_abs]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def damp (a : ℝ) (x : Row K) := ((Real.sqrt a)⁻¹ • x.1, x.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem damp_preserving {a : ℝ} (ha : 0 < a) :
    MeasurePreserving (damp (K:=K) a)
      (ENNReal.ofReal (a ^ (-(beta K/2))) • volume) volume := by
  have hp := (Real.sqrt_pos.mpr ha)
  have hm := (mul_preserves (K:=K) ((↑(Real.sqrt a))⁻¹)
    (inv_ne_zero (RCLike.ofReal_ne_zero.mpr hp.ne'))).prod
    (MeasurePreserving.id (volume : Measure K))
  rw [Measure.prod_smul_left,norm_inv,RCLike.norm_ofReal,abs_of_pos hp,inv_pow] at hm
  rw [Real.rpow_neg ha.le,Real.rpow_div_two_eq_sqrt _ ha.le,beta,Real.rpow_natCast]
  have hd : damp (K:=K) a = Prod.map (fun x : K => (↑(Real.sqrt a))⁻¹ * x) id := by
    ext1 x
    simp [damp,Prod.map,RCLike.real_smul_eq_coe_mul]
  rw [hd]
  exact hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem gram_factor (y : Row K) :
    ∃ D : Row K → Row K,
      MeasurePreserving D
        (ENNReal.ofReal ((1+rowSq y)^(-(beta K/2))) • volume) volume ∧
      ∀ x, gram (x,y) = (1+rowSq y) * (1+rowSq (D x)) := by
  obtain ⟨u,a,hu,hy⟩ := unit_row y
  have hp : 0 < 1+rowSq y := add_pos_of_pos_of_nonneg zero_lt_one (rowSq_nn y)
  refine ⟨damp (1+rowSq y) ∘ turn u, (damp_preserving hp).comp
    ((turn_preserves hu).smul_measure _),?_⟩
  intro x
  have hq : rowSq (turn u x) = rowSq x := by rw [turn_size,hu,one_mul]
  have hr : rowSq y = a^2 := by rw [hy,rowSq_smul,hu,mul_one]
  have he : ‖area x y‖^2 = rowSq y * ‖(turn u x).2‖^2 := by
    rw [hr,hy,turn_snd,area_weight]
  change 1 + rowSq x + rowSq y + ‖area x y‖^2 = _
  rw [he,← hq]
  have hD (z : Row K) : rowSq (damp (1+rowSq y) z) =
      (1+rowSq y)⁻¹ * ‖z.1‖^2 + ‖z.2‖^2 := by
    rw [rowSq]
    simp only [damp,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt hp.le]
  rw [Function.comp_apply,hD]
  change 1 + (‖(turn u x).1‖^2 + ‖(turn u x).2‖^2) + _ + _ = _
  field_simp
  ring

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem gram_slice (y : Row K) (s : ℝ) :
    ∫⁻ x : Row K, ENNReal.ofReal ((gram (x,y))^(-s)) =
      ENNReal.ofReal ((1+rowSq y)^(beta K/2 - s)) * radialSize K s := by
  obtain ⟨D,hD,he⟩ := gram_factor y
  have hm : Measurable (fun x : Row K => ENNReal.ofReal ((1+rowSq x)^(-s))) := by fun_prop [rowSq]
  have hh := hD.lintegral_comp hm
  rw [lintegral_smul_measure,smul_eq_mul] at hh
  have hp : 0 < 1+rowSq y := add_pos_of_pos_of_nonneg zero_lt_one (rowSq_nn y)
  unfold radialSize
  rw [← hh,← mul_assoc,← ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _),
    ← Real.rpow_add hp,show beta K/2-s+-(beta K/2) = -s by ring,
    ← lintegral_const_mul _ (show Measurable
      (fun x => ENNReal.ofReal ((1+rowSq (D x))^(-s))) from hm.comp hD.measurable)]
  apply lintegral_congr
  intro x
  rw [he,Real.mul_rpow hp.le (add_nonneg zero_le_one (rowSq_nn _)),
    ENNReal.ofReal_mul (Real.rpow_nonneg hp.le _)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def base (z : Mat K) := gram z ^ (-(beta K/2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def rowKernel (x : Row K) := (1+rowSq x) ^ (-(beta K))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def kernelAt (u : Row K) (z : Mat K) := rowKernel (normalRow u z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem base_pos (z : Mat K) : 0 < base z := Real.rpow_pos_of_pos (gram_pos z) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem rowKernel_pos (x : Row K) : 0 < rowKernel x :=
  Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg zero_lt_one (rowSq_nn _)) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem rowKernel_le (x : Row K) : rowKernel x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (rowSq_nn x))
    (neg_nonpos.mpr (beta_pos K).le)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem base_cont : Continuous (base (K:=K)) :=
  gram_cont.rpow_const (fun z => Or.inl (gram_pos z).ne')

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem rowKernel_cont : Continuous (rowKernel (K:=K)) :=
  (continuous_const.add rowSq_cont).rpow_const (fun x =>
    Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (rowSq_nn x)).ne')

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem kernelAt_cont : Continuous (Function.uncurry (kernelAt (K:=K))) := by
  exact rowKernel_cont.comp (show Continuous (fun x : Row K × Mat K => normalRow x.1 x.2) by unfold normalRow; fun_prop)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem rowKernel_integral (K : Type) [RCLike K] :
    ∫⁻ x : Row K, ENNReal.ofReal ((rowKernel x)^2) = radialSize K (2*beta K) := by
  unfold radialSize rowKernel
  apply lintegral_congr
  intro x
  rw [← Real.rpow_mul_natCast (add_nonneg zero_le_one (rowSq_nn _))]
  norm_num
  ring_nf

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem base_fourth (K : Type) [RCLike K] :
    ∫⁻ z : Mat K, ENNReal.ofReal ((base z)^4) =
      radialSize K (2*beta K) * radialSize K (3*beta K/2) := by
  have he (z : Mat K) : (base z)^4 = gram z ^ (-(2*beta K)) := by
    rw [base,← Real.rpow_mul_natCast (gram_pos _).le]
    norm_num
    ring_nf
  simp only [he]
  have hm : Measurable (fun z : Mat K => ENNReal.ofReal (gram z ^ (-(2*beta K)))) := by have hg := (gram_cont (K:=K)).measurable; fun_prop
  rw [show (volume : Measure (Mat K)) = volume.prod volume from rfl, lintegral_prod_symm _ hm.aemeasurable]
  simp only [gram_slice,show beta K/2-2*beta K=-(3*beta K/2) by ring]
  rw [lintegral_mul_const _ (show Measurable
    (fun y : Row K => ENNReal.ofReal ((1+rowSq y)^(-(3*beta K/2)))) by fun_prop [rowSq]),mul_comm]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem base_third_slice (y : Row K) :
    ∫⁻ x : Row K, ENNReal.ofReal ((base (x,y))^3) =
      ENNReal.ofReal (rowKernel y) * radialSize K (3*beta K/2) := by
  have he (z : Mat K) : (base z)^3 = gram z ^ (-(3*beta K/2)) := by
    rw [base,← Real.rpow_mul_natCast (gram_pos _).le]
    norm_num
    ring_nf
  simp only [he,gram_slice,show beta K/2-3*beta K/2= -beta K by ring]
  rfl

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def normMass (K : Type) [RCLike K] :=
  radialSize K (2*beta K) * radialSize K (3*beta K/2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def jointMass (K : Type) [RCLike K] := (normMass K).toReal

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def offsetMass (K : Type) [RCLike K] := (radialSize K (2*beta K)).toReal

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem offset_reg (K : Type) [RCLike K] : Regular (radialSize K (2*beta K)) :=
  radial_regular K (by linarith [beta_pos K])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem normMass_reg (K : Type) [RCLike K] : Regular (normMass K) :=
  (offset_reg K).mul (radial_regular K (by linarith [beta_pos K]))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem joint_pos (K : Type) [RCLike K] : 0 < jointMass K := (normMass_reg K).real

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem offset_pos (K : Type) [RCLike K] : 0 < offsetMass K := (offset_reg K).real

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem joint_offset (K : Type) [RCLike K] :
    jointMass K = (beta K+1) * (offsetMass K)^2 := by
  unfold jointMass normMass offsetMass
  rw [radial_ratio,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith [beta_pos K])]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem row_sharp (K : Type) [RCLike K] :
    ∫⁻ z : Mat K, ENNReal.ofReal (base z^3 * rowKernel z.2) = normMass K := by
  have hm : Measurable (fun z : Mat K => ENNReal.ofReal (base z^3 * rowKernel z.2)) :=
    ((base_cont.pow 3).mul (rowKernel_cont.comp continuous_snd)).measurable.ennreal_ofReal
  rw [show (volume : Measure (Mat K)) = volume.prod volume from rfl,lintegral_prod_symm _ hm.aemeasurable]
  have hi (y : Row K) : ∫⁻ x : Row K, ENNReal.ofReal (base (x,y)^3 * rowKernel y) =
      ENNReal.ofReal (rowKernel y^2) * radialSize K (3*beta K/2) := by
    simp only [ENNReal.ofReal_mul (pow_nonneg (base_pos _).le 3)]
    rw [lintegral_mul_const _ (show Measurable
      (fun x : Row K => ENNReal.ofReal (base (x,y)^3)) from
        ((base_cont.comp (continuous_id.prodMk continuous_const)).pow 3).measurable.ennreal_ofReal),
      base_third_slice,sq,ENNReal.ofReal_mul (rowKernel_pos _).le]
    ring
  simp only [hi]
  rw [lintegral_mul_const _ (show Measurable
    (fun y : Row K => ENNReal.ofReal (rowKernel y^2)) from (rowKernel_cont.pow 2).measurable.ennreal_ofReal),rowKernel_integral]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem kernelAt_right (u : Row K) : Continuous (kernelAt u) :=
  by have hr := rowKernel_cont (K:=K); unfold kernelAt normalRow; fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem kernelAt_left (z : Mat K) : Continuous (fun u => kernelAt u z) :=
  by have hr := rowKernel_cont (K:=K); unfold kernelAt normalRow; fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem joint_sharp {u : Row K} (hu : rowSq u = 1) :
    ∫⁻ z : Mat K, ENNReal.ofReal (base z^3 * kernelAt u z) = normMass K := by
  rw [← row_sharp,← (turnMat_preserves hu).lintegral_comp
    (show Measurable (fun z => ENNReal.ofReal (base z^3 * rowKernel z.2)) from
      ((base_cont.pow 3).mul (rowKernel_cont.comp continuous_snd)).measurable.ennreal_ofReal)]
  simp only [turnMat_snd,base,turn_invariant hu,kernelAt]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem real_from_mass {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    {a : ℝ≥0∞} (ha : Regular a) (hm : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (he : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = a) :
    Integrable f μ ∧ ∫ x, f x ∂μ = a.toReal := by
  have h : 0 ≤ᵐ[μ] f := Eventually.of_forall hp
  exact ⟨⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal h).mpr (he ▸ ha.2)⟩,
    by rw [integral_eq_lintegral_of_nonneg_ae h hm.aestronglyMeasurable,he]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem kernel_norm (K : Type) [RCLike K] :
    Integrable (fun y : Row K => rowKernel y^2) volume ∧
    ∫ y : Row K, rowKernel y^2 = offsetMass K :=
  real_from_mass (offset_reg K) (rowKernel_cont.pow 2).measurable (fun _ => sq_nonneg _) (rowKernel_integral K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem base_norm (K : Type) [RCLike K] :
    Integrable (fun z : Mat K => base z^4) volume ∧
    ∫ z : Mat K, base z^4 = jointMass K :=
  real_from_mass (normMass_reg K) (base_cont.pow 4).measurable (fun _ => pow_nonneg (base_pos _).le _)
    (base_fourth K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem unit_norm {u : Row K} (hu : rowSq u = 1) :
    Integrable (fun z => base z^3 * kernelAt u z) volume ∧
    ∫ z, base z^3 * kernelAt u z = jointMass K :=
  real_from_mass (normMass_reg K) ((base_cont.pow 3).mul (kernelAt_right u)).measurable
    (fun _ => mul_nonneg (pow_nonneg (base_pos _).le _) (rowKernel_pos _).le) (joint_sharp hu)

end Erdos89.Pencil

end
end


/- PointBound -/
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem rowSq_ge (x : Row K) : ‖x‖^2 ≤ rowSq x := by
  rw [Prod.norm_def,rowSq]
  rcases le_total ‖x.1‖ ‖x.2‖ with h|h
  · rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
  rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem gram_ge (z : Mat K) : ‖z‖^2 ≤ gram z := by
  rw [Prod.norm_def,gram]
  rcases le_total ‖z.1‖ ‖z.2‖ with h|h
  · rw [max_eq_right h]
    linarith [rowSq_ge z.2,rowSq_nn z.1,sq_nonneg ‖area z.1 z.2‖]
  rw [max_eq_left h]
  linarith [rowSq_ge z.1,rowSq_nn z.2,sq_nonneg ‖area z.1 z.2‖]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem unit_compact (K : Type) [RCLike K] : IsCompact {u : Row K | rowSq u = 1} := by
  refine (isCompact_closedBall (0 : Row K) 1).of_isClosed_subset
    (isClosed_eq rowSq_cont continuous_const) ?_
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  change rowSq x = 1 at hx
  nlinarith [rowSq_ge x]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem kernel_bdd (u : Row K) (z : Mat K) : ‖kernelAt u z‖ ≤ 1 := by
  rw [kernelAt,Real.norm_eq_abs,abs_of_pos (rowKernel_pos _)]
  exact rowKernel_le _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def capture (f : Mat K → ℝ) (u : Row K) := ∫ z, f z * kernelAt u z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem capture_int {f : Mat K → ℝ} (hi : Integrable f volume) (u : Row K) :
    Integrable (fun z => f z * kernelAt u z) volume := by
  simpa only [mul_comm] using hi.bdd_mul (kernelAt_right u).aestronglyMeasurable
    (Eventually.of_forall (kernel_bdd u))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem capture_cont {f : Mat K → ℝ} (hi : Integrable f volume) :
    Continuous (capture f) := by
  rw [continuous_iff_seqContinuous]
  intro s a ha
  apply tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
    (fun n => (capture_int hi (s n)).aestronglyMeasurable) hi.norm
  · intro n
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (kernel_bdd _ _)
  filter_upwards with z
  exact tendsto_const_nhds.mul (((kernelAt_left z).tendsto _).comp ha)

structure VolumeTest (K : Type) [RCLike K] where
  v : Mat K → ℝ
  cont : Continuous v
  supp : HasCompactSupport v
  nn : ∀ z, 0 ≤ v z
  pos : 0 < v 0

namespace VolumeTest

variable (T : VolumeTest K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def mass := ∫ z, T.v z ^ 4
set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def signal := capture (fun z => T.v z ^ 3)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem integrable_pow {n : ℕ} (hn : n ≠ 0) :
    Integrable (fun z => T.v z ^ n) volume :=
  (T.cont.pow n).integrable_of_hasCompactSupport
    (T.supp.comp_left (g := fun x => x^n) (zero_pow hn))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem mass_pos : 0 < T.mass :=
  integral_pos_of_integrable_nonneg_nonzero (T.cont.pow 4) (T.integrable_pow (by decide))
    (fun _ => pow_nonneg (T.nn _) _) (pow_ne_zero _ T.pos.ne')

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem signal_pos (u : Row K) : 0 < T.signal u :=
  integral_pos_of_integrable_nonneg_nonzero ((T.cont.pow 3).mul (kernelAt_right u))
    (capture_int (T.integrable_pow (by decide)) u)
    (fun _ => mul_nonneg (pow_nonneg (T.nn _) _) (rowKernel_pos _).le)
    (mul_ne_zero (pow_ne_zero _ T.pos.ne') (rowKernel_pos _).ne')

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem signal_cont : Continuous T.signal :=
  capture_cont (T.integrable_pow (by decide))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def gain (u : Row K) := Real.log (T.signal u) -
  3/4 * Real.log T.mass - 1/4 * Real.log (jointMass K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem gain_cont : Continuous T.gain :=
  ((T.signal_cont.log (fun u => (T.signal_pos u).ne')).sub continuous_const).sub continuous_const

end VolumeTest

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def crop (N : ℕ) (z : Mat K) := min 1 (max 0 ((N:ℝ)+1-gram z))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem crop_cont (N : ℕ) : Continuous (crop (K:=K) N) := by
  unfold crop
  have hg := gram_cont (K:=K)
  fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem crop_supp (N : ℕ) : HasCompactSupport (crop (K:=K) N) := by
  apply HasCompactSupport.intro (isCompact_closedBall 0 (N+2 : ℝ))
  intro z hz
  rw [mem_closedBall,dist_zero_right,not_le] at hz
  have h : N+1-gram z ≤ 0 := by nlinarith [gram_ge z, Nat.cast_nonneg (α:=ℝ) N]
  simp [crop,max_eq_left h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem crop_bounds (N : ℕ) (z : Mat K) : crop N z ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem crop_eq {N : ℕ} {z : Mat K} (h : gram z ≤ N) : crop N z = 1 :=
  min_eq_left (le_max_of_le_right (by linarith))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem crop_eq_on {φ : Mat K → ℝ} (hφ : HasCompactSupport φ) :
    ∀ᶠ N : ℕ in atTop, ∀ z, φ z ≠ 0 → crop N z = 1 := by
  obtain ⟨C,hC⟩ := hφ.isCompact.exists_bound_of_continuousOn gram_cont.continuousOn
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)] with N hN z hz
  exact crop_eq ((le_trans (le_abs_self _) (hC z (subset_tsupport _ hz))).trans hN)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem crop_integral (N : ℕ) {u : Row K} (hu : rowSq u = 1) :
    capture (fun z => (base z * crop N z)^3) u =
    capture (fun z => (base z * crop N z)^3) ((1,0) : Row K) := by
  let f := fun z : Mat K => (base z * crop N z)^3 * rowKernel z.2
  have hf : Continuous f := ((base_cont.mul (crop_cont N)).pow 3).mul (rowKernel_cont.comp continuous_snd)
  have he : ∫ z, f (turnMat u z) = ∫ z, f z := by
    rw [← integral_map (turnMat_preserves hu).measurable.aemeasurable hf.aestronglyMeasurable,
      (turnMat_preserves hu).map_eq]
  simpa only [capture,f,base,crop,turn_invariant hu,turnMat_snd,kernelAt,normalRow,
    one_smul,zero_smul,sub_zero] using he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem captured_limit (K : Type) [RCLike K] :
    Tendsto (fun N => capture (fun z : Mat K => (base z * crop N z)^3) (1,0))
      atTop (𝓝 (jointMass K)) := by
  let u : Row K := (1,0)
  have hu : rowSq u = 1 := by simp [rowSq,u]
  rw [← (unit_norm hu).2]
  apply tendsto_integral_of_dominated_convergence _ _ (unit_norm hu).1
  · intro N
    filter_upwards with z
    have hb := base_pos z
    have hc := crop_bounds N z
    have hk : 0 < kernelAt u z := rowKernel_pos _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
      (pow_nonneg (mul_nonneg hb.le hc.1) _) hk.le)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hb.le hc.1)
      (mul_le_of_le_one_right hb.le hc.2) _) hk.le
  · filter_upwards with z
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (gram z))]
      with N hN
    simp only [crop_eq (N:=N) (z:=z) hN,mul_one,u]
  intro N
  exact (show Continuous
    (fun z => (base z * crop N z)^3 * kernelAt u z) from ((base_cont.mul (crop_cont N)).pow 3).mul (kernelAt_right u)).aestronglyMeasurable

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem capture_crop {φ : Mat K → ℝ} (hφ : HasCompactSupport φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, crop N (0 : Mat K) = 1 ∧ (∀ z, φ z ≠ 0 → crop N z = 1) ∧
      ∀ u : Row K, rowSq u = 1 →
      jointMass K - ε ≤ capture (fun z => (base z * crop N z)^3) u := by
  obtain ⟨N,h₀,h₁,h₂⟩ := ((tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (gram (0 : Mat K)))).and ((crop_eq_on hφ).and
      ((captured_limit K).eventually (lt_mem_nhds (sub_lt_self _ hε))))).exists
  exact ⟨N,crop_eq h₀,h₁,fun u hu => (crop_integral N hu).symm ▸ le_of_lt h₂⟩

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

structure BumpTest (K : Type) [RCLike K] where
  φ : Mat K → ℝ
  cont : Continuous φ
  supp : HasCompactSupport φ
  bounds : ∀ z, φ z ∈ Icc (0:ℝ) 1

namespace BumpTest

variable (B : BumpTest K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def tilt (t : ℝ) (ht : 0 < t) (N : ℕ) (hN : crop N (0 : Mat K) = 1) :
    VolumeTest K where
  v z := base z * (crop N z + t * B.φ z)
  cont := base_cont.mul ((crop_cont N).add (continuous_const.mul B.cont))
  supp := by
    have hs : HasCompactSupport (fun z => t * B.φ z) :=
      B.supp.comp_left (g:=fun x => t*x) (mul_zero t)
    exact HasCompactSupport.mul_left ((crop_supp N).add hs)
  nn z := mul_nonneg (base_pos _).le
    (add_nonneg (crop_bounds N _).1 (mul_nonneg ht.le (B.bounds z).1))
  pos := mul_pos (base_pos _) (add_pos_of_pos_of_nonneg (by rw [hN]; norm_num)
    (mul_nonneg ht.le (B.bounds _).1))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def testFn (z : Mat K) := base z ^ 3 * B.φ z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def moment := ∫ z, B.testFn z * base z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def response := capture B.testFn

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem cont_test : Continuous B.testFn := (base_cont.pow _).mul B.cont

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem supp_test : HasCompactSupport B.testFn := HasCompactSupport.mul_left B.supp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem test_int : Integrable B.testFn volume :=
  B.cont_test.integrable_of_hasCompactSupport B.supp_test

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem test_nn (z : Mat K) : 0 ≤ B.testFn z :=
  mul_nonneg (pow_nonneg (base_pos _).le _) (B.bounds _).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem moment_int : Integrable (fun z => B.testFn z * base z) volume :=
  (B.cont_test.mul base_cont).integrable_of_hasCompactSupport B.supp_test.mul_right

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem response_bounds {u : Row K} (hu : rowSq u = 1) :
    B.response u ∈ Icc (0:ℝ) (jointMass K) := by
  refine ⟨integral_nonneg (fun z => mul_nonneg (B.test_nn _) (rowKernel_pos _).le),?_⟩
  rw [← (unit_norm hu).2]
  exact integral_mono (capture_int B.test_int u) (unit_norm hu).1 (fun z =>
    mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (pow_nonneg (base_pos _).le _) (B.bounds _).2)
      (rowKernel_pos _).le)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem fourth_bound {a b t : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (ht : 0 < t) (hle : t ≤ 1) :
    (a + t*b)^4 ≤ (1+11*t^2) + 4*t*b := by
  have hp := mul_nonneg ht.le hb.1
  have hs : t*b ≤ t := mul_le_of_le_one_right ht.le hb.2
  have h₁ : (t*b)^2 ≤ t^2 := pow_le_pow_left₀ hp hs _
  have h₂ : (t*b)^3 ≤ t^2 := by
    rw [pow_succ]; exact (mul_le_of_le_one_right (sq_nonneg _) (hs.trans hle)).trans h₁
  have h₃ : (t*b)^4 ≤ t^2 := by
    rw [pow_succ]; exact (mul_le_of_le_one_right (pow_nonneg hp _) (hs.trans hle)).trans h₂
  have h := pow_le_pow_left₀ (add_nonneg ha.1 hp) (add_le_add_left ha.2 (t*b)) 4
  linarith only [h,h₁,h₂,h₃]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem tilt_mass {t : ℝ} (ht : 0 < t) (hle : t ≤ 1) {N : ℕ}
    (hN : crop N (0 : Mat K) = 1) :
    (B.tilt t ht N hN).mass ≤ (1+11*t^2) * jointMass K + 4*t*B.moment := by
  rw [← (base_norm K).2,moment,← integral_const_mul,← integral_const_mul,
    ← integral_add ((base_norm K).1.const_mul _) (B.moment_int.const_mul _)]
  refine integral_mono ((B.tilt t ht N hN).integrable_pow (by decide))
    (((base_norm K).1.const_mul _).add (B.moment_int.const_mul _)) ?_
  intro z
  simp only [tilt,testFn,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left
    (fourth_bound (crop_bounds N z) (B.bounds z) ht hle) (pow_nonneg (base_pos z).le 4)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem tilt_signal {t : ℝ} (ht : 0 < t) {N : ℕ} (hN : crop N (0 : Mat K) = 1)
    (hc : ∀ z, B.φ z ≠ 0 → crop N z = 1) (u : Row K) :
    capture (fun z => (base z * crop N z)^3) u + 3*t*B.response u ≤
      (B.tilt t ht N hN).signal u := by
  have hi : Integrable (fun z : Mat K => (base z * crop N z)^3) volume :=
    by
      apply Continuous.integrable_of_hasCompactSupport ((base_cont.mul (crop_cont N)).pow 3)
      refine HasCompactSupport.intro (crop_supp (K:=K) N).isCompact ?_
      intro z hz
      have h0 : crop N z = 0 := by
        by_contra h
        exact hz (subset_tsupport _ h)
      simp [h0]
  have hj := (capture_int B.test_int u).const_mul (3*t)
  rw [response,capture,capture,← integral_const_mul,← integral_add (capture_int hi u) hj]
  refine integral_mono ((capture_int hi u).add hj)
    (capture_int ((B.tilt t ht N hN).integrable_pow (by decide)) u) ?_
  intro z
  simp only [tilt,testFn]
  by_cases hz : B.φ z = 0
  · simp [hz]
  rw [hc _ hz]
  have hp := mul_nonneg ht.le (B.bounds z).1
  have h : 1 + 3*t*B.φ z ≤ (1+t*B.φ z)^3 := by
    linarith only [sq_nonneg (t*B.φ z),pow_nonneg hp 3]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (pow_nonneg (base_pos z).le 3)) (show 0 ≤ kernelAt u z from (rowKernel_pos _).le)]

end BumpTest

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem log_shift_lower {x s : ℝ} (hs : -(1:ℝ)/2 ≤ s) (hx : 1+s ≤ x) :
    s - 2*s^2 ≤ Real.log x := by
  have hp : 0 < 1+s := by linarith only [hs]
  refine le_trans ?_ ((Real.one_sub_inv_le_log_of_pos hp).trans (Real.log_le_log hp hx))
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [sub_mul,sub_mul,inv_mul_cancel₀ hp.ne']
  linarith only [mul_nonneg (sq_nonneg s) (show 0 ≤ 2*s+1 by linarith only [hs])]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem signal_log_lower {x m J t : ℝ} (hJ : 0 < J) (hx : 0 < x)
    (hm : m ∈ Icc (0:ℝ) J) (ht : 0 < t) (hle : t ≤ 1/4)
    (h : J-t^2*J+3*t*m ≤ x) :
    3*t*(m/J) - 19*t^2 ≤ Real.log x - Real.log J := by
  have hp : 0 ≤ m/J := div_nonneg hm.1 hJ.le
  have hq : m/J ≤ 1 := (div_le_one hJ).mpr hm.2
  let s := 3*t*(m/J)-t^2
  have h₁ : -3*t ≤ s := by
    unfold s
    nlinarith [mul_nonneg ht.le hp]
  have h₂ : s ≤ 3*t := by
    unfold s
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hq)]
  have h₃ : -(1:ℝ)/2 ≤ s := by
    unfold s
    nlinarith [mul_nonneg ht.le hp]
  have h₄ : 1+s ≤ x/J := by
    rw [le_div_iff₀ hJ]
    unfold s
    field_simp
    linarith only [h]
  rw [← Real.log_div hx.ne' hJ.ne']
  refine le_trans ?_ (log_shift_lower h₃ h₄)
  have ht₂ : s^2 ≤ 9*t^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  unfold s at *
  linarith only [ht₂]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem mass_log_upper {x n J t : ℝ} (hJ : 0 < J) (hx : 0 < x)
    (h : x ≤ (1+11*t^2)*J+4*t*n) :
    Real.log x - Real.log J ≤ 11*t^2 + 4*t*(n/J) := by
  rw [← Real.log_div hx.ne' hJ.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hx hJ)).trans ?_
  field_simp
  linarith only [h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem BumpTest.variation (B : BumpTest K) {t : ℝ} (ht : 0 < t) (hle : t ≤ 1/4) :
    ∃ T : VolumeTest K, ∀ u : Row K, rowSq u = 1 →
      3*t*((B.response u-B.moment) / jointMass K) - 28*t^2 ≤ T.gain u := by
  have hJ := joint_pos K
  obtain ⟨N,hN,hc,hb⟩ := capture_crop B.supp (mul_pos (sq_pos_of_pos ht) hJ)
  let T := B.tilt t ht N hN
  refine ⟨T,fun u hu => ?_⟩
  have h₁ := signal_log_lower hJ (T.signal_pos u) (B.response_bounds hu) ht hle
    ((add_le_add_left (hb _ hu) _).trans (B.tilt_signal ht hN hc u))
  have h₂ := mass_log_upper hJ T.mass_pos (B.tilt_mass ht (by linarith) hN)
  rw [VolumeTest.gain,sub_div]
  linarith only [h₁,h₂,sq_nonneg t]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem uniform_test (K : Type) [RCLike K] {ε : ℝ} (hε : 0 < ε) :
    ∃ T : VolumeTest K, ∀ u, rowSq u = 1 → -ε ≤ T.gain u := by
  let B : BumpTest K := ⟨fun _ => 0,continuous_const,HasCompactSupport.zero,
    fun _ => ⟨le_rfl,zero_le_one⟩⟩
  let t := min (1/4 : ℝ) (ε/28)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨T,hT⟩ := B.variation ht (min_le_left _ _)
  have h : 28*t^2 ≤ ε := by
    nlinarith [show t ≤ 1/4 from min_le_left _ _, show t ≤ ε/28 from min_le_right _ _]
  refine ⟨T,fun u hu => le_trans ?_ (hT u hu)⟩
  have hm : B.moment = 0 := by simp [B,BumpTest.moment,BumpTest.testFn]
  have hr := div_nonneg (B.response_bounds hu).1 (joint_pos K).le
  rw [hm,sub_zero]
  linarith only [h,mul_nonneg ht.le hr]

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

structure Angular (ν : Measure (Row K)) : Prop where
  prob : IsProbabilityMeasure ν
  unit : ∀ᵐ u ∂ν, rowSq u = 1
  tests : ∀ T : VolumeTest K, ∫ u, T.gain u ∂ν ≤ 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
def kbar (ν : Measure (Row K)) (z : Mat K) := ∫ u, kernelAt u z ∂ν

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem kbar_cont (ν : Measure (Row K)) [IsFiniteMeasure ν] :
    Continuous (kbar ν) := by
  rw [continuous_iff_seqContinuous]
  intro s a ha
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (kernelAt_left (s n)).aestronglyMeasurable) (integrable_const _)
    (fun _ => Eventually.of_forall fun _ => kernel_bdd _ _)
  filter_upwards with u
  exact ((kernelAt_right u).tendsto _).comp ha

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem unit_integrable {ν : Measure (Row K)} [IsFiniteMeasure ν]
    (hu : ∀ᵐ u ∂ν, rowSq u = 1) {f : Row K → ℝ} (hf : Continuous f) :
    Integrable f ν := by
  obtain ⟨C,hC⟩ := (unit_compact K).exists_bound_of_continuousOn hf.continuousOn
  exact (integrable_const C).mono' hf.aestronglyMeasurable (hu.mono fun u h => hC _ h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem Angular.moment_bound {ν : Measure (Row K)} (h : Angular ν) (B : BumpTest K) :
    ∫ u, B.response u ∂ν ≤ B.moment := by
  have := h.prob
  have hi : Integrable B.response ν := unit_integrable h.unit (capture_cont B.test_int)
  by_contra! hlt
  let a := ((∫ u, B.response u ∂ν)-B.moment)/jointMass K
  have ha : 0 < a := div_pos (sub_pos.mpr hlt) (joint_pos K)
  let t := min (1/4:ℝ) (a/28)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨T,hT⟩ := B.variation ht (min_le_left _ _)
  have h₁ := (integral_mono_ae
    ((((hi.sub (integrable_const B.moment)).div_const (jointMass K)).const_mul (3*t)).sub
      (integrable_const (28*t^2)))
    (unit_integrable h.unit T.gain_cont) (h.unit.mono hT)).trans (h.tests T)
  simp only [Pi.sub_apply] at h₁
  have hj : Integrable (fun x => 3*t*((B.response x-B.moment)/jointMass K)) ν :=
    ((hi.sub (integrable_const B.moment)).div_const (jointMass K)).const_mul _
  rw [integral_sub hj
    (integrable_const _), integral_const_mul, integral_div, integral_sub hi (integrable_const _),
    integral_const, integral_const,probReal_univ,one_smul,one_smul] at h₁
  change 3*t*a - 28*t^2 ≤ 0 at h₁
  nlinarith [show t ≤ a/28 from min_le_right _ _]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem BumpTest.integral_response (B : BumpTest K) (ν : Measure (Row K))
    [IsFiniteMeasure ν] :
    ∫ u, B.response u ∂ν = ∫ z, B.testFn z * kbar ν z := by
  let f (u : Row K) (z : Mat K) := B.testFn z * kernelAt u z
  have hm : Continuous (Function.uncurry f) :=
    (B.cont_test.comp continuous_snd).mul kernelAt_cont
  have hi : Integrable (Function.uncurry f) (ν.prod volume) := by
    refine (B.test_int.norm.comp_snd ν).mono' hm.aestronglyMeasurable ?_
    filter_upwards with x
    change ‖B.testFn x.2 * kernelAt x.1 x.2‖ ≤ _
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (kernel_bdd _ _)
  change (∫ u, ∫ z, f u z ∂volume ∂ν) = _
  rw [integral_integral_swap hi]
  simp only [f,integral_const_mul,kbar]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem Angular.weighted {ν : Measure (Row K)} (h : Angular ν) (B : BumpTest K) :
    ∫ z, B.testFn z * (kbar ν z - base z) ≤ 0 := by
  have := h.prob
  have hi : Integrable (fun z => B.testFn z * kbar ν z) volume :=
    (B.cont_test.mul (kbar_cont ν)).integrable_of_hasCompactSupport B.supp_test.mul_right
  simp only [mul_sub,integral_sub hi B.moment_int,← B.integral_response]
  exact sub_nonpos.mpr (h.moment_bound B)

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
theorem Angular.bound {ν : Measure (Row K)} (h : Angular ν) (z : Mat K) :
    kbar ν z ≤ base z := by
  have := h.prob
  by_contra! hl
  obtain ⟨N,hN⟩ := exists_nat_ge (gram z)
  let F := fun x => kbar ν x - base x
  have hc : Continuous F := (kbar_cont ν).sub base_cont
  let g := fun x => min 1 (max 0 (F x))
  let B : BumpTest K :=
    { φ := fun x => crop N x * g x
      cont := (crop_cont N).mul (continuous_const.min (continuous_const.max hc))
      supp := HasCompactSupport.mul_right (crop_supp N)
      bounds := fun x => ⟨mul_nonneg (crop_bounds N _).1
        (le_min zero_le_one (le_max_left _ _)), (mul_le_of_le_one_right (crop_bounds N x).1
          (min_le_left _ _)).trans (crop_bounds N _).2⟩ }
  have hnn : 0 ≤ (fun x => B.testFn x * F x) := by
    intro x
    rcases le_total 0 (F x) with hp|hp
    · exact mul_nonneg (B.test_nn _) hp
    change 0 ≤ B.testFn x * F x
    simp [BumpTest.testFn,B,g,max_eq_left hp]
  have hp : 0 < F z := sub_pos.mpr hl
  have hz : B.testFn z * F z ≠ 0 := by
    have hg : 0 < g z := lt_min one_pos (lt_max_of_lt_right hp)
    exact (mul_pos (mul_pos (pow_pos (base_pos _) _)
      (mul_pos (show 0 < crop N z by rw [crop_eq hN]; exact one_pos) hg)) hp).ne'
  have ht := B.cont_test.mul hc
  exact (h.weighted B).not_gt (integral_pos_of_integrable_nonneg_nonzero ht
    (ht.integrable_of_hasCompactSupport B.supp_test.mul_right) hnn hz)

end Erdos89.Pencil

end
end
