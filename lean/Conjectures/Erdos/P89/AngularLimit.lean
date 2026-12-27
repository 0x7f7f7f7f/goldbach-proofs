import Mathlib
import Conjectures.Erdos.P89.SharpIntegral

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- AngularLimit -/
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def ratioDir (u : Row K) : K := u.2 / u.1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def rootRad (v : K) := (Real.sqrt (1+‖v‖^2) ^ dim K)⁻¹

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ratioDir_meas : Measurable (ratioDir (K:=K)) := by unfold ratioDir; fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ratioDir_cont {u : Row K} (h : u.1 ≠ 0) :
    ContinuousAt ratioDir u := continuous_snd.continuousAt.div continuous_fst.continuousAt h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rootRad_cont : Continuous (rootRad (K:=K)) := by
  unfold rootRad
  have hc : Continuous (fun v : K => Real.sqrt (1+‖v‖^2) ^ dim K) := by fun_prop
  exact hc.inv₀ (fun _ => by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rootRad_pos (v : K) : 0 < rootRad v := by unfold rootRad; positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rootRad_sq (v : K) : rootRad v ^ 2 = ((1+‖v‖^2)^dim K)⁻¹ := by
  unfold rootRad
  rw [inv_pow,← pow_mul,mul_comm (dim K),pow_mul,Real.sq_sqrt (by positivity)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rootRad_unit {u : Row K} (hu : rowSq u = 1) (h : u.1 ≠ 0) :
    rootRad (ratioDir u) = ‖u.1‖ ^ dim K := by
  have hp := norm_pos_iff.mpr h
  have he : 1+‖ratioDir u‖^2 = (‖u.1‖^2)⁻¹ := by
    rw [ratioDir,norm_div,div_pow]
    field_simp
    exact hu
  rw [rootRad,he,Real.sqrt_inv,Real.sqrt_sq hp.le,inv_pow,inv_inv]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rootRad_int (K : Type) [RCLike K] :
    Integrable (fun v : K => rootRad v^2) volume := by
  simp only [rootRad_sq]
  have hi := integrable_rpow_neg_one_add_norm_sq (E:=K) (μ:=volume) (r:=2*beta K)
    (show beta K < 2 * beta K by linarith [beta_pos K])
  have he (v : K) : (1+‖v‖^2)^(-(2*beta K)/2) = ((1+‖v‖^2)^dim K)⁻¹ := by
    rw [show -(2*beta K)/2 = -beta K by ring,Real.rpow_neg (by positivity),beta,Real.rpow_natCast]
  simpa only [he] using hi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def angularMass (K : Type) [RCLike K] := ∫⁻ v : K, radial (dim K) v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem radial_root (v : K) : radial (dim K) v = ENNReal.ofReal (rootRad v ^ 2) := by
  rw [rootRad_sq,radial]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem angularMass_reg (K : Type) [RCLike K] : Regular (angularMass K) := by
  have hp := integral_pos_of_integrable_nonneg_nonzero (rootRad_cont.pow 2) (rootRad_int K)
    (fun _ => sq_nonneg _) (x:=0) (pow_ne_zero _ (rootRad_pos 0).ne')
  unfold angularMass
  simp only [radial_root]
  rw [← ofReal_integral_eq_lintegral_ofReal (rootRad_int K) (Eventually.of_forall fun x =>
    sq_nonneg _)]
  exact ⟨ENNReal.ofReal_pos.mpr hp,ENNReal.ofReal_lt_top⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem base_sqrt (z : Mat K) : base z = (Real.sqrt (gram z) ^ dim K)⁻¹ := by
  rw [base,Real.rpow_neg (gram_pos z).le,show beta K/2=1/2*beta K by ring,
    Real.rpow_mul_natCast (gram_pos z).le,Real.sqrt_eq_rpow]

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Angular.lbound {ν : Measure (Row K)} (h : Angular ν) (z : Mat K) :
    ∫⁻ u, ENNReal.ofReal (kernelAt u z) ∂ν ≤ ENNReal.ofReal (base z) := by
  have := h.prob
  have hi := (integrable_const (μ:=ν) (1:ℝ)).mono' (kernelAt_left z).aestronglyMeasurable
    (Eventually.of_forall fun u => kernel_bdd u z)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun u => (rowKernel_pos _).le)]
  exact ENNReal.ofReal_le_ofReal (h.bound z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem base_column_bound (z : Mat K) {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hz : r^2 * a ≤ gram z) : r^dim K * base z ≤ (Real.sqrt a ^ dim K)⁻¹ := by
  have hs := Real.sqrt_le_sqrt hz
  rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hr.le] at hs
  have h := pow_le_pow_left₀ (mul_nonneg hr.le (Real.sqrt_nonneg _)) hs (dim K)
  rw [mul_pow] at h
  rw [base_sqrt]
  have hp := gram_pos z
  field_simp
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Angular.nonvertical {ν : Measure (Row K)} (h : Angular ν) :
    ∀ᵐ u ∂ν, u.1 ≠ 0 := by
  have hn : dim K ≠ 0 := by rcases dim_cases K with h | h <;> omega
  rw [ae_iff]
  simp only [ne_eq,not_not]
  apply le_bot_iff.mp
  have hl := ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop (α:=ℝ) hn))
  rw [ENNReal.ofReal_zero] at hl
  apply ge_of_tendsto hl
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  let z : Mat K := (0,(↑r,0))
  have hb : r^2 * 1 ≤ gram z := by
    simp only [z,gram,rowSq,Prod.fst_zero,Prod.snd_zero,norm_zero,RCLike.norm_ofReal,sq_abs]
    linarith [sq_nonneg ‖area (0:Row K) ((↑r:K),0)‖]
  have hh := base_column_bound z hr zero_lt_one hb
  simp only [Real.sqrt_one,one_pow,inv_one] at hh
  have hu : base z ≤ (r^dim K)⁻¹ := by
    rw [← one_div,le_div_iff₀ (by positivity),mul_comm]; exact hh
  refine le_trans ?_ ((h.lbound z).trans (ENNReal.ofReal_le_ofReal hu))
  rw [← setLIntegral_one]
  apply le_trans _ (setLIntegral_le_lintegral (s:={u : Row K | u.1 = 0}) _)
  apply setLIntegral_mono (kernelAt_left z).measurable.ennreal_ofReal
  intro u hu
  change u.1 = 0 at hu
  simp [kernelAt,normalRow,hu,z,rowKernel,rowSq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def column (r : ℝ) (v : K) : Mat K := ((↑r,0),(↑r*v,0))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem base_column {r : ℝ} (hr : 0 < r) (v : K) :
    r^dim K * base (column r v) ≤ rootRad v := by
  apply base_column_bound _ hr (by positivity)
  simp only [gram,rowSq,column,area_apply,zero_mul,mul_zero,sub_zero,norm_zero,norm_mul,
    RCLike.norm_ofReal,mul_pow,sq_abs]
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem kernel_column (r : ℝ) (v : K) (u : Row K) :
    ENNReal.ofReal (kernelAt u (column r v)) =
      radial (dim K) ((↑r:K) * (u.1*v-u.2)) := by
  have he : normalRow u (column r v) = ((↑r:K)*(u.1*v-u.2),0) := by
    ext1 <;> simp [normalRow,column]
    ring
  rw [kernelAt,he,rowKernel,Real.rpow_neg (add_nonneg zero_le_one (rowSq_nn _)),beta,Real.rpow_natCast,radial]
  simp [rowSq]

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def ray (r : ℝ) (u : Row K) (v : K) :=
  ENNReal.ofReal (r^dim K * rootRad v) * radial (dim K) ((↑r:K)*(u.1*v-u.2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ray_meas (r : ℝ) : Measurable (Function.uncurry (ray (K:=K) r)) := by
  unfold Function.uncurry ray radial
  have hr := (rootRad_cont (K:=K)).measurable
  fun_prop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Angular.ray_bound {ν : Measure (Row K)} (h : Angular ν)
    {r : ℝ} (hr : 0 < r) (v : K) :
    ∫⁻ u, ray r u v ∂ν ≤ radial (dim K) v := by
  simp only [ray,← kernel_column]
  rw [lintegral_const_mul _ (kernelAt_left _).measurable.ennreal_ofReal,radial_root]
  refine le_trans (mul_le_mul_right (h.lbound _) _) ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hr.le _) (rootRad_pos v).le),sq,
    mul_right_comm]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (base_column hr v) (rootRad_pos _).le)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Angular.lray {ν : Measure (Row K)} (h : Angular ν)
    {r : ℝ} (hr : 0 < r) (s : Set K) :
    ∫⁻ u, ∫⁻ v in s, ray r u v ∂volume ∂ν ≤ ∫⁻ v in s, radial (dim K) v := by
  have := h.prob
  rw [lintegral_lintegral_swap (ray_meas r).aemeasurable]
  exact lintegral_mono (h.ray_bound hr)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def zoom (r : ℝ) (u : Row K) (x : K) :=
  ratioDir u + ((↑r:K)*u.1)⁻¹*x

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem zoom_tendsto (u : Row K) (x : K) :
    Tendsto (fun r => zoom r u x) atTop (𝓝 (ratioDir u)) := by
  have ht : Tendsto (fun r : ℝ => (↑r:K)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,RCLike.ofReal_inv,RCLike.ofReal_zero] using
      (RCLike.continuous_ofReal (K:=K)).continuousAt.tendsto.comp
        (tendsto_inv_atTop_zero (𝕜:=ℝ))
  simpa only [zoom,mul_inv,zero_mul,add_zero] using
    (tendsto_const_nhds (x:=ratioDir u)).add ((ht.mul (tendsto_const_nhds
      (x:=u.1⁻¹))).mul (tendsto_const_nhds (x:=x)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem zoom_volume {r : ℝ} (hr : 0 < r) {u : Row K} (hu : u.1 ≠ 0) :
    MeasurePreserving (zoom r u)
      (ENNReal.ofReal (((r*‖u.1‖)⁻¹)^dim K) • volume) volume := by
  have h := (measurePreserving_add_left (volume : Measure K) (ratioDir u)).comp
    (mul_preserves ((↑r:K)*u.1)⁻¹ (inv_ne_zero (mul_ne_zero
      (RCLike.ofReal_ne_zero.mpr hr.ne') hu)))
  rwa [norm_inv,norm_mul,RCLike.norm_ofReal,abs_of_pos hr] at h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem zoom_ray {r : ℝ} (hr : 0 < r) {u : Row K} (hu : u.1 ≠ 0) (x : K) :
    ENNReal.ofReal (((r*‖u.1‖)⁻¹)^dim K) * ray r u (zoom r u x) =
      ENNReal.ofReal (((‖u.1‖^dim K)⁻¹)*rootRad (zoom r u x)) * radial (dim K) x := by
  have hn : (↑r:K) ≠ 0 := RCLike.ofReal_ne_zero.mpr hr.ne'
  have he : (↑r:K)*(u.1*zoom r u x-u.2) = x := by
    unfold zoom ratioDir
    field_simp
    ring
  rw [ray,he,← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [inv_pow,mul_pow]
  field_simp

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem zoom_tendsto_ray {u : Row K} (hu : rowSq u = 1) (hn : u.1 ≠ 0)
    {s : Set K} (hs : IsOpen s) (hm : ratioDir u ∈ s) (x : K) :
    Tendsto (fun r : ℝ => ENNReal.ofReal (((r*‖u.1‖)⁻¹)^dim K) *
      s.indicator (ray r u) (zoom r u x)) atTop (𝓝 (radial (dim K) x)) := by
  have hh := (tendsto_const_nhds (x:=(‖u.1‖^dim K)⁻¹)).mul
    ((rootRad_cont.tendsto _).comp (zoom_tendsto u x))
  rw [rootRad_unit hu hn,inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))] at hh
  have ht := ENNReal.Tendsto.mul_const (b:=radial (dim K) x) (ENNReal.tendsto_ofReal hh)
    (Or.inl (by simp))
  rw [ENNReal.ofReal_one,one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ),(zoom_tendsto u x).eventually (hs.mem_nhds hm)]
    with r hr hr'
  rw [indicator_of_mem hr',zoom_ray hr hn]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ray_lower {u : Row K} (hu : rowSq u = 1) (hn : u.1 ≠ 0)
    {s : Set K} (hs : IsOpen s) (hm : ratioDir u ∈ s) :
    angularMass K ≤ liminf (fun r => ∫⁻ v in s, ray r u v) atTop := by
  let f := fun (r : ℝ) (x : K) => ENNReal.ofReal (((r*‖u.1‖)⁻¹)^dim K) *
      s.indicator (ray r u) (zoom r u x)
  have hf (r : ℝ) : Measurable (s.indicator (ray r u)) :=
    ((ray_meas r).comp (measurable_const.prodMk measurable_id)).indicator hs.measurableSet
  have hz (r : ℝ) : Measurable (zoom r u) := by unfold zoom; fun_prop
  have he : ∀ᶠ r in atTop, (∫⁻ x, f r x) = ∫⁻ v in s, ray r u v := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [← lintegral_indicator hs.measurableSet,← (zoom_volume hr hn).lintegral_comp (hf r),
      lintegral_smul_measure,smul_eq_mul,← lintegral_const_mul _ (show Measurable (fun x => s.indicator (ray r u) (zoom r u x)) from (hf r).comp (hz r))]
  rw [← liminf_congr he]
  refine le_trans ?_ (lintegral_liminf_le (f:=f)
    (fun r => measurable_const.mul ((hf r).comp (hz r))))
  exact lintegral_mono (fun x => (zoom_tendsto_ray hu hn hs hm x).liminf_eq.ge)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Angular.ratio_open {ν : Measure (Row K)} (h : Angular ν)
    {s : Set K} (hs : IsOpen s) :
    angularMass K * ν.map ratioDir s ≤ ∫⁻ v in s, radial (dim K) v := by
  have := h.prob
  rw [Measure.map_apply ratioDir_meas hs.measurableSet,← setLIntegral_const,
    ← lintegral_indicator (ratioDir_meas hs.measurableSet)]
  have hm (r : ℝ) : Measurable (fun u : Row K => ∫⁻ v in s, ray r u v) :=
    (ray_meas r).lintegral_prod_right
  refine le_trans ?_ ((lintegral_liminf_le (μ:=ν) (u:=atTop) hm).trans
    (le_trans (liminf_le_limsup (f:=atTop)) (limsup_le_of_le (h:=?_))))
  · refine lintegral_mono_ae ?_
    filter_upwards [h.unit,h.nonvertical] with u hu hn
    by_cases hx : ratioDir u ∈ s
    · rw [indicator_of_mem (mem_preimage.mpr hx)]
      exact ray_lower hu hn hs hx
    rw [indicator_of_notMem (show u ∉ ratioDir ⁻¹' s from hx)]
    exact bot_le
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact h.lray hr s

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def dirMass (K : Type) [RCLike K] : Measure K :=
  volume.withDensity (radial (dim K))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def standardDir (K : Type) [RCLike K] : Measure K :=
  (angularMass K)⁻¹ • dirMass K

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem dirMass_univ (K : Type) [RCLike K] : dirMass K univ = angularMass K := by
  rw [dirMass,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
instance dirMass_fin (K : Type) [RCLike K] : IsFiniteMeasure (dirMass K) :=
  ⟨by rw [dirMass_univ]; exact (angularMass_reg K).2⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
instance standardDir_prob (K : Type) [RCLike K] : IsProbabilityMeasure (standardDir K) :=
  ⟨by rw [standardDir,Measure.smul_apply,smul_eq_mul,dirMass_univ,
    ENNReal.inv_mul_cancel (angularMass_reg K).1.ne' (angularMass_reg K).2.ne]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Angular.standard {ν : Measure (Row K)} (h : Angular ν) :
    ν.map ratioDir = standardDir K := by
  have := h.prob
  have := map_prob h.prob ratioDir_meas
  apply Measure.eq_of_le_of_measure_univ_eq _ (by simp)
  refine Measure.le_iff.mpr (fun s _ => ?_)
  rw [s.measure_eq_iInf_isOpen (standardDir K)]
  refine le_iInf fun U => le_iInf fun hs => le_iInf fun hU =>
    (measure_mono hs).trans ?_
  rw [standardDir,Measure.smul_apply,smul_eq_mul,dirMass,withDensity_apply _ hU.measurableSet]
  have hh := mul_le_mul_right (h.ratio_open hU) (angularMass K)⁻¹
  rwa [ENNReal.inv_mul_cancel_left (angularMass_reg K).1.ne' (angularMass_reg K).2.ne] at hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def joinWt (u v : Row K) : ℝ := ‖area u v‖^(2 * dim K)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def unitDir (s : K) : Row K := (Real.sqrt (1+‖s‖^2))⁻¹ • ((1,s) : Row K)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def slopeWt (z : Row K) := joinWt (unitDir z.1) (unitDir z.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem unitDir_sq (s : K) : rowSq (unitDir s) = 1 := by
  rw [unitDir,rowSq_smul,inv_pow,Real.sq_sqrt (by positivity)]
  simp only [rowSq,norm_one,one_pow]
  exact inv_mul_cancel₀ (by positivity)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem ratio_unitDir (s : K) : ratioDir (unitDir s) = s := by
  have hp : 0 < Real.sqrt (1+‖s‖^2) := by positivity
  simp only [ratioDir,unitDir,Prod.smul_fst,Prod.smul_snd,RCLike.real_smul_eq_coe_mul,
    mul_one,RCLike.ofReal_inv]
  have hn := RCLike.ofReal_ne_zero (K:=K) |>.mpr hp.ne'
  field_simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem unitDir_cont : Continuous (unitDir (K:=K)) := by
  have hh : Continuous (fun s : K => (Real.sqrt (1+‖s‖^2))⁻¹) :=
    Continuous.inv₀ (by fun_prop) (fun _ => by positivity)
  exact hh.smul (continuous_const.prodMk continuous_id)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem slopeWt_cont : Continuous (slopeWt (K:=K)) := by
  unfold slopeWt joinWt
  simp only [area_apply]
  have hs : Continuous (fun z : Row K => unitDir z.1) := unitDir_cont.comp continuous_fst
  have ht : Continuous (fun z : Row K => unitDir z.2) := unitDir_cont.comp continuous_snd
  exact ((hs.fst.mul ht.snd).sub (hs.snd.mul ht.fst)).norm.pow _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem joinWt_nn (u v : Row K) : 0 ≤ joinWt u v := pow_nonneg (norm_nonneg _) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem joinWt_le {u v : Row K} (hu : rowSq u = 1) (hv : rowSq v = 1) :
    joinWt u v ≤ 1 := by
  have h := turn_size u v
  rw [hu,hv,one_mul,rowSq,turn_snd] at h
  have hh : ‖area u v‖ ≤ 1 := by nlinarith [sq_nonneg ‖(turn u v).1‖]
  exact pow_le_one₀ (norm_nonneg _) hh

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem slopeWt_le (z : Row K) : slopeWt z ≤ 1 :=
  joinWt_le (unitDir_sq _) (unitDir_sq _)

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem slopeWt_formula (z : Row K) :
    slopeWt z = ‖z.1-z.2‖^(2*dim K) * (rootRad z.1 ^ 2 * rootRad z.2 ^ 2) := by
  let a := (Real.sqrt (1+‖z.1‖^2))⁻¹
  let b := (Real.sqrt (1+‖z.2‖^2))⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have he : area (unitDir z.1) (unitDir z.2) = (a:K)*(b:K)*(z.2-z.1) := by
    simp only [area_apply,unitDir,Prod.smul_fst,Prod.smul_snd,RCLike.real_smul_eq_coe_mul,a,b]
    ring
  rw [slopeWt,joinWt,he,norm_mul,norm_mul,RCLike.norm_ofReal,RCLike.norm_ofReal,
    abs_of_pos ha,abs_of_pos hb,norm_sub_rev,mul_pow,mul_pow]
  rw [mul_comm 2 (dim K),pow_mul a,pow_mul b]
  simp only [a,b,inv_pow,rootRad]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem slopeWt_enn (z : Row K) :
    ENNReal.ofReal (slopeWt z) = jac z.1 z.2 *
      (radial (dim K) z.1 * radial (dim K) z.2) := by
  rw [slopeWt_formula,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (sq_nonneg _),
    jac,radial_root,radial_root]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem radial_double (s : K) :
    radial (2*dim K) s = radial (dim K) s ^ 2 := by
  rw [radial,radial,mul_comm 2,pow_mul,← inv_pow,ENNReal.ofReal_pow (by positivity)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def pairLaw (μ : Measure K) (a : ℝ) :=
  (μ.prod μ).withDensity (fun z => ENNReal.ofReal (a * slopeWt z))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def pairFactor (K : Type) [RCLike K] :=
  ENNReal.ofReal (beta K+1) * ((angularMass K)⁻¹ * (angularMass K)⁻¹)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pairFactor_reg (K : Type) [RCLike K] : Regular (pairFactor K) := by
  have hr := (angularMass_reg K).inv
  exact Regular.mul ⟨ENNReal.ofReal_pos.mpr (by linarith [beta_pos K]),ENNReal.ofReal_lt_top⟩
    (hr.mul hr)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pair_standard (K : Type) [RCLike K] :
    pairLaw (standardDir K) (beta K+1) = reference K (pairFactor K) := by
  have hr : Measurable (radial (K:=K) (dim K)) := by unfold radial; fun_prop
  have hm : Measurable (fun z : Row K => ENNReal.ofReal ((beta K+1)*slopeWt z)) :=
    (measurable_const.mul slopeWt_cont.measurable).ennreal_ofReal
  unfold pairLaw standardDir
  rw [Measure.prod_smul_left,Measure.prod_smul_right,dirMass,prod_withDensity hr hr,
    withDensity_smul_measure,withDensity_smul_measure,
    ← withDensity_mul _ (show Measurable (fun z : Row K => radial (dim K) z.1 * radial (dim K) z.2) from (hr.comp measurable_fst).mul (hr.comp measurable_snd)) hm,
    ← withDensity_smul' _ _ (angularMass_reg K).inv.2.ne,
    ← withDensity_smul' _ _ (angularMass_reg K).inv.2.ne]
  unfold reference
  apply withDensity_congr_ae
  filter_upwards with z
  simp only [Pi.smul_apply,smul_eq_mul,Pi.mul_apply,slopePair,pairFactor,
    ENNReal.ofReal_mul (show 0 ≤ beta K+1 by linarith [beta_pos K]),slopeWt_enn,radial_double]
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
set_option maxHeartbeats 450000 in
theorem weak_of_integrals {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] {m : ℕ → Measure X} {μ : Measure X}
    (hm : ∀ i, IsProbabilityMeasure (m i))
    (h : ∀ f : BoundedContinuousFunction X ℝ,
      Tendsto (fun i => ∫ x, f x ∂m i) atTop (𝓝 (∫ x, f x ∂μ))) :
    Weak atTop m μ := by
  have hp : IsProbabilityMeasure μ := by
    have ht := h 1
    have : ∀ i, IsProbabilityMeasure (m i) := hm
    change Tendsto (fun i => ∫ _ : X, (1:ℝ) ∂m i) atTop (𝓝 (∫ _ : X, (1:ℝ) ∂μ)) at ht
    simp only [integral_const,smul_eq_mul,mul_one,
      probReal_univ] at ht
    exact ⟨(ENNReal.toReal_eq_one_iff _).mp (tendsto_nhds_unique ht tendsto_const_nhds)⟩
  exact ⟨hm,hp,ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr h⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pair_integral (μ : Measure K) {a : ℝ} (ha : 0 ≤ a) (f : Row K → ℝ) :
    ∫ z, f z ∂pairLaw μ a = a * ∫ z, slopeWt z * f z ∂μ.prod μ := by
  have hm : Measurable (fun z : Row K => ENNReal.ofReal (a*slopeWt z)) :=
    (measurable_const.mul slopeWt_cont.measurable).ennreal_ofReal
  rw [pairLaw,integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (mul_nonneg ha (show 0 ≤ slopeWt z from joinWt_nn _ _)),smul_eq_mul,mul_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Weak.pair {μ : ℕ → Measure K} {P : Measure K} (h : Weak atTop μ P)
    {a : ℕ → ℝ} {b : ℝ} (ha : ∀ i, 0 ≤ a i) (ht : Tendsto a atTop (𝓝 b))
    (hp : ∀ i, IsProbabilityMeasure (pairLaw (μ i) (a i))) :
    Weak atTop (fun i => pairLaw (μ i) (a i)) (pairLaw P b) := by
  apply weak_of_integrals hp
  intro f
  have hb := ge_of_tendsto ht (Eventually.of_forall ha)
  have hf (z : Row K) : ‖slopeWt z * f z‖ ≤ ‖f‖ := by
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ slopeWt z from joinWt_nn _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (slopeWt_le _)).trans (f.norm_coe_le_norm _)
  let F := BoundedContinuousFunction.ofNormedAddCommGroup (fun z => slopeWt z * f z)
    (slopeWt_cont.mul f.continuous) ‖f‖ hf
  simp only [pair_integral _ (ha _),pair_integral _ hb]
  exact ht.mul ((h.prod h).test F)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Weak.test_on_unit {μ : ℕ → Measure (Row K)} {P : Measure (Row K)}
    (h : Weak atTop μ P) (hu : ∀ i, ∀ᵐ z ∂μ i, rowSq z = 1)
    {f : Row K → ℝ} (hf : Continuous f) :
    Tendsto (fun i => ∫ z, f z ∂μ i) atTop (𝓝 (∫ z, f z ∂P)) := by
  obtain ⟨C,hC⟩ := (unit_compact K).exists_bound_of_continuousOn hf.continuousOn
  have hp : 0 ≤ C := (norm_nonneg _).trans (hC (1,0) (by simp [rowSq]))
  let g := fun z => max (-C) (min C (f z))
  have hg : Continuous g := continuous_const.max (continuous_const.min hf)
  have hb (z : Row K) : ‖g z‖ ≤ C := by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have he (q : Measure (Row K)) (hu' : ∀ᵐ z ∂q, rowSq z = 1) :
      (∫ z, g z ∂q) = ∫ z, f z ∂q := by
    apply integral_congr_ae
    filter_upwards [hu'] with z hz
    have hh := abs_le.mp (hC z hz)
    exact (congrArg (max (-C)) (min_eq_right hh.2)).trans (max_eq_right hh.1)
  have ht : Tendsto (fun i => ∫ z, g z ∂μ i) atTop (𝓝 (∫ z, g z ∂P)) :=
    h.test (BoundedContinuousFunction.ofNormedAddCommGroup g hg C hb)
  have hP : ∀ᵐ z ∂P, rowSq z = 1 := h.support (unit_compact K).isClosed (Eventually.of_forall hu)
  simpa only [he _ hP,he _ (hu _)] using ht

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def VolumeTest.value (T : VolumeTest K) (s : K) := T.gain (unitDir s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def SharpTests (m : ℕ → Measure K) :=
  ∀ T : VolumeTest K, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∫ s, T.value s ∂m i ≤ ε

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem SharpTests.angular {m : ℕ → Measure K}
    (h : SharpTests m) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {P : Measure (Row K)} (hw : Weak atTop (fun i => (m (φ i)).map unitDir) P) :
    Angular P := by
  have hu (i : ℕ) : ∀ᵐ z ∂(m (φ i)).map unitDir, rowSq z = 1 := by
    rw [ae_map_iff unitDir_cont.measurable.aemeasurable (unit_compact K).measurableSet]
    exact Eventually.of_forall unitDir_sq
  refine ⟨hw.limit,hw.support (unit_compact K).isClosed (Eventually.of_forall hu),?_⟩
  intro T
  by_contra! hpos
  have hl := hw.test_on_unit hu T.gain_cont
  have hn := hφ.eventually (h T _ (half_pos hpos))
  obtain ⟨i,hi,hi'⟩ := (hn.and (hl.eventually_const_lt (half_lt_self hpos))).exists
  rw [integral_map unitDir_cont.measurable.aemeasurable T.gain_cont.aestronglyMeasurable] at hi'
  exact hi'.not_ge hi

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem SharpTests.converge {m : ℕ → Measure K} (h : SharpTests m)
    (hp : ∀ i, IsProbabilityMeasure (m i)) :
    Weak atTop m (standardDir K) := by
  refine ⟨hp,inferInstance,tendsto_of_subseq_tendsto ?_⟩
  intro ns hns
  obtain ⟨P,ms,hms,hw⟩ := weak_subseq
    (fun i => map_prob (hp (ns i)) unitDir_cont.measurable) (unit_compact K) (by
      intro i
      simp only [mem_ofPred_eq]
      rw [ae_map_iff unitDir_cont.measurable.aemeasurable (unit_compact K).measurableSet]
      exact Eventually.of_forall unitDir_sq)
  have ha := h.angular (hns.comp hms.tendsto_atTop) hw
  have hl := hw.map ratioDir_meas (ha.nonvertical.mono fun _ hx => ratioDir_cont hx)
  have he : ratioDir ∘ unitDir (K:=K) = id := funext ratio_unitDir
  simp only [Function.comp_apply,Measure.map_map ratioDir_meas unitDir_cont.measurable,he,
    Measure.map_id,ha.standard] at hl
  exact ⟨ms,hl.tendsto⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem SharpTests.pair_limit {m μ : ℕ → Measure K} (h : SharpTests m)
    (hp : ∀ i, IsProbabilityMeasure (m i)) (hp' : ∀ i, IsProbabilityMeasure (μ i))
    (hb : Below atTop m μ) {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i)
    (ht : Tendsto a atTop (𝓝 (beta K+1)))
    (hm : ∀ i, IsProbabilityMeasure (pairLaw (μ i) (a i))) :
    Weak atTop (fun i => pairLaw (μ i) (a i)) (reference K (pairFactor K)) := by
  rw [← pair_standard]
  exact ((h.converge hp).of_below hb hp').pair ha ht hm

end Erdos89.Pencil

end
end


/- BalanceEstimate -/
section
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

variable {Ω : Type*}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def gaugeQ (b : K) (r : ℝ) (t : K) := r + r⁻¹ * ‖t-b‖^2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def gaugeZ (b : K) (r : ℝ) (t : K) := r - r⁻¹ * ‖t-b‖^2
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def gaugeX (b t : K) := 2 * RCLike.re (t-b)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def gaugeY (b t : K) := 2 * RCLike.im (t-b)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem gaugeQ_ge (b : K) {r : ℝ} (hr : 0 < r) (t : K) : r ≤ gaugeQ b r t :=
  le_add_of_nonneg_right (mul_nonneg (inv_pos.mpr hr).le (sq_nonneg _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem gaugeQ_pos (b : K) {r : ℝ} (hr : 0 < r) (t : K) : 0 < gaugeQ b r t :=
  hr.trans_le (gaugeQ_ge _ hr _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem gaugeQ_shift (b : K) {r : ℝ} (hr : 0 < r) (t : K) :
    gaugeQ b r t = r * (1+‖r⁻¹ • (t-b)‖^2) := by
  rw [gaugeQ,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  field_simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem gauge_pair (b : K) {r : ℝ} (hr : 0 < r) (t u : K) :
    2*‖t-u‖^2 = gaugeQ b r t * gaugeQ b r u - gaugeX b t * gaugeX b u -
      gaugeY b t * gaugeY b u - gaugeZ b r t * gaugeZ b r u := by
  simp only [gaugeQ,gaugeX,gaugeY,gaugeZ,RCLike.norm_sq_eq_def,map_sub]
  field_simp
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem gauge_light (b : K) {r : ℝ} (hr : 0 < r) (t : K) :
    gaugeQ b r t ^ 2 = gaugeX b t ^ 2 + gaugeY b t ^ 2 + gaugeZ b r t ^ 2 := by
  have h := gauge_pair b hr t t
  rw [sub_self,norm_zero] at h
  linarith only [h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem shift_identity (b v t : K) (r x : ℝ) :
    gaugeQ (b+x•v) r t =
      gaugeQ b r t + r⁻¹ * (-2 * RCLike.re (conj v * (t-b)) * x + ‖v‖^2 * x^2) := by
  simp only [gaugeQ,RCLike.norm_sq_eq_def,map_sub,map_add,RCLike.smul_re,RCLike.smul_im,
    RCLike.mul_re,RCLike.conj_re,RCLike.conj_im]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem gauge_deriv (b v t : K) (r : ℝ) :
    HasDerivAt (fun x : ℝ => gaugeQ (b+x•v) r t)
      (-r⁻¹ * (2 * RCLike.re (conj v * (t-b)))) 0 := by
  simp only [shift_identity]
  convert! (hasDerivAt_const (0:ℝ) (gaugeQ b r t)).add
    ((((hasDerivAt_id' (0:ℝ)).const_mul (-2 * RCLike.re (conj v * (t-b)))).add
      (((hasDerivAt_id' (0:ℝ)).fun_pow 2).const_mul (‖v‖^2))).const_mul r⁻¹) using 1
  norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem scale_deriv (b t : K) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => gaugeQ b x t) (r⁻¹ * gaugeZ b r t) r := by
  convert! (hasDerivAt_id' r).add
    (((hasDerivAt_id' r).inv hr.ne').mul_const (‖t-b‖^2)) using 1
  unfold gaugeZ
  field_simp
  ring

structure Cloud (Ω : Type*) (K : Type) where
  s : Finset Ω
  w : Ω → ℝ
  t : Ω → K

namespace Cloud

variable (C : Cloud Ω K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def total (f : K → ℝ) := ∑ i ∈ C.s, C.w i * f (C.t i)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def cost (b : K) (r : ℝ) := C.total (fun t => gaugeQ b r t ^ dim K)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def pairCost := C.total (fun t => C.total (fun u => ‖t-u‖^(2*dim K)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Optimal (b : K) (r : ℝ) :=
  ∀ b' : K, ∀ r' : ℝ, 0 < r' → C.cost b r ≤ C.cost b' r'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Balanced (b : K) (r : ℝ) :=
  C.total (fun t => gaugeQ b r t ^ (dim K-1) * gaugeX b t) = 0 ∧
  C.total (fun t => gaugeQ b r t ^ (dim K-1) * gaugeY b t) = 0 ∧
  C.total (fun t => gaugeQ b r t ^ (dim K-1) * gaugeZ b r t) = 0

end Cloud

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

variable {Ω : Type*}

namespace Cloud

variable {C : Cloud Ω K} {b : K} {r : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem total_deriv_zero {f : K → ℝ → ℝ} {g : K → ℝ} {a d : ℝ}
    (hd : d ≠ 0) (h : IsLocalMin (fun x => C.total (fun t => f t x ^ dim K)) a)
    (hf : ∀ t, HasDerivAt (f t) (d * g t) a) :
    C.total (fun t => f t a ^ (dim K-1) * g t) = 0 := by
  have ht := h.hasDerivAt_eq_zero (HasDerivAt.fun_sum (u:=C.s)
    (fun i _ => ((hf (C.t i)).fun_pow (dim K)).const_mul (C.w i)))
  apply (mul_eq_zero.mp (show beta K * d * C.total
    (fun t => f t a ^ (dim K-1) * g t) = 0 from ?_)).resolve_left
    (mul_ne_zero (beta_pos K).ne' hd)
  rw [← ht,total,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold beta
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Optimal.balanced (h : C.Optimal b r) (hr : 0 < r) : C.Balanced b r := by
  have hs (v : K) :
      C.total (fun t => gaugeQ b r t ^ (dim K-1) * (2 * RCLike.re (conj v * (t-b)))) = 0 := by
    have hm : IsLocalMin (fun x : ℝ => C.cost (b+x•v) r) 0 := by
      filter_upwards with x
      simp only [zero_smul,add_zero]
      exact h _ _ hr
    simpa only [zero_smul,add_zero] using
      (total_deriv_zero (C:=C) (f:=fun t x => gaugeQ (b+x•v) r t)
        (g:=fun t => 2 * RCLike.re (conj v * (t-b)))
        (neg_ne_zero.mpr (inv_ne_zero hr.ne')) hm (fun t => gauge_deriv b v t r))
  refine ⟨?_,?_,?_⟩
  · simpa only [gaugeX,map_one,one_mul] using hs 1
  · simpa only [gaugeY,RCLike.conj_I,neg_mul,map_neg,RCLike.I_mul_re,neg_neg]
      using hs RCLike.I
  have hm : IsLocalMin (fun x : ℝ => C.cost b x) r := by
    filter_upwards [lt_mem_nhds hr] with x hx
    exact h _ _ hx
  exact total_deriv_zero (C:=C) (f:=fun t x => gaugeQ b x t) (g:=gaugeZ b r)
    (inv_ne_zero hr.ne') hm (fun t => scale_deriv b t hr)

variable (C)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def duo (f : K → K → ℝ) := C.total (fun t => C.total (f t))

omit [RCLike K] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem duo_sub (f g : K → K → ℝ) :
    C.duo (fun t u => f t u - g t u) = C.duo f - C.duo g := by
  simp only [duo,total,mul_sub,Finset.sum_sub_distrib]

omit [RCLike K] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem duo_add (f g : K → K → ℝ) :
    C.duo (fun t u => f t u + g t u) = C.duo f + C.duo g := by
  simp only [duo,total,mul_add,Finset.sum_add_distrib]

omit [RCLike K] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem duo_mul (a : ℝ) (f : K → K → ℝ) :
    C.duo (fun t u => a * f t u) = a * C.duo f := by
  simp only [duo,total,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [RCLike K] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem duo_sq (f : K → ℝ) :
    C.duo (fun t u => f t * f u) = C.total f ^ 2 := by
  simp only [duo,total,sq,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end Cloud

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

variable {Ω : Type*}

namespace Cloud

variable {C : Cloud Ω K} {b : K} {r : ℝ}

omit [RCLike K] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem inner_bound (X Y Z : K → ℝ) (C : Cloud Ω K) :
    C.total (fun t => X t ^ 2 + Y t ^ 2 + Z t ^ 2) ^ 2 ≤
      3 * C.duo (fun t u => (X t*X u + Y t*Y u + Z t*Z u)^2) := by
  have he (t u : K) : (X t*X u + Y t*Y u + Z t*Z u)^2 =
      X t^2*X u^2 + Y t^2*Y u^2 + Z t^2*Z u^2 +
      2*((X t*Y t)*(X u*Y u) + (Y t*Z t)*(Y u*Z u) + (X t*Z t)*(X u*Z u)) := by ring
  have ha : C.total (fun t => X t ^ 2 + Y t ^ 2 + Z t ^ 2) =
      C.total (fun t => X t^2) + C.total (fun t => Y t^2) + C.total (fun t => Z t^2) := by
    simp only [total,mul_add,Finset.sum_add_distrib]
  simp only [he,ha,duo_add,duo_mul]
  rw [duo_sq C (fun t => X t^2),duo_sq C (fun t => Y t^2),duo_sq C (fun t => Z t^2),
    duo_sq C (fun t => X t*Y t),duo_sq C (fun t => Y t*Z t),duo_sq C (fun t => X t*Z t)]
  nlinarith only [sq_nonneg (C.total (fun t => X t^2) - C.total (fun t => Y t^2)),
    sq_nonneg (C.total (fun t => Y t^2) - C.total (fun t => Z t^2)),
    sq_nonneg (C.total (fun t => X t^2) - C.total (fun t => Z t^2)),
    sq_nonneg (C.total (fun t => X t*Y t)),sq_nonneg (C.total (fun t => Y t*Z t)),
    sq_nonneg (C.total (fun t => X t*Z t))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Balanced.one (h : C.Balanced b r) (hr : 0 < r) (hd : dim K = 1) :
    C.cost b r ^ 2 = 2 * C.pairCost := by
  obtain ⟨hx,hy,hz⟩ := h
  simp only [hd,Nat.sub_self,pow_zero,one_mul] at hx hy hz
  unfold cost pairCost
  rw [hd,mul_one]
  change _ = 2 * C.duo (fun t u => ‖t-u‖^2)
  rw [← duo_mul]
  simp only [gauge_pair b hr,pow_one,duo_sub,duo_sq,hx,hy,hz,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,sub_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Balanced.two (h : C.Balanced b r) (hr : 0 < r) (hd : dim K = 2) :
    C.cost b r ^ 2 ≤ 3 * C.pairCost := by
  obtain ⟨hx,hy,hz⟩ := h
  simp only [hd,show (2:ℕ)-1=1 from rfl,pow_one] at hx hy hz
  let Q := gaugeQ b r
  let X := gaugeX b
  let Y := gaugeY b
  let Z := gaugeZ b r
  have hh (t u : K) : 4*‖t-u‖^4 =
      Q t^2*Q u^2 + (X t*X u + Y t*Y u + Z t*Z u)^2 -
      2*((Q t*X t)*(Q u*X u) + (Q t*Y t)*(Q u*Y u) + (Q t*Z t)*(Q u*Z u)) := by
    have he : 2*‖t-u‖^2 = Q t*Q u-X t*X u-Y t*Y u-Z t*Z u := gauge_pair b hr _ _
    linarith only [congrArg (fun x : ℝ => x^2) he]
  have he : 4*C.pairCost =
      C.total (fun t => Q t^2) ^ 2 +
        C.duo (fun t u => (X t*X u + Y t*Y u + Z t*Z u)^2) := by
    rw [pairCost,hd,show (2:ℕ)*2=4 from rfl]
    change 4 * C.duo (fun t u => ‖t-u‖^4) = _
    rw [← duo_mul]
    simp only [hh,duo_sub,duo_add,duo_mul]
    rw [duo_sq C (fun t => Q t^2),duo_sq C (fun t => Q t*X t),duo_sq C (fun t => Q t*Y t),
      duo_sq C (fun t => Q t*Z t)]
    simp [Q,X,Y,Z,hx,hy,hz]
  have hi := inner_bound X Y Z C
  have hQ (t) : X t^2 + Y t^2 + Z t^2 = Q t^2 := (gauge_light b hr t).symm
  simp only [hQ] at hi
  rw [cost,hd]
  change C.total (fun t => Q t^2) ^ 2 ≤ _
  linarith only [hi,he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Optimal.bound (h : C.Optimal b r) (hr : 0 < r) :
    C.cost b r ^ 2 ≤ (beta K+1) * C.pairCost := by
  have hh := h.balanced hr
  unfold beta
  rcases dim_cases K with hd | hd
  · rw [hh.one hr hd,hd]; norm_num
  rw [hd,Nat.cast_ofNat,show (2:ℝ)+1=3 by norm_num]
  exact hh.two hr hd

end Cloud

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

variable {Ω : Type*}

namespace Cloud

variable (C : Cloud Ω K)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def extra (ε : ℝ) (x : K) : Cloud (Option Ω) K where
  s := insert none (C.s.image some)
  w := fun a => Option.elim a ε C.w
  t := fun a => Option.elim a x C.t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def padded (ε : ℝ) := (C.extra ε 0).extra ε 1

omit [RCLike K] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem extra_total (ε : ℝ) (x : K) (f : K → ℝ) :
    (C.extra ε x).total f = ε * f x + C.total f := by
  unfold total
  simp only [extra,Finset.sum_insert (show none ∉ C.s.image some by simp),
    Finset.sum_image (show InjOn (@some Ω) ↑C.s from fun _ _ _ _ => Option.some.inj)]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem padded_total (ε : ℝ) (f : K → ℝ) :
    (C.padded ε).total f = C.total f + ε * f 0 + ε * f 1 := by
  rw [padded,extra_total,extra_total]
  ring

omit [RCLike K] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem total_add (f g : K → ℝ) :
    C.total (fun t => f t + g t) = C.total f + C.total g := by
  simp only [total,mul_add,Finset.sum_add_distrib]

omit [RCLike K] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem total_mul (a : ℝ) (f : K → ℝ) :
    C.total (fun t => a * f t) = a * C.total f := by
  simp only [total,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm ..

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem extra_pair (ε : ℝ) (x : K) :
    (C.extra ε x).pairCost = C.pairCost +
      2 * ε * C.total (fun t => ‖t-x‖^(2*dim K)) := by
  have hn : 2 * dim K ≠ 0 := by rcases dim_cases K with h|h <;> omega
  unfold pairCost
  simp only [extra_total,sub_self,norm_zero,zero_pow hn,mul_zero,zero_add,total_add,total_mul]
  have he : (fun u => ‖x-u‖^(2*dim K)) = fun u => ‖u-x‖^(2*dim K) :=
    funext fun u => congrArg (fun v => v^(2*dim K)) (norm_sub_rev x u)
  rw [he]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem padded_pair (ε : ℝ) :
    (C.padded ε).pairCost = C.pairCost +
      2*ε*(C.total (fun t => ‖t-0‖^(2*dim K)) +
        C.total (fun t => ‖t-1‖^(2*dim K)) + ε) := by
  rw [padded,extra_pair,extra_pair,extra_total,zero_sub,norm_neg,norm_one,one_pow]
  ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Nonnegative := ∀ i ∈ C.s, 0 ≤ C.w i

omit [RCLike K] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem total_nn (hn : C.Nonnegative) {f : K → ℝ} (hf : ∀ t, 0 ≤ f t) : 0 ≤ C.total f :=
  Finset.sum_nonneg fun i hi => mul_nonneg (hn i hi) (hf _)

omit [RCLike K] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem total_le (hn : C.Nonnegative) {f : K → ℝ} {a : ℝ}
    (hf : ∀ i ∈ C.s, f (C.t i) ≤ a) :
    C.total f ≤ a * C.total (fun _ => 1) := by
  simp only [total,mul_one,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_comm a]
  exact mul_le_mul_of_nonneg_left (hf i hi) (hn _ hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cost_nn (hn : C.Nonnegative) (b : K) {r : ℝ} (hr : 0 < r) : 0 ≤ C.cost b r :=
  C.total_nn hn (fun _ => pow_nonneg (gaugeQ_pos _ hr _).le _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem cost_pad (ε : ℝ) (b : K) (r : ℝ) :
    (C.padded ε).cost b r =
      C.cost b r + ε * gaugeQ b r 0 ^ dim K + ε * gaugeQ b r 1 ^ dim K :=
  C.padded_total _ _

end Cloud

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

variable {Ω : Type*}

namespace Cloud

variable {C : Cloud Ω K} {ε H : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem size_one {x : ℝ} (hH : 1 ≤ H) (hx : x^dim K ≤ H) : x ≤ H := by
  by_cases h : 1 ≤ x
  · exact (le_self_pow₀ h (by rcases dim_cases K with h|h <;> omega)).trans hx
  exact (le_of_not_ge h).trans hH

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
private theorem bounds_at {b : K} {r : ℝ} (hH : 1 ≤ H) (hr : 0 < r)
    (hz : gaugeQ b r 0 ≤ H) (ho : gaugeQ b r 1 ≤ H) :
    ‖b‖ ≤ H ∧ (4*H)⁻¹ ≤ r ∧ r ≤ H := by
  have hr' := (gaugeQ_ge _ hr _).trans hz
  have hs (t : K) (ht : gaugeQ b r t ≤ H) : ‖t-b‖^2 ≤ H*r := by
    have hh := (le_add_of_nonneg_left hr.le).trans ht
    rw [inv_mul_le_iff₀ hr,mul_comm] at hh
    exact hh
  have h₀ := hs 0 hz
  rw [zero_sub,norm_neg] at h₀
  have h₁ := hs 1 ho
  have hn := norm_le_insert b (1:K)
  rw [norm_one,norm_sub_rev] at hn
  refine ⟨by nlinarith,?_,hr'⟩
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 4 * H)]
  nlinarith [sq_nonneg (‖b‖-‖1-b‖)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem coercive (hn : C.Nonnegative) (he : 0 < ε) (hH : 1 ≤ H)
    {b : K} {r : ℝ} (hr : 0 < r) (hc : (C.padded ε).cost b r ≤ ε*H) :
    ‖b‖ ≤ H ∧ (4*H)⁻¹ ≤ r ∧ r ≤ H := by
  rw [cost_pad] at hc
  have h₀ := mul_nonneg he.le (pow_nonneg (gaugeQ_pos b hr (0:K)).le (dim K))
  have h₁ := mul_nonneg he.le (pow_nonneg (gaugeQ_pos b hr (1:K)).le (dim K))
  apply bounds_at hH hr <;> apply size_one (K:=K) hH <;>
    apply (mul_le_mul_iff_right₀ he).mp <;> linarith only [hc,h₀,h₁,C.cost_nn hn b hr]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem continuous_cost (C : Cloud Ω K) {s : Set (K × ℝ)} (h : ∀ x ∈ s, 0 < x.2) :
    ContinuousOn (fun x => C.cost x.1 x.2) s := by
  unfold cost total
  apply continuousOn_finsetSum
  intro i _
  have hi : ContinuousOn (fun x : K × ℝ => x.2⁻¹) s :=
    continuous_snd.continuousOn.inv₀ (fun x hx => (h x hx).ne')
  unfold gaugeQ
  exact continuousOn_const.mul
    ((continuous_snd.continuousOn.add (hi.mul
      ((continuousOn_const.sub continuous_fst.continuousOn).norm.pow _))).pow _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem minimize (hn : C.Nonnegative) (he : 0 < ε) (hH : 1 ≤ H)
    (hc : (C.padded ε).cost 0 1 ≤ ε*H) :
    ∃ (b : K) (r : ℝ), 0 < r ∧ ‖b‖ ≤ H ∧ r ≤ H ∧ r⁻¹ ≤ 4*H ∧
      (C.padded ε).Optimal b r := by
  let s := closedBall (0:K) H ×ˢ Icc ((4*H)⁻¹) H
  have hp : 0 < (4*H)⁻¹ := inv_pos.mpr (by linarith)
  have hs : IsCompact s := (isCompact_closedBall _ _).prod isCompact_Icc
  have hm {b : K} {r : ℝ} (hr : 0 < r) (hc' : (C.padded ε).cost b r ≤ ε*H) :
      (b,r) ∈ s := by
    obtain ⟨hb,hr₁,hr₂⟩ := coercive hn he hH hr hc'
    exact ⟨mem_closedBall.mpr (by simpa using hb),hr₁,hr₂⟩
  obtain ⟨⟨b,r⟩,hx,hmin⟩ := hs.exists_isMinOn ⟨_,hm zero_lt_one hc⟩
    ((C.padded ε).continuous_cost (fun x hx => hp.trans_le hx.2.1))
  have hr : 0 < r := hp.trans_le hx.2.1
  refine ⟨b,r,hr,by simpa using mem_closedBall.mp hx.1,hx.2.2,?_,?_⟩
  · simpa only [one_div,inv_inv] using one_div_le_one_div_of_le hp hx.2.1 |>.trans_eq
      (show 1 / (4*H)⁻¹ = 4*H by simp)
  intro a t ht
  rcases le_total ((C.padded ε).cost a t) (ε*H) with hk|hk
  · exact isMinOn_iff.mp hmin (a,t) (hm (b:=a) ht hk)
  exact (isMinOn_iff.mp hmin (0,1) (hm (b:=0) zero_lt_one hc)).trans (hc.trans hk)

end Cloud

end Erdos89.Pencil

end

noncomputable section
open MeasureTheory Filter Set Metric
open scoped Classical ENNReal Topology

namespace Erdos89.Pencil

variable {K : Type} [RCLike K]

open scoped ComplexConjugate

variable {Ω : Type*}

namespace Cloud

variable {C : Cloud Ω K} {L : ℝ}

structure Bounded (C : Cloud Ω K) (L : ℝ) : Prop where
  large : 100 ≤ L
  nn : C.Nonnegative
  sum : C.total (fun _ => 1) ≤ L
  range : ∀ i ∈ C.s, ‖C.t i‖ ≤ L

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Bounded.start (h : C.Bounded L) : C.cost 0 1 ≤ 4*L^5 := by
  have hp : 1 ≤ L := by linarith [h.large]
  have hs : 1 ≤ L^2 := one_le_pow₀ hp
  calc
    _ ≤ (2 * L^2)^2 * C.total (fun _ => 1) := by
      apply C.total_le h.nn
      intro i hi
      have hu := pow_le_pow_left₀ (norm_nonneg _) (h.range i hi) 2
      simp only [gaugeQ,inv_one,sub_zero,one_mul]
      apply (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖C.t i‖^2)
        (show 1 + ‖C.t i‖^2 ≤ 2*L^2 by linarith) _).trans
      exact pow_le_pow_right₀ (by linarith) (by rcases dim_cases K with h|h <;> omega)
    _ ≤ (2 * L^2)^2 * L := mul_le_mul_of_nonneg_left h.sum (sq_nonneg _)
    _ = _ := by ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Bounded.moment (h : C.Bounded L) (v : K) (hv : ‖v‖ ≤ 1) :
    C.total (fun t => ‖t-v‖^(2*dim K)) ≤ 16*L^5 := by
  have hp : 1 ≤ L := by linarith [h.large]
  calc
    _ ≤ (2 * L)^4 * C.total (fun _ => 1) := by
      apply C.total_le h.nn
      intro i hi
      have hx : ‖C.t i-v‖ ≤ 2*L := (norm_sub_le _ _).trans (by linarith [h.range i hi])
      exact (pow_le_pow_left₀ (norm_nonneg _) hx _).trans
        (pow_le_pow_right₀ (by linarith) (by rcases dim_cases K with h|h <;> omega))
    _ ≤ (2 * L)^4 * L := mul_le_mul_of_nonneg_left h.sum (by positivity)
    _ = _ := by ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Bounded.perturbed (h : C.Bounded L) :
    (C.padded ((L^8)⁻¹)).cost 0 1 ≤ (L^8)⁻¹ * L^14 ∧
    (C.padded ((L^8)⁻¹)).pairCost ≤ C.pairCost + L⁻¹ := by
  have hn := h.large
  have hp : 1 ≤ L := by linarith
  have ht : 0 < L := by linarith
  have hε : (L^8)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp)
  have hs : 1 ≤ L^5 := one_le_pow₀ hp
  constructor
  · rw [cost_pad,show (L^8)⁻¹*L^14=L^6 by field_simp]
    simp only [gaugeQ,inv_one,one_mul,sub_zero,norm_zero,norm_one,one_pow,
      show (0:ℝ)^2=0 by norm_num,add_zero,mul_one]
    have h₂ : ((1:ℝ)+1)^dim K ≤ 4 := by rcases dim_cases K with hd|hd <;> norm_num [hd]
    linarith only [h.start,hε,hs,mul_le_mul_of_nonneg_left h₂
      (show 0 ≤ (L^8)⁻¹ by positivity),
      mul_le_mul_of_nonneg_right hn (show 0 ≤ L^5 by positivity)]
  rw [padded_pair]
  apply add_le_add_right
  have he : 2 * (C.total (fun t => ‖t-0‖^(2*dim K)) +
      C.total (fun t => ‖t-1‖^(2*dim K)) + (L^8)⁻¹) ≤ L^7 := by
    have hq : 66 ≤ L^2 := by nlinarith
    linarith only [h.moment 0 (by simp),h.moment 1 (by simp),hε,hs,
      mul_le_mul_of_nonneg_right hq (show 0 ≤ L^5 by positivity)]
  rw [mul_comm 2,mul_assoc,inv_mul_le_iff₀ (by positivity)]
  convert! he using 1
  field_simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Bounded.center (h : C.Bounded L) :
    ∃ (b : K) (r : ℝ), 0 < r ∧ ‖b‖ ≤ L^15 ∧ r ≤ L^15 ∧ r⁻¹ ≤ L^15 ∧
      C.cost b r ^ 2 ≤ (beta K+1) * (C.pairCost + L⁻¹) := by
  have hn := h.large
  have hp : 1 ≤ L := by linarith
  have ht : 0 < L := by linarith
  have he : 0 < (L^8)⁻¹ := by positivity
  obtain ⟨b,r,hr,hb,hr₁,hr₂,ho⟩ := minimize h.nn he (one_le_pow₀ hp) h.perturbed.1
  have hs : L^14 ≤ L^15 := pow_le_pow_right₀ hp (by decide)
  refine ⟨b,r,hr,hb.trans hs,hr₁.trans hs,hr₂.trans ?_,?_⟩
  · rw [pow_succ L 14,mul_comm (L^14) L]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hc : C.cost b r ≤ (C.padded ((L^8)⁻¹)).cost b r := by
    rw [cost_pad]
    exact (le_add_of_nonneg_right (mul_nonneg he.le
      (pow_nonneg (gaugeQ_pos _ hr _).le _))).trans (le_add_of_nonneg_right
      (mul_nonneg he.le (pow_nonneg (gaugeQ_pos _ hr _).le _)))
  exact (pow_le_pow_left₀ (C.cost_nn h.nn b hr) hc _).trans
    ((ho.bound hr).trans (mul_le_mul_of_nonneg_left h.perturbed.2
      (by linarith [beta_pos K])))

end Cloud

end Erdos89.Pencil

end
end
