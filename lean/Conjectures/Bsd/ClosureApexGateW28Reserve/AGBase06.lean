import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Momentum_Defs
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Conjectures.Bsd.ClosureOaiPort02.OAI_NumberTheory_RankCircuits_Momentum_Theta
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Conjectures.Bsd.ClosureOaiPort07.OAI_NumberTheory_RankCircuits_Modular_Binary
import Conjectures.Bsd.ClosureDotPort02.HwGeoTensorLayout
import Mathlib.SetTheory.Cardinal.Finite
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase01
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase05
import Mathlib.Analysis.Normed.Group.AddCircle
import Conjectures.Bsd.ClosureDotPort02.HwGeoQPriceDefs
import Conjectures.Bsd.ClosureDotPort02.HwGeoPriceCore

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_RankCircuits_Momentum_Homogeneous -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Homogeneous momentum
-/

section
noncomputable section


namespace OAI.NumberTheory.RankCircuits.Momentum
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology

/-- Radial mixing law for Λ. -/
def homogeneousLaw : Measure ℝ :=
  (volume.restrict (Ioi 0)).map scaleInv

lemma measurable_scaleInv : Measurable scaleInv := by
  unfold scaleInv
  fun_prop

lemma scaleInv_pos {r : ℝ} (hr : 0 < r) : 0 < scaleInv r := by
  unfold scaleInv
  positivity

lemma lt_scaleInv_iff {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    s < scaleInv r ↔ r < scaleInv s := by
  unfold scaleInv
  rw [lt_div_iff₀ hr, lt_div_iff₀ hs, mul_comm]

lemma homogeneousLaw_tail {s : ℝ} (hs : 0 < s) :
    homogeneousLaw (Ioi s) = ENNReal.ofReal (scaleInv s) := by
  rw [homogeneousLaw, Measure.map_apply measurable_scaleInv measurableSet_Ioi,
    Measure.restrict_apply (measurableSet_Ioi.preimage measurable_scaleInv)]
  have : scaleInv ⁻¹' Ioi s ∩ Ioi 0 = Ioo 0 (scaleInv s) := by
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo]
    rw [and_comm]
    exact and_congr_right fun hr => lt_scaleInv_iff hr hs
  rw [this, volume_Ioo, sub_zero]

lemma ae_pos_homogeneousLaw : ∀ᵐ r ∂homogeneousLaw, 0 < r := by
  rw [homogeneousLaw, ae_map_iff measurable_scaleInv.aemeasurable measurableSet_Ioi]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] using fun _ hr => scaleInv_pos hr

/-- Identify comparison measure from positive-argument tails. -/
lemma eq_of_tail {μ ρ : Measure ℝ}
    (hμ : ∀ᵐ r ∂μ, 0 < r) (hρ : ∀ᵐ r ∂ρ, 0 < r)
    (hf : ∀ s, 0 < s → μ (Ioi s) < ∞)
    (he : ∀ s, 0 < s → μ (Ioi s) = ρ (Ioi s)) : μ = ρ := by
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have rpos n : 0 < r n := by unfold r; positivity
  have aux : Ioi 0 = ⋃ n, Ioi (r n) := by
    ext x
    simp only [mem_Ioi, mem_iUnion]
    exact ⟨exists_nat_one_div_lt, fun ⟨n,h⟩ => (rpos n).trans h⟩
  rw [← Measure.restrict_eq_self_of_ae_mem (s := Ioi 0) hμ,
    ← Measure.restrict_eq_self_of_ae_mem (s := Ioi 0) hρ,
    aux, Measure.restrict_iUnion_congr]
  intro n
  refine Measure.ext_of_generateFrom_of_cover (borel_eq_generateFrom_Ioi ℝ)
    (countable_singleton univ) isPiSystem_Ioi (by simp) ?_ ?_ ?_
  · rintro _ rfl; simpa using (hf _ (rpos n)).ne
  · rintro _ rfl _ ⟨s, rfl⟩
    simp [Ioi_inter_Ioi, he _ ((rpos n).trans_le (le_max_right s _))]
  · rintro _ rfl; simp [he _ (rpos n)]

lemma ae_pos_smul {μ : Measure ℝ} (c : ℝ≥0∞)
    (h : ∀ᵐ r ∂μ, 0 < r) : ∀ᵐ r ∂(c • μ), 0 < r := by
  rw [ae_iff] at *
  rw [Measure.smul_apply, h, smul_zero]

lemma tail_map {μ : Measure ℝ} {a : ℝ} (ha : 0 < a) (s : ℝ) :
    (μ.map (a * ·)) (Ioi s) = μ (Ioi (s / a)) := by
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi]
  congr 1
  ext x; simp [div_lt_iff₀' ha]

lemma ae_pos_map {μ : Measure ℝ} {a : ℝ} (ha : 0 < a)
    (h : ∀ᵐ r ∂μ, 0 < r) : ∀ᵐ r ∂(μ.map (a * ·)), 0 < r := by
  rw [ae_map_iff (by fun_prop) measurableSet_Ioi]
  filter_upwards [h] using fun _ => mul_pos ha

instance : SFinite homogeneousLaw := by unfold homogeneousLaw; infer_instance

lemma map_homogeneousLaw {a : ℝ} (ha : 0 < a) :
    homogeneousLaw.map (a * ·) = ENNReal.ofReal a • homogeneousLaw := by
  refine eq_of_tail (ae_pos_map ha ae_pos_homogeneousLaw)
    (ae_pos_smul _ ae_pos_homogeneousLaw) ?_ ?_
  · intro s hs; rw [tail_map ha, homogeneousLaw_tail (div_pos hs ha)]; exact ENNReal.ofReal_lt_top
  · intro s hs
    rw [tail_map ha, homogeneousLaw_tail (div_pos hs ha), Measure.smul_apply,
      homogeneousLaw_tail hs, smul_eq_mul, ← ENNReal.ofReal_mul ha.le]
    congr 1
    unfold scaleInv
    field_simp

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma blend_map (μ : Measure ℝ) [SFinite μ] {f : ℝ → ℝ} (hf : Measurable f) :
    blend E (μ.map f) =
      (((stdGaussian E).prod μ).map
        (fun p : E × ℝ => f p.2 • p.1)).restrict {0}ᶜ := by
  unfold blend
  rw [← Measure.map_id (μ := stdGaussian E), Measure.map_prod_map _ _ measurable_id hf,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_id]
  rfl

lemma blend_smul (μ : Measure ℝ) [SFinite μ] (c : ℝ≥0∞) :
    blend E (c • μ) = c • blend E μ := by
  rw [blend, Measure.prod_smul_right, Measure.map_smul, Measure.restrict_smul, blend]
  exact (by fun_prop : Measurable (fun p : E × ℝ => p.2 • p.1)).aemeasurable

lemma map_blend {a : ℝ} (ha : a ≠ 0) (μ : Measure ℝ) [SFinite μ] :
    (blend E μ).map (a • ·) = blend E (μ.map (a * ·)) := by
  rw [blend_map E _ (by fun_prop), blend]
  have h : (a • ·) ⁻¹' {(0:E)}ᶜ = {0}ᶜ := by ext; simp [ha]
  conv => lhs; rw [← h, ← Measure.restrict_map (by fun_prop) (measurableSet_singleton _).compl]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def, mul_smul]

lemma Λ_eq_blend : Λ E = blend E homogeneousLaw :=
  (blend_map E _ measurable_scaleInv).symm

lemma map_Λ {a : ℝ} (ha : 0 < a) :
    (Λ E).map (a • ·) = ENNReal.ofReal a • Λ E := by
  rw [Λ_eq_blend, map_blend E ha.ne', map_homogeneousLaw ha, blend_smul]

lemma Λ_tail {s : ℝ} (hs : 0 < s) :
    Λ E {x | s < ‖x‖} =
      ENNReal.ofReal (∫ x : E, scaleInv s * ‖x‖ ∂stdGaussian E) := by
  have hm : MeasurableSet {x : E | s < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have hsub : {x : E | s < ‖x‖} ⊆ {0}ᶜ := by
    intro x hx h
    change x = 0 at h
    change s < ‖x‖ at hx
    rw [h, norm_zero] at hx
    exact hs.not_gt hx
  rw [Λ, Measure.restrict_apply hm, inter_eq_self_of_subset_left hsub,
    Measure.map_apply (by unfold scaleInv; fun_prop) hm,
    Measure.prod_apply (hm.preimage (by unfold scaleInv; fun_prop)), ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    ext x
    rw [Measure.restrict_apply ((hm.preimage (by unfold scaleInv; fun_prop)).preimage (by fun_prop)),
      ← sub_zero (scaleInv s * ‖x‖), ← volume_Ioo]
    congr 1
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_Ioi, mem_Ioo]
    rw [and_comm]
    refine and_congr_right fun hr => ?_
    rw [norm_smul, Real.norm_of_nonneg (scaleInv_pos hr).le]
    unfold scaleInv
    rw [div_mul_eq_mul_div, lt_div_iff₀ hr, div_mul_eq_mul_div, lt_div_iff₀ hs, mul_comm s]
  · exact IsGaussian.integrable_id.norm.const_mul _
  · exact Eventually.of_forall fun x => mul_nonneg (scaleInv_pos hs).le (norm_nonneg x)

lemma Λ_tail_lt_top {s : ℝ} (hs : 0 < s) :
    Λ E {x | s < ‖x‖} < ∞ := by
  rw [Λ_tail E hs]
  exact ENNReal.ofReal_lt_top

lemma Λ_singleton_zero : Λ E {0} = 0 := by
  rw [Λ, Measure.restrict_apply (measurableSet_singleton _)]
  simp

instance : SigmaFinite (Λ E) := by
  refine ⟨⟨⟨fun n => {0} ∪ {x | 1 / ((n:ℝ) + 1) < ‖x‖}, fun _ => trivial, ?_, ?_⟩⟩⟩
  · intro n
    refine (measure_union_le _ _).trans_lt ?_
    rw [Λ_singleton_zero, zero_add]
    exact Λ_tail_lt_top _ (by positivity)
  · refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
    by_cases hx : x = 0
    · exact ⟨0, Or.inl hx⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hx)
      exact ⟨n, Or.inr hn⟩

end OAI.NumberTheory.RankCircuits.Momentum
end
end
end

/- OAI_NumberTheory_RankCircuits_Momentum_Defect -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Comparing finite and infinite temperature

The radial laws differ by an explicit finite defect measure. This gives
finite mass and positivity at the vector level as well.
-/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Momentum
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology
namespace Theta

variable {x : ℝ}

lemma D_nonneg (h : 0 < x) : 0 ≤ D x := by
  refine le_of_tendsto D_atTop ?_
  filter_upwards [eventually_ge_atTop x] with y hy using D_anti h (h.trans_le hy) hy

def F (x : ℝ) : ℝ := if 0 < x then 1 - D x else 0

lemma tendsto_F {l : Filter ℝ} (h : ∀ᶠ x in l, 0 < x) {a : ℝ} (ha : Tendsto D l (𝓝 a)) :
    Tendsto F l (𝓝 (1 - a)) :=
  (tendsto_const_nhds.sub ha).congr' (by filter_upwards [h] with x hx; simp [F, hx])

lemma tendsto_F_zero {l : Filter ℝ} (h : ∀ᶠ x in l, x ≤ 0) : Tendsto F l (𝓝 0) :=
  tendsto_const_nhds.congr' (by filter_upwards [h] with x hx; simp [F,hx.not_gt])

def defectCDF : StieltjesFunction ℝ where
  toFun := F
  mono' := by
    intro x y h
    by_cases hx : 0 < x
    · rw [F, F, ite_eq_left hx, ite_eq_left (hx.trans_le h)]
      exact sub_le_sub_left (D_anti hx (hx.trans_le h) h) _
    · rw [F, F, ite_eq_right hx]
      split
      · exact sub_nonneg.mpr (D_le_one ‹_›)
      · exact le_rfl
  right_continuous' x := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
    rcases lt_trichotomy x 0 with h | rfl | h
    · rw [F, ite_eq_right h.not_gt]
      exact tendsto_F_zero (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds h))
    · simpa [F] using tendsto_F (l := 𝓝[>] 0) self_mem_nhdsWithin D_atZero
    · rw [F, ite_eq_left h]
      exact tendsto_F (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h))
        (D_cont h).continuousWithinAt

lemma defectCDF_top : Tendsto defectCDF atTop (𝓝 1) := by
  change Tendsto F _ _
  simpa using tendsto_F (eventually_gt_atTop 0) D_atTop

lemma defectCDF_bot : Tendsto defectCDF atBot (𝓝 0) :=
  tendsto_F_zero (eventually_le_atBot 0)

instance : IsProbabilityMeasure defectCDF.measure := by
  constructor
  simp [defectCDF.measure_univ defectCDF_bot defectCDF_top]

lemma ae_pos_defect : ∀ᵐ x ∂defectCDF.measure, 0 < x := by
  rw [ae_iff]
  simp only [not_lt]
  change defectCDF.measure (Iic 0) = 0
  rw [defectCDF.measure_Iic defectCDF_bot 0]
  change ENNReal.ofReal (F 0 - _) = _
  simp [F]

lemma defect_tail (h : 0 < x) :
    defectCDF.measure (Ioi x) = ENNReal.ofReal (D x) := by
  rw [defectCDF.measure_Ioi defectCDF_top]
  change ENNReal.ofReal (_ - F x) = _
  rw [F, ite_eq_left h, sub_sub_cancel]

end Theta

/-- Probability version of the radial defect. -/
def defectLaw (t : ℝ) : Measure ℝ :=
  Theta.defectCDF.measure.map ((t * √(2*π)) * ·)

instance (t) : IsProbabilityMeasure (defectLaw t) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

variable {t x : ℝ}

lemma defectLaw_tail (ht : 0 < t) (hx : 0 < x) :
    defectLaw t (Ioi x) = ENNReal.ofReal (Theta.D (x / (t * √(2*π)))) := by
  rw [defectLaw, tail_map (by positivity), Theta.defect_tail (by positivity)]

lemma defectLaw_small (ht : 0 < t) (hx : 0 < x) (h : 2 ≤ t * √(2*π) / x) :
    defectLaw t (Iic x) ≤ ENNReal.ofReal (exp (-(t * √(2*π) / x))) := by
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    defectLaw_tail ht hx, measure_univ, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (Theta.D_nonneg (by positivity))]
  apply ENNReal.ofReal_le_ofReal
  simpa [inv_div] using Theta.D_error (show 0 < x / (t * √(2*π)) by positivity) (by rwa [inv_div])

instance : IsProbabilityMeasure intervalLaw := by
  constructor
  simp [intervalLaw]

lemma intervalLaw_eq : intervalLaw = volume.restrict (Ioo 0 1) := by
  rw [intervalLaw, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

lemma intervalLaw_ae : ∀ᵐ u ∂intervalLaw, u ∈ Ioo 0 1 := by
  rw [intervalLaw_eq]
  exact ae_restrict_mem measurableSet_Ioo

lemma measurable_rayleigh : Measurable rayleigh := by unfold rayleigh; fun_prop

lemma rayleigh_pos {u} (hu : u ∈ Ioo 0 1) : 0 < rayleigh u :=
  sqrt_pos.mpr (mul_pos_of_neg_of_neg (by norm_num) (log_neg hu.1 hu.2))

lemma rayleigh_lt {u} (hu : 0 < u) (hx : 0 < x) :
    x < rayleigh u ↔ u < exp (-(x^2)/2) := by
  rw [rayleigh, lt_sqrt hx.le, ← log_lt_iff_lt_exp hu]
  constructor <;> intro <;> linarith

def radius (t : ℝ) (n : ℕ) (u : ℝ) := t * rayleigh u / ((n:ℝ) + 1)

lemma measurable_radius (t) (n) : Measurable (radius t n) := by
  unfold radius; unfold rayleigh; fun_prop

lemma radialLaw_eq (t) :
    radialLaw t = ENNReal.ofReal (2 / t) • Measure.sum fun n => intervalLaw.map (radius t n) :=
  rfl

instance (t) : SFinite (radialLaw t) := by rw [radialLaw_eq]; infer_instance

lemma radius_tail (ht : 0 < t) (hx : 0 < x) (n) :
    intervalLaw.map (radius t n) (Ioi x) =
      ENNReal.ofReal (Theta.f (x / (t * √(2*π))) n) := by
  rw [Measure.map_apply (by exact measurable_radius ..) measurableSet_Ioi, intervalLaw_eq,
    Measure.restrict_apply (measurableSet_Ioi.preimage (measurable_radius ..))]
  set y := x * (n+1:ℝ) / t
  have yp : 0 < y := by unfold y; positivity
  have hf : Theta.f (x / (t * √(2*π))) n = exp (-(y^2)/2) := by
    rw [Theta.f, Theta.c]
    congr 1
    unfold y
    field_simp
    rw [sq_sqrt (by positivity)]
  rw [hf, ← sub_zero (exp _), ← volume_Ioo]
  congr 1
  ext u
  simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo]
  rw [radius, lt_div_iff₀ (by positivity), ← div_lt_iff₀' ht]
  constructor
  · exact fun ⟨h,hu,_⟩ => ⟨hu,(rayleigh_lt hu yp).mp h⟩
  · exact fun ⟨hu,h⟩ => ⟨(rayleigh_lt hu yp).mpr h, hu,
      h.trans_le (exp_le_one_iff.mpr (by nlinarith))⟩

lemma radialLaw_tail (ht : 0 < t) (hx : 0 < x) :
    radialLaw t (Ioi x) =
      ENNReal.ofReal (2 / t * Theta.T (x / (t * √(2*π)))) := by
  rw [radialLaw_eq, Measure.smul_apply, Measure.sum_apply _ measurableSet_Ioi,
    smul_eq_mul, ENNReal.ofReal_mul (by positivity), Theta.T,
    ENNReal.ofReal_tsum_of_nonneg (Theta.f_nonneg _) (Theta.sum_f (by positivity)).summable]
  simp_rw [radius_tail ht hx]

lemma ae_pos_radialLaw (ht : 0 < t) : ∀ᵐ r ∂radialLaw t, 0 < r := by
  rw [radialLaw_eq]
  apply ae_pos_smul
  rw [ae_iff, Measure.sum_apply _ (show MeasurableSet {a : ℝ | ¬0 < a} from (measurableSet_Ioi (a := (0 : ℝ))).compl)]
  apply ENNReal.tsum_eq_zero.mpr
  intro n
  rw [← ae_iff, ae_map_iff (by exact (measurable_radius ..).aemeasurable) measurableSet_Ioi]
  filter_upwards [intervalLaw_ae] with u hu
  exact div_pos (mul_pos ht (rayleigh_pos hu)) (by positivity)

lemma homogeneousLaw_eq (ht : 0 < t) :
    homogeneousLaw = radialLaw t + ENNReal.ofReal t⁻¹ • defectLaw t := by
  refine eq_of_tail ae_pos_homogeneousLaw
    (ae_add_measure_iff.mpr ⟨ae_pos_radialLaw ht, ae_pos_smul _
      (ae_pos_map (by positivity) Theta.ae_pos_defect)⟩) ?_ ?_
  · intro x hx
    rw [homogeneousLaw_tail hx]
    exact ENNReal.ofReal_lt_top
  · intro x hx
    rw [Measure.add_apply, Measure.smul_apply, homogeneousLaw_tail hx,
      radialLaw_tail ht hx, defectLaw_tail ht hx, smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
        (mul_nonneg (by positivity) (Theta.T_nonneg _))
        (mul_nonneg (by positivity) (Theta.D_nonneg (by positivity)))]
    congr 1
    rw [Theta.D, inv_div, scaleInv]
    field_simp; ring

lemma map_radialLaw {a : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (radialLaw t).map (a * ·) = ENNReal.ofReal a • radialLaw (a*t) := by
  refine eq_of_tail (ae_pos_map ha (ae_pos_radialLaw ht))
    (ae_pos_smul _ (ae_pos_radialLaw (mul_pos ha ht))) ?_ ?_
  · intro x hx
    rw [tail_map ha, radialLaw_tail ht (div_pos hx ha)]
    exact ENNReal.ofReal_lt_top
  · intro x hx
    rw [tail_map ha, radialLaw_tail ht (div_pos hx ha), Measure.smul_apply,
      radialLaw_tail (mul_pos ha ht) hx, smul_eq_mul, ← ENNReal.ofReal_mul ha.le]
    congr 1
    field_simp

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma map_ν {a : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (ν E t).map (a • ·) = ENNReal.ofReal a • ν E (a*t) := by
  rw [ν, map_blend E ha.ne', map_radialLaw ha ht, blend_smul, ν]

/-- Defect in momentum measure. -/
def defect (t : ℝ) : Measure E :=
  ENNReal.ofReal t⁻¹ • blend E (defectLaw t)

lemma blend_add (μ ρ : Measure ℝ) [SFinite μ] [SFinite ρ] :
    blend E (μ + ρ) = blend E μ + blend E ρ := by
  unfold blend
  rw [Measure.prod_add, Measure.map_add _ _ (by fun_prop), Measure.restrict_add]

lemma Λ_eq (ht : 0 < t) : Λ E = ν E t + defect E t := by
  rw [Λ_eq_blend, homogeneousLaw_eq ht, blend_add, blend_smul, defect, ν]

lemma defect_univ_le (t) : defect E t univ ≤ ENNReal.ofReal t⁻¹ := by
  rw [defect, Measure.smul_apply, blend, smul_eq_mul]
  apply mul_le_of_le_one_right bot_le
  apply le_trans (Measure.restrict_le_self _)
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]

instance (t) : IsFiniteMeasure (defect E t) :=
  ⟨(defect_univ_le E t).trans_lt ENNReal.ofReal_lt_top⟩

omit [BorelSpace E] in
lemma ν_of_nonpos (ht : t ≤ 0) : ν E t = 0 := by
  rw [ν, blend, radialLaw,
    ENNReal.ofReal_of_nonpos (div_nonpos_of_nonneg_of_nonpos (by norm_num) ht)]
  simp

lemma ν_le_Λ (t) : ν E t ≤ Λ E := by
  rcases lt_or_ge 0 t with ht|ht
  · rw [Λ_eq E ht]; intro s; rw [Measure.add_apply]; exact le_self_add
  · rw [ν_of_nonpos E ht]; exact bot_le

lemma ν_tail_lt_top (t) {s : ℝ} (hs : 0 < s) :
    ν E t {x | s < ‖x‖} < ∞ :=
  (ν_le_Λ E t _).trans_lt (Λ_tail_lt_top E hs)

instance (t) : SigmaFinite (ν E t) :=
  ⟨⟨⟨spanningSets (Λ E), fun _ => trivial,
    fun n => (ν_le_Λ E t _).trans_lt (measure_spanningSets_lt_top _ n),
    iUnion_spanningSets _⟩⟩⟩

end OAI.NumberTheory.RankCircuits.Momentum
end
end
end

/- OAI_NumberTheory_RankCircuits_Momentum_Laplace -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Laplace distribution in Gaussian-Rayleigh products
-/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Momentum
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology

def logLaw (b : ℝ) : Measure ℝ :=
  intervalLaw.map (fun u => b * log u)

instance (b) : IsProbabilityMeasure (logLaw b) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- Symmetric exponential distribution with scale parameter |b|. -/
def laplace (b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/2) • (logLaw b + logLaw (-b))

instance (b) : IsFiniteMeasure (laplace b) := by
  constructor
  simp only [laplace, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)

open Complex (I)

private lemma integral_exp_log {z : ℂ} (h : -1 < z.re) :
    (∫ u, Complex.exp (z * (log u : ℂ)) ∂intervalLaw) = 1 / (z+1) := by
  have hz : z + 1 ≠ 0 := by
    intro he
    rw [eq_neg_of_add_eq_zero_left he] at h
    simp at h
  calc _ = ∫ u : ℝ, (u : ℂ)^z ∂intervalLaw := by
              apply integral_congr_ae
              filter_upwards [intervalLaw_ae] with u hu
              rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hu.1.ne'),
                Complex.ofReal_log hu.1.le, mul_comm]
    _ = _ := by
      rw [intervalLaw, ← intervalIntegral.integral_of_le (by norm_num), integral_cpow (.inl h)]
      simp [hz]

lemma charFun_logLaw (b t : ℝ) : charFun (logLaw b) t = 1 / (b * t * I + 1) := by
  rw [logLaw, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
    ← integral_exp_log (by simp)]
  congr 1
  ext u : 1
  congr 1
  push_cast; ring

lemma charFun_laplace (b t : ℝ) : charFun (laplace b) t = 1 / (↑(b*t)^2 + (1:ℂ)) := by
  have hi (a) : Integrable (fun x : ℝ => Complex.exp ((t:ℂ) * x * I)) (logLaw a) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ (fun x => ?_))
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [laplace, charFun_apply_real, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num),
    integral_add_measure (hi b) (hi (-b)), ← charFun_apply_real, ← charFun_apply_real,
    charFun_logLaw, charFun_logLaw, Complex.real_smul]
  have hp : (↑(b*t):ℂ)^2 + 1 ≠ 0 := by
    exact_mod_cast (show (b*t)^2 + 1 ≠ 0 by positivity)
  push_cast at *
  have hf : ((b:ℂ)*t*I+1) * (-b*t*I+1) = ((b:ℂ)*t)^2+1 := by
    linear_combination -(b*t)^2 * Complex.I_sq
  rw [← hf] at hp ⊢
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hp
  rw [div_add_div _ _ h₁ h₂]
  ring

lemma laplace_tail {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    laplace b (Ioi a) = ENNReal.ofReal (1/2 * exp (-(a/b))) := by
  have tail (c) : logLaw c (Ioi a) =
      volume ({u | a < c * log u} ∩ Ioo 0 1) := by
    rw [logLaw, Measure.map_apply (by fun_prop) measurableSet_Ioi, intervalLaw_eq,
      Measure.restrict_apply (measurableSet_Ioi.preimage (by fun_prop))]
    rfl
  have p : {u | a < b * log u} ∩ Ioo 0 1 = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro u ⟨hu,hu0,hu1⟩
    exact not_lt.mpr ((mul_neg_of_pos_of_neg hb (log_neg hu0 hu1)).trans ha).le hu
  have n : {u | a < -b * log u} ∩ Ioo 0 1 = Ioo 0 (exp (-(a/b))) := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    rw [neg_mul, ← mul_neg, ← div_lt_iff₀' hb,
      show a/b < -log u ↔ log u < -(a/b) by constructor <;> intro <;> linarith]
    constructor
    · exact fun ⟨h,hu,_⟩ => ⟨hu,(log_lt_iff_lt_exp hu).mp h⟩
    · exact fun ⟨hu,h⟩ => ⟨(log_lt_iff_lt_exp hu).mpr h,hu,
        h.trans (exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos ha hb)))⟩
  rw [laplace, Measure.smul_apply, Measure.add_apply, tail, tail, p, n, measure_empty,
    zero_add, volume_Ioo, sub_zero, smul_eq_mul, ENNReal.ofReal_mul (by norm_num)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma rayleigh_laplace (x : E) (c : ℝ) :
    ((stdGaussian E).prod intervalLaw).map
      (fun p => ⟪x, (c * rayleigh p.2) • p.1⟫) = laplace (c * ‖x‖) := by
  apply Measure.ext_of_charFun
  ext t : 1
  rw [charFun_laplace, charFun_apply_real, integral_map (by unfold rayleigh; fun_prop) (by fun_prop),
    integral_prod_symm]
  · rw [← integral_exp_log]
    · apply integral_congr_ae
      filter_upwards [intervalLaw_ae] with u hu
      calc _ = charFun (stdGaussian E) ((t * (c * rayleigh u)) • x) := by
                rw [charFun_apply]
                congr 1
                ext g : 1
                rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm x g]
                push_cast; ring_nf
        _ = _ := by
          rw [charFun_stdGaussian, norm_smul]
          congr 1
          norm_cast
          rw [mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, rayleigh,
            sq_sqrt (by linarith [log_neg hu.1 hu.2])]
          ring
    · rw [← Complex.ofReal_pow, Complex.ofReal_re]
      exact (by norm_num : (-1:ℝ) < 0).trans_le (sq_nonneg _)
  · refine Integrable.of_bound (by unfold rayleigh; fun_prop) 1 (ae_of_all _ (fun p => ?_))
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

end OAI.NumberTheory.RankCircuits.Momentum
end
end
end

/- OAI_NumberTheory_RankCircuits_Momentum_Tails -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Halfspace masses of momentum
-/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Momentum
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {x : E} {a t : ℝ}

omit [FiniteDimensional ℝ E] in
lemma measurableSet_halfspace (x : E) (a : ℝ) :
    MeasurableSet {z | a < ⟪x,z⟫} :=
  measurableSet_lt measurable_const (by fun_prop)

private lemma radius_halfspace (hx : x ≠ 0) (ha : 0 < a) (ht : 0 < t) (n) :
    blend E (intervalLaw.map (radius t n)) {z | a < ⟪x,z⟫} =
      ENNReal.ofReal (1/2 * exp (-(a/(t*‖x‖))) ^ (n+1)) := by
  have hsub : {z | a < ⟪x,z⟫} ⊆ {0}ᶜ := by
    rintro z (hz : a < ⟪x,z⟫) (h : z = 0)
    rw [h, inner_zero_right] at hz
    exact ha.not_gt hz
  rw [blend_map E _ (by exact measurable_radius ..), Measure.restrict_apply (measurableSet_halfspace ..),
    inter_eq_self_of_subset_left hsub,
    Measure.map_apply (by unfold radius rayleigh; fun_prop) (measurableSet_halfspace ..)]
  have he : radius t n = fun u => t / (n+1:ℝ) * rayleigh u := by
    ext u; rw [radius]; ring
  rw [he]
  convert! congrArg (fun μ : Measure ℝ => μ (Ioi a)) (rayleigh_laplace x (t / (n+1:ℝ))) using 1
  · rw [Measure.map_apply (by unfold rayleigh; fun_prop) measurableSet_Ioi]; rfl
  · rw [laplace_tail ha (by positivity), ← exp_nat_mul]
    congr 3
    push_cast; field_simp

lemma blend_sum (μ : ℕ → Measure ℝ) [∀ n, SFinite (μ n)] :
    blend E (Measure.sum μ) = Measure.sum fun n => blend E (μ n) := by
  unfold blend
  rw [Measure.prod_sum_right, Measure.map_sum (by fun_prop),
    Measure.restrict_sum _ (measurableSet_singleton _).compl]

lemma ν_halfspace (x : E) (ha : 0 < a) (ht : 0 < t) :
    ν E t {z | a < ⟪x,z⟫} =
      ENNReal.ofReal (exp (-(a/(t*‖x‖))) / (t * (1 - exp (-(a/(t*‖x‖)))))) := by
  by_cases hx : x = 0
  · simp [hx,ha.not_gt]
  rw [ν, radialLaw_eq, blend_smul, blend_sum, Measure.smul_apply,
    Measure.sum_apply _ (measurableSet_halfspace ..), smul_eq_mul]
  simp_rw [radius_halfspace hx ha ht, pow_succ]
  set q := exp (-(a/(t*‖x‖)))
  have qp : 0 < q := exp_pos _
  have q1 : q < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have h := ((hasSum_geometric_of_lt_one qp.le q1).mul_right q).mul_left (1/2)
  rw [← ENNReal.ofReal_tsum_of_nonneg (by intros; positivity) h.summable, h.tsum_eq,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev]; ring

private lemma exp_bounds {b : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    let q := exp (-(a/(t*b)))
    0 ≤ q / (t * (1-q)) ∧ q / (t * (1-q)) ≤ b / a ∧ b / a ≤ q / (t * (1-q)) + t⁻¹ := by
  intro q
  have qp : 0 < q := exp_pos _
  have h1 : 0 < 1 - q :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  refine ⟨by positivity, ?_, ?_⟩
  · have h : a/(t*b) + 1 ≤ q⁻¹ := by
      unfold q
      rw [exp_neg, inv_inv]
      exact add_one_le_exp _
    field_simp at h ⊢
    linarith
  · have h : -(a/(t*b)) + 1 ≤ q := add_one_le_exp _
    field_simp at h ⊢
    linarith

lemma Λ_halfspace (x : E) (ha : 0 < a) :
    Λ E {z | a < ⟪x,z⟫} = ENNReal.ofReal (‖x‖ / a) := by
  by_cases hx : x = 0
  · simp [hx,ha.not_gt]
  apply le_antisymm <;>
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_ <;>
    let t := (ε:ℝ)⁻¹ <;>
    have ht : 0 < t := by unfold t; positivity
  all_goals
    obtain ⟨hp,hl,hr⟩ := exp_bounds ha (norm_pos_iff.mpr hx) ht
    have eq : (ε:ℝ≥0∞) = ENNReal.ofReal t⁻¹ := by simp [t]
    rw [eq]
  · rw [Λ_eq E ht, Measure.add_apply, ν_halfspace x ha ht]
    exact add_le_add (ENNReal.ofReal_le_ofReal hl)
      ((measure_mono (subset_univ _)).trans (defect_univ_le ..))
  · apply le_trans (ENNReal.ofReal_le_ofReal hr)
    rw [ENNReal.ofReal_add hp (by positivity), ← ν_halfspace x ha ht]
    exact add_le_add (ν_le_Λ E t _) le_rfl

private lemma log_formula {b : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    let q := fun u => exp (-((u+a)/(t*b)))
    (∫⁻ u in Ioi 0, ENNReal.ofReal (q u / (t * (1-q u)))) =
      ENNReal.ofReal (0 - b * log (1 - q 0)) := by
  intro q
  let g := fun u => b * log (1 - q u)
  let g' := fun u => q u / (t * (1 - q u))
  have hd (u) (hu : u ∈ Ici 0) : HasDerivAt g (g' u) u := by
    have h : 0 < 1 - q u := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos
      (div_pos (add_pos_of_nonneg_of_pos hu ha) (mul_pos ht hb))))
    convert! ((((((hasDerivAt_id' u).add_const a).div_const (t*b)).neg.exp.const_sub 1).log
      h.ne').const_mul b) using 1
    change g' u = b * (- (q u * -(1/(t*b))) / (1 - q u))
    unfold g'
    field_simp
  have hp (u) (hu : u ∈ Ioi 0) : 0 ≤ g' u := (exp_bounds (add_pos hu ha) hb ht).1
  have hg : Tendsto g atTop (𝓝 0) := by
    have hq : Tendsto q atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_atTop_add_const_right _ a tendsto_id).atTop_div_const (mul_pos ht hb))
    simpa [g] using (((tendsto_const_nhds (x := 1)).sub hq).log (by norm_num)).const_mul b
  change (∫⁻ u in Ioi 0, ENNReal.ofReal (g' u)) = ENNReal.ofReal (0 - g 0)
  rw [← integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hg, ofReal_integral_eq_lintegral_ofReal
    (integrableOn_Ioi_deriv_of_nonneg' hd hp hg)]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using hp u hu

lemma lintegral_hinge_ν (x : E) (ha : 0 < a) (ht : 0 < t) :
    (∫⁻ z, ENNReal.ofReal (max 0 (⟪x,z⟫ - a)) ∂ν E t) =
      ENNReal.ofReal (‖x‖ * -log (1 - exp (-(a / (t*‖x‖))))) := by
  by_cases hx : x = 0
  · simp [hx,ha.le]
  rw [lintegral_eq_lintegral_meas_lt _ (f := fun z => max 0 (⟪x,z⟫ - a))
    (Eventually.of_forall fun _ => le_max_left _ _) (by fun_prop)]
  have h := log_formula ha (norm_pos_iff.mpr hx) ht
  dsimp only at h
  rw [zero_add, zero_sub] at h
  rw [mul_neg, ← h]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [← ν_halfspace x (add_pos hu ha) ht]
  congr 1
  ext z
  simp [(mem_Ioi.mp hu).not_gt, lt_sub_iff_add_lt]

lemma integrable_hinge_ν (x : E) (ha : 0 < a) (ht : 0 < t) :
    Integrable (fun z => max 0 (⟪x,z⟫ - a)) (ν E t) := by
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal ?_).mpr ?_⟩
  · exact Eventually.of_forall fun _ => le_max_left _ _
  · rw [lintegral_hinge_ν x ha ht]; exact ENNReal.ofReal_lt_top

/-- Momentum hinge formula. -/
lemma integral_hinge_ν (x : E) (ha : 0 < a) (ht : 0 < t) :
    (∫ z, max 0 (⟪x,z⟫ - a) ∂ν E t) =
      ‖x‖ * -log (1 - exp (-(a / (t*‖x‖)))) := by
  rw [integral_eq_lintegral_of_nonneg_ae _ (by fun_prop), lintegral_hinge_ν x ha ht,
    ENNReal.toReal_ofReal]
  · refine mul_nonneg (norm_nonneg _) (neg_nonneg.mpr (log_nonpos ?_ ?_))
    · exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    · exact sub_le_self _ (exp_pos _).le
  · exact Eventually.of_forall fun _ => le_max_left _ _

end OAI.NumberTheory.RankCircuits.Momentum
end
end
end

/- OAI_NumberTheory_RankCircuits_Momentum_Absolute -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Absolute continuity
-/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Momentum
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology

private lemma ac_pi {μ ρ : Measure ℝ} [SigmaFinite μ] [SigmaFinite ρ] (h : μ ≪ ρ) (n : ℕ) :
    Measure.pi (fun _ : Fin n => μ) ≪ Measure.pi (fun _ : Fin n => ρ) := by
  induction n with
  | zero =>
    rw [show (fun _ : Fin 0 => μ) = fun _ => ρ from funext fun i => Fin.elim0 i]
  | succ n ih =>
    rw [← ((measurePreserving_piFinSuccAbove (fun _ => μ) (0 : Fin (n+1))).symm _).map_eq,
      ← ((measurePreserving_piFinSuccAbove (fun _ => ρ) (0 : Fin (n+1))).symm _).map_eq]
    exact (h.prod ih).map (MeasurableEquiv.measurable _)

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma ac_stdGaussian : stdGaussian E ≪ volume := by
  let e := (stdOrthonormalBasis ℝ E).repr.symm
  rw [← e.measurePreserving.map_eq, ← stdGaussian_map e]
  apply Measure.AbsolutelyContinuous.map _ e.measurePreserving.measurable
  rw [← map_pi_eq_stdGaussian, ← (PiLp.volume_preserving_toLp _).map_eq]
  exact (ac_pi (gaussianReal_absolutelyContinuous 0 one_ne_zero) _).map
    (PiLp.volume_preserving_toLp _).measurable

lemma ac_Λ : Λ E ≪ volume := by
  rw [Λ_eq_blend, blend]
  refine (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).trans
    (Measure.AbsolutelyContinuous.mk fun s hs h => ?_)
  rw [Measure.map_apply (by fun_prop) hs, Measure.prod_apply_symm (hs.preimage (by fun_prop))]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_pos_homogeneousLaw] with r hr
  change stdGaussian E ((r • ·) ⁻¹' s) = 0
  apply ac_stdGaussian
  rw [Measure.addHaar_preimage_smul _ hr.ne', h, mul_zero]

lemma ac_ν (t) : ν E t ≪ volume :=
  (Measure.absolutelyContinuous_of_le (ν_le_Λ E t)).trans (ac_Λ E)

end OAI.NumberTheory.RankCircuits.Momentum
end
end
end

/- OAI_NumberTheory_RankCircuits_Momentum -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Momentum measure API

For finite-dimensional real inner product `E`, Borel:

* `Λ E`, `ν E t` as in `Defs`, σ-finite, with homogeneity
  `map_Λ`, `map_ν` and finite tails
  `Λ_tail_lt_top`, `ν_tail_lt_top`.
* `Λ_eq`: at `t > 0`, the difference is a nonnegative
  `defect E t` of mass at most `1/t` (`defect_univ_le`);
  `ν_le_Λ`.
* `ac_Λ`, `ac_ν`: absolute continuity wrt volume.
* `Λ_halfspace`, `ν_halfspace`: explicit masses for halfspaces.
* `integral_hinge_ν`, `integrable_hinge_ν`, `lintegral_hinge_ν`:
  momentum hinge formula.

The approach here is to:

* exploit explicit Gaussian scale mixtures: ordinary Gaussian
  with scale chosen from an infinite radial mixing measure;
* use Poisson summation (Jacobi theta functional equation)
  to compare the mixing measures: the discrepancy of radial tails
  is continuous and monotone, giving a positive finite defect
  directly;
* use characteristic functions to compute projections of
  `Gaussian × Rayleigh`, then sum, compare and integrate.
-/
end

/- OAI_NumberTheory_RankCircuits_Modular_Mixture -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular

open OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z : Type} {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
  {t t' : X → ℚ} {u : Y → ℚ} {v : Z → ℚ} {b k r b' k' r' : ℕ}

namespace Pure

lemma mono (h : Pure k L t) (hk : k ≤ k') : Pure k' L t := by
  obtain ⟨f,loc,sm,e⟩ := h
  exact ⟨f, loc, fun s x => (sm s x).mono hk, e⟩

lemma pull {a : Y → X} (h : Pure k L t) (ha : M.Local L a) :
    Pure k M (fun y => t (a y)) := by
  obtain ⟨f,loc,sm,e⟩ := h
  exact ⟨fun s y => f s (a y), fun s => (loc s).pull ha,
    fun s _ => sm s _, fun _ => e _⟩

lemma mix (h : Pure k L t) : Mixture k 0 L t :=
  ⟨Unit, inferInstance, fun _ => t, by simp, fun _ => h, by simp⟩

variable [Fintype S]

lemma iff : Pure k L t ↔
    ∃ f : S → X → ℚ, (∀ s, L.At s (f s)) ∧ (∀ s x, Small k (f s x)) ∧
      ∀ x, t x = ∏ s, f s x := by
  simp only [Pure, finprod_eq_prod_of_fintype]

lemma const [Nonempty S] (L : Layout S X) {a : ℚ} (h : Small k a) :
    Pure k L (fun _ => a) := by
  classical
  let s := Classical.arbitrary S
  refine iff.mpr ⟨fun j _ => if s = j then a else 1, fun _ _ _ _ => rfl,
    fun j _ => ?_, fun x => (Fintype.prod_ite_eq s (fun _ => a)).symm⟩
  dsimp only
  split
  · exact h
  · exact Small.one

lemma eq [DecidableEq Y] {a a' : X → Y} (ha : L.Local M a) (ha' : L.Local M a') :
    Pure 0 L (fun x => if a x = a' x then 1 else 0) := by
  classical
  refine iff.mpr ⟨fun s x => if M.rel s (a x) (a' x) then 1 else 0, ?_, ?_, ?_⟩
  · intro s x y he
    exact if_congr
      ⟨fun h => M.trans (M.symm (ha s he)) (M.trans h (ha' s he)),
       fun h => M.trans (ha s he) (M.trans h (M.symm (ha' s he)))⟩ rfl rfl
  · intro s x
    dsimp only
    split
    · exact Small.one
    · exact Small.zero
  · intro x
    have h : a x = a' x ↔ ∀ s, M.rel s (a x) (a' x) :=
      ⟨fun e s => by rw [e]; exact M.refl .., fun e => M.separate e⟩
    simp only [Finset.prod_boole, Finset.mem_univ, forall_true_left, h]

lemma entry (h : Pure k L t) (x : X) : Small (k * Fintype.card S) (t x) := by
  obtain ⟨f,_,sm,e⟩ := iff.mp h
  rw [e, ← Finset.card_univ]
  exact Small.prod (fun s _ => sm s x)

lemma mul (h : Pure k L t) (h' : Pure k' L t') :
    Pure (k+k') L (fun x => t x * t' x) := by
  obtain ⟨f,loc,sm,e⟩ := iff.mp h
  obtain ⟨g,loc',sm',e'⟩ := iff.mp h'
  exact iff.mpr ⟨fun s x => f s x * g s x,
    fun s x y h => congrArg₂ _ (loc s x y h) (loc' s x y h),
    fun s x => (sm s x).mul (sm' s x),
    fun x => by rw [e, e', Finset.prod_mul_distrib]⟩

lemma pow (h : Pure k L t) (n : ℕ) : Pure (k*n) (L.pow n) (tpow t n) := by
  obtain ⟨f,loc,sm,e⟩ := iff.mp h
  exact iff.mpr ⟨fun s => tpow (f s) n,
    fun s _ _ h => Finset.prod_congr rfl (fun i _ => loc s _ _ (h i)),
    fun s => Small.pow_entries (sm s),
    fun x => by simp only [tpow_apply, e]; rw [Finset.prod_comm]⟩

lemma map [Fintype S'] (h : Pure k L t) (a : S → S') :
    Pure (k * Fintype.card S) (L.map a) t := by
  classical
  obtain ⟨f,loc,sm,e⟩ := iff.mp h
  refine iff.mpr ⟨fun j x => ∏ s : {s // a s = j}, f s x,
    fun j x y h => Finset.prod_congr rfl (fun s _ => loc s x y (h s s.property)),
    fun j x => ?_, fun x => (e x).trans (Fintype.prod_fiberwise a (fun s => f s x)).symm⟩
  dsimp only
  refine Small.mono (Small.prod (k := k) ?_) (Nat.mul_le_mul_left k ?_)
  · exact fun s _ => sm s x
  rw [Finset.card_univ]
  exact Fintype.card_subtype_le _

lemma contract [Nonempty S] [Fintype Y] {z : X × Y → ℚ}
    (h : Pure k (L.prod M) z) (hc : Fintype.card Y ≤ 2 ^ b) :
    Pure (k+b) L (fun x => ∑ y, z (x,y)) := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · simpa using const (k := k+b) L Small.zero
  obtain ⟨f,loc,sm,e⟩ := iff.mp h
  let (s : S) := Fintype.ofFinite (M.Leg s)
  refine iff.mpr ⟨fun s x => ∑ᶠ y : M.Leg s, f s (x,y.out),
    fun s _ _ h => finsum_congr (fun y => loc s _ _ ⟨h,M.refl ..⟩), ?_, ?_⟩
  · intro s x
    dsimp only
    rw [finsum_eq_sum_of_fintype]
    refine Small.sum (fun _ _ => sm _ _) ?_
    rw [Finset.card_univ]
    exact (Fintype.card_le_of_surjective (M.coord s)
      (fun y => ⟨_,M.coord_out s y⟩)).trans hc
  · intro x
    simp only [e]
    exact M.sum_factor _ (by simp) (fun s y => f s (x,y))
      fun s _ _ h => loc s _ _ ⟨L.refl ..,h⟩

end Pure

namespace Mixture

lemma mono (h : Mixture k r L t) (hk : k ≤ k') (hr : r ≤ r') : Mixture k' r' L t := by
  obtain ⟨I,_,z,c,p,e⟩ := h
  exact ⟨I, inferInstance, z, c.trans (pow_le_pow_right₀ one_le_two hr),
    fun i => (p i).mono hk, e⟩

lemma pull {a : Y → X} (h : Mixture k r L t) (ha : M.Local L a) :
    Mixture k r M (fun y => t (a y)) := by
  obtain ⟨I,_,z,c,p,e⟩ := h
  exact ⟨I, inferInstance, _, c, fun i => (p i).pull ha, fun _ => e _⟩

variable [Fintype S]

lemma entry (h : Mixture k r L t) (x : X) :
    Small (k * Fintype.card S + r) (t x) := by
  obtain ⟨I,_,z,c,p,e⟩ := h
  rw [e]
  exact Small.sum (fun i _ => (p i).entry x) (by simpa)

lemma mul (h : Mixture k r L t) (h' : Mixture k' r' L t') :
    Mixture (k+k') (r+r') L (fun x => t x * t' x) := by
  obtain ⟨I,_,z,c,p,e⟩ := h
  obtain ⟨J,_,z',c',p',e'⟩ := h'
  refine ⟨I × J, inferInstance, _, ?_, fun a => (p a.1).mul (p' a.2), ?_⟩
  · rw [Fintype.card_prod, pow_add]
    exact Nat.mul_le_mul c c'
  · intro x
    dsimp only
    rw [e, e', Finset.sum_mul]
    simp only [Finset.mul_sum, Fintype.sum_prod_type]

lemma map [Fintype S'] (h : Mixture k r L t) (a : S → S') :
    Mixture (k * Fintype.card S) r (L.map a) t := by
  obtain ⟨I,_,z,c,p,e⟩ := h
  exact ⟨I, inferInstance, z, c, fun i => (p i).map a, e⟩

variable [Nonempty S]

lemma contract [Fintype Y] {f : X × Y → ℚ} (h : Mixture k r (L.prod M) f)
    (hc : Fintype.card Y ≤ 2 ^ b) :
    Mixture (k+b) r L (fun x => ∑ y, f (x,y)) := by
  obtain ⟨I,_,z,c,p,e⟩ := h
  refine ⟨I, inferInstance, _, c, fun i => (p i).contract hc, fun x => ?_⟩
  simp only [e]
  exact Finset.sum_comm

lemma padded (h : Mixture k r L t) :
    ∃ z : Fin (2 ^ r) → X → ℚ, (∀ i, Pure k L (z i)) ∧ ∀ x, t x = ∑ i, z i x := by
  obtain ⟨I,_,z,c,p,e⟩ := h
  obtain ⟨a⟩ : Nonempty (I ↪ Fin (2 ^ r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  refine ⟨Function.extend a z (fun _ _ => 0), fun i => ?_, ?_⟩
  · by_cases hi : ∃ j, a j = i
    · obtain ⟨j,rfl⟩ := hi
      rw [a.injective.extend_apply]
      exact p j
    · rw [Function.extend_apply' _ _ _ hi]
      exact Pure.const L Small.zero
  · intro x
    apply (e x).trans
    refine Fintype.sum_of_injective a a.injective _ _ ?_ ?_
    · intro i hi
      rw [Function.extend_apply' _ _ _ hi]
    · intro i
      rw [a.injective.extend_apply]

end Mixture
end OAI.NumberTheory.RankCircuits.Modular
end
end
end

/- OAI_NumberTheory_RankCircuits_Modular_Approx -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Approximation calculus

As for tensor restrictions, tracking two rate losses (height and precision).
-/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular

open OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z : Type} {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
  {t t' : X → ℚ} {u : Y → ℚ} {v : Z → ℚ} {b k r b' k' r' : ℕ}

lemma applyK_eq [Fintype Y] (f : X × Y → ℚ) (u : Y → ℚ) (x : X) :
    applyK f u x = ∑ y, f (x,y) * u y := by
  rw [applyK, finsum_eq_sum_of_fintype]

namespace Approx

lemma mono (h : Approx b k r L t M u) (hb : b' ≤ b) (hk : k ≤ k') (hr : r ≤ r') :
    Approx b' k' r' L t M u := by
  obtain ⟨f,m,e⟩ := h
  exact ⟨f, m.mono hk hr, fun x => (e x).mono hb⟩

variable {X' Y' : Type} {L' : Layout S X'} {M' : Layout S Y'}

lemma pull [Finite Y] [Finite Y'] {a : X' → X}
    (h : Approx b k r L t M u) (ha : L'.Local L a)
    (e : Y' ≃ Y) (he : M'.Local M e) :
    Approx b k r L' (t ∘ a) M' (u ∘ e) := by
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite Y'
  obtain ⟨f,m,h⟩ := h
  have hh : (L'.prod M').Local (L.prod M) (fun p => (a p.1, e p.2)) :=
    fun s _ _ h => ⟨ha s h.1, he s h.2⟩
  refine ⟨_, m.pull hh, fun x => ?_⟩
  simpa only [Function.comp_apply, applyK_eq, ← e.sum_comp] using h (a x)

lemma pull_eq [Finite Y] [Finite Y'] {t' : X' → ℚ} {u' : Y' → ℚ}
    (h : Approx b k r L t M u)
    (a : X' → X) (ha : L'.Local L a) (e : Y' ≃ Y) (he : M'.Local M e)
    (ht : ∀ x, t' x = t (a x)) (hu : ∀ y, u' y = u (e y)) :
    Approx b k r L' t' M' u' := by
  rw [funext ht, funext hu]
  exact h.pull ha e he

lemma map [Fintype S] [Fintype S'] (h : Approx b k r L t M u)
    (a : S → S') :
    Approx b (k * Fintype.card S) r (L.map a) t (M.map a) u := by
  obtain ⟨f,m,h⟩ := h
  exact ⟨f, by rw [← Layout.map_prod]; exact m.map a, h⟩

variable [Fintype S] [Fintype Y]

lemma spectator [Fintype Z] {d : ℕ} (h : Approx (b + d) k r L t M u)
    (N : Layout S Z) (hv : ∀ z, Small d (v z)) :
    Approx b k r (L.prod N) (tmul t v) (M.prod N) (tmul u v) := by
  classical
  obtain ⟨f,m,e⟩ := h
  let A := (L.prod N).prod (M.prod N)
  have h₀ : A.Local (L.prod M) (fun p => (p.1.1, p.2.1)) :=
    fun _ _ _ h => ⟨h.1.1,h.2.1⟩
  have h₁ : A.Local N (fun p => p.1.2) := fun _ _ _ h => h.1.2
  have h₂ : A.Local N (fun p => p.2.2) := fun _ _ _ h => h.2.2
  refine ⟨_, (m.pull h₀).mul (Pure.eq h₁ h₂).mix, ?_⟩
  rintro ⟨x,z⟩
  rw [applyK_eq, Fintype.sum_prod_type]
  simp only [tmul_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Fintype.sum_ite_eq,
    ← mul_assoc, ← Finset.sum_mul]
  rw [← sub_mul, mul_comm, ← applyK_eq]
  exact Error.mul_left (hv z) (e x)

lemma spectator_left [Fintype Z] {d : ℕ} (h : Approx (b + d) k r L t M u)
    (N : Layout S Z) (hv : ∀ z, Small d (v z)) :
    Approx b k r (N.prod L) (tmul v t) (N.prod M) (tmul v u) :=
  (h.spectator N hv).pull_eq Prod.swap (fun _ _ _ h => ⟨h.2,h.1⟩)
    (Equiv.prodComm Z Y) (fun _ _ _ h => ⟨h.2,h.1⟩)
    (fun _ => mul_comm ..) (fun _ => mul_comm ..)

variable [Nonempty S] [Fintype Z]

lemma trans {d : ℕ} (h : Approx (b+1) k r L t M u)
    (h' : Approx (b+1+d+(k*Fintype.card S+r)) k' r' M u N v)
    (hc : Fintype.card Y ≤ 2 ^ d) :
    Approx b (k+k'+d) (r+r') L t N v := by
  obtain ⟨f,m,e⟩ := h
  obtain ⟨g,m',e'⟩ := h'
  have h₁ : ((L.prod N).prod M).Local (L.prod M) (fun p => (p.1.1, p.2)) :=
    fun _ _ _ h => ⟨h.1.1,h.2⟩
  have h₂ : ((L.prod N).prod M).Local (M.prod N) (fun p => (p.2, p.1.2)) :=
    fun _ _ _ h => ⟨h.2,h.1.2⟩
  refine ⟨_, ((m.pull h₁).mul (m'.pull h₂)).contract hc, fun x => ?_⟩
  rw [← sub_add_sub_cancel (t x) (applyK f u x)]
  apply (e x).add
  rw [applyK_eq, applyK_eq]
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (f := fun z y => f (x,y) * (g (y,z) * v z)),
    ← Finset.sum_sub_distrib]
  apply Error.sum _ hc
  intro y
  rw [← Finset.mul_sum, ← applyK_eq, ← mul_sub]
  exact Error.mul_left (m.entry _) (e' y)

lemma trans_scale {n c d : ℕ} (hn : 0 < n)
    (h : Approx ((b+1)*n) (k*n) (n/(c*2)) L t M u)
    (h' : Approx ((b+d+k*Fintype.card S+2)*n) (k'*n) (n/(c*2)) M u N v)
    (hc : Fintype.card Y ≤ 2 ^ (d*n)) :
    Approx (b*n) ((k+k'+d)*n) (n/c) L t N v := by
  rw [add_mul, add_mul]
  exact (trans (b := b*n)
    (h.mono (by rw [add_mul]; omega) le_rfl le_rfl)
    (h'.mono (by
      rw [mul_right_comm k, add_mul, add_mul, add_mul]
      have := Nat.div_le_self n (c*2)
      omega) le_rfl le_rfl)
    hc).mono le_rfl le_rfl (by rw [← Nat.div_div_eq_div_mul]; omega)

end Approx
end OAI.NumberTheory.RankCircuits.Modular
end
end
end

/- OAI_NumberTheory_RankCircuits_Modular_Calculus -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Comparison as a tensor-compatible preorder

The right precision for composition can depend on the height allowed by
the left approximation. For products we reduce to a single spectator,
clearing denominators. For exact restriction, clear denominators on all
local maps, then dyadically undo a single scalar factor.
-/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular

open OAI.NumberTheory.Transcendence.Tensor

open Filter

variable {S S' X Y Z : Type} {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
  {t t' : X → ℚ} {u : Y → ℚ} {v : Z → ℚ} {b k r b' k' r' : ℕ}

lemma card_words (X : Type*) [Fintype X] (n : ℕ) :
    Fintype.card (Fin n → X) ≤ 2 ^ (Fintype.card X * n) := by
  rw [Fintype.card_fun, Fintype.card_fin, pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _

namespace Comparison

lemma get (h : Comparison L t M u) (b : ℕ) {c : ℕ} (hc : 0 < c) :
    ∃ k : ℕ, ∀ᶠ n : ℕ in atTop,
      Approx (b*n) (k*n) (n/c) (L.pow n) (tpow t n) (M.pow n) (tpow u n) := by
  obtain ⟨k,h⟩ := h (max b c) (lt_of_lt_of_le hc (le_max_right ..))
  exact ⟨k, h.mono fun _ a => a.mono (Nat.mul_le_mul_right _ (le_max_left ..)) le_rfl
    (Nat.div_le_div_left (le_max_right ..) hc)⟩

variable [Finite S]

lemma map [Finite S'] (h : Comparison L t M u) (a : S → S') :
    Comparison (L.map a) t (M.map a) u := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite S'
  intro c hc
  obtain ⟨k,h⟩ := h c hc
  refine ⟨k * Fintype.card S, h.mono fun n hn => ?_⟩
  simpa only [Layout.pow, Layout.map_pi, mul_right_comm k n] using hn.map a

lemma of_pure [Finite Y] (u : Y → ℚ) {f : X × Y → ℚ}
    (hf : Pure k (L.prod M) f) :
    Comparison L (applyK f u) M u := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite Y
  intro c _
  refine ⟨k, Eventually.of_forall fun n => ?_⟩
  have ha : ((L.pow n).prod (M.pow n)).Local ((L.prod M).pow n)
      (fun p i => (p.1 i, p.2 i)) :=
    fun _ _ _ h i => ⟨h.1 i,h.2 i⟩
  refine ⟨_, ((hf.pow n).pull ha).mix.mono le_rfl (Nat.zero_le _), fun x => ?_⟩
  simp only [tpow_apply, applyK_eq, Fintype.prod_sum, Finset.prod_mul_distrib, sub_self]
  exact Error.zero

variable [Nonempty S]

lemma trans [Finite Y] [Finite Z] (h : Comparison L t M u) (h' : Comparison M u N v) :
    Comparison L t N v := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite Z
  intro c hc
  have hc' : 0 < c*2 := by positivity
  obtain ⟨k,h⟩ := h.get (c+1) hc'
  obtain ⟨k',h'⟩ := h'.get (c+Fintype.card Y+k*Fintype.card S+2) hc'
  refine ⟨k+k'+Fintype.card Y, ?_⟩
  filter_upwards [eventually_ge_atTop 1, h, h'] with n hn a a'
  exact Approx.trans_scale hn a a' (card_words Y n)

variable [Finite X]

private lemma scale_down (L : Layout S X) (t : X → ℚ)
    {a : ℚ} (h₀ : 0 ≤ a) (h₁ : a ≤ 1) :
    Comparison L (fun x => t x * a) L t := by
  classical
  let := Fintype.ofFinite S
  let := Fintype.ofFinite X
  obtain ⟨k,hk⟩ := bound_exists t
  intro c _
  refine ⟨c+k, Eventually.of_forall fun n => ?_⟩
  obtain ⟨z,hz,e⟩ := Small.round_unit ((c+k)*n)
    (pow_nonneg h₀ n) (pow_le_one₀ h₀ h₁)
  let A := L.pow n
  refine ⟨_, ((Pure.const _ hz).mul (Pure.eq (A.local_fst A) (A.local_snd A))).mix.mono
    le_rfl (Nat.zero_le _), fun x => ?_⟩
  simp only [applyK_eq, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Fintype.sum_ite_eq,
    tpow_apply, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [mul_comm z, ← mul_sub]
  rw [add_mul] at e
  exact Error.of_abs (abs_mul_tiny (abs_tpow_bound hk x) e)

lemma of_res [Finite Y] (h : M.Res u L t) : Comparison L t M u := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite Y
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨g,loc,eg⟩ := hf.factor_all
  obtain ⟨d,hd,hw⟩ := Whole.clear (fun z : S × (Y × X) => g z.1 z.2)
  obtain ⟨k,hk⟩ := Small.exists_forall hw
  let D := (d : ℚ) ^ Fintype.card S
  have hD : 1 ≤ D := one_le_pow₀ (by exact_mod_cast hd)
  have pD : 0 < D := zero_lt_one.trans_le hD
  let f' (p : X × Y) := f p.swap * D
  have hf' : Pure k (L.prod M) f' := Pure.iff.mpr
    ⟨fun s p => g s p.swap * d,
      fun s _ _ h => congrArg₂ _ (loc s _ _ ⟨h.2,h.1⟩) rfl,
      fun s p => hk (s,p.swap),
      fun p => by simp only [f', D, eg, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ]⟩
  have eqt : t = fun x => applyK f' u x * D⁻¹ := by
    funext x
    rw [e, finsum_eq_sum_of_fintype, applyK_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    dsimp only [f', Prod.swap]
    rw [mul_comm _ (u y), ← mul_assoc, mul_inv_cancel_right₀ pD.ne']
  rw [eqt]
  exact trans (scale_down L _ (inv_nonneg.mpr pD.le) (inv_le_one_of_one_le₀ hD))
    (of_pure u hf')

lemma refl (L : Layout S X) (t : X → ℚ) : Comparison L t L t :=
  of_res (L.res_refl t)

lemma scalar (L : Layout S X) (t : X → ℚ) (d : ℚ) :
    Comparison L (fun x => t x * d) L t :=
  of_res (Layout.res_mul t (L.pure_const d))

lemma unscale (L : Layout S X) (t : X → ℚ) {d : ℚ} (hd : d ≠ 0) :
    Comparison L t L (fun x => t x * d) := by
  simpa only [mul_inv_cancel_right₀ hd] using scalar L (fun x => t x * d) d⁻¹

variable [Finite Y] [Finite Z]

lemma swap (L : Layout S X) (t : X → ℚ) (M : Layout S Y) (u : Y → ℚ) :
    Comparison (L.prod M) (tmul t u) (M.prod L) (tmul u t) := by
  have e : tmul t u = fun p => tmul u t p.swap := funext fun _ => mul_comm ..
  rw [e]
  exact of_res (Layout.res_pull _ (fun _ _ _ h => ⟨h.2,h.1⟩))

omit [Nonempty S] [Finite X] in
private lemma spectator_small (h : Comparison L t M u) (N : Layout S Z)
    (hv : ∀ z, Small k (v z)) :
    Comparison (L.prod N) (tmul t v) (M.prod N) (tmul u v) := by
  let := Fintype.ofFinite S
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite Z
  intro c hc
  obtain ⟨d,h⟩ := h.get (c+k) hc
  refine ⟨d, h.mono fun n hn => ?_⟩
  rw [add_mul] at hn
  refine (hn.spectator (N.pow n) (Small.pow_entries hv)).pull_eq
    (Equiv.arrowProdEquivProdArrow (Fin n) _ _)
    (fun _ _ _ h => ⟨fun i => (h i).1, fun i => (h i).2⟩)
    (Equiv.arrowProdEquivProdArrow (Fin n) _ _)
    (fun _ _ _ h => ⟨fun i => (h i).1, fun i => (h i).2⟩)
    (fun _ => Finset.prod_mul_distrib)
    (fun _ => Finset.prod_mul_distrib)

lemma spectator (h : Comparison L t M u) (N : Layout S Z) (v : Z → ℚ) :
    Comparison (L.prod N) (tmul t v) (M.prod N) (tmul u v) := by
  obtain ⟨d,hd,hw⟩ := Whole.clear v
  obtain ⟨k,hk⟩ := Small.exists_forall hw
  refine (unscale _ _ (show (d : ℚ) ≠ 0 by positivity)).trans
    (trans ?_ (scalar _ _ d))
  simp only [tmul_apply, mul_assoc]
  exact h.spectator_small (v := fun z => v z * d) N hk

lemma spectator_left (h : Comparison L t M u) (N : Layout S Z) (v : Z → ℚ) :
    Comparison (N.prod L) (tmul v t) (N.prod M) (tmul v u) :=
  (swap _ _ _ _).trans ((h.spectator N v).trans (swap _ _ _ _))

lemma tmul {A : Type} [Finite A] {P : Layout S A} {w : A → ℚ}
    (h : Comparison L t M u) (h' : Comparison N v P w) :
    Comparison (L.prod N) (tmul t v) (M.prod P) (tmul u w) :=
  (h.spectator N v).trans (h'.spectator_left M u)

end Comparison
end OAI.NumberTheory.RankCircuits.Modular
end
end
end

/- OAI_NumberTheory_RankCircuits_Modular_Preserves -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Modular prices on possibly infinite site sets

`Preserves p` means pulling the price back to any finite set gives
a price respecting modular comparison. This form is convenient for
compactness arguments.
-/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Modular
open OAI.NumberTheory.Transcendence.Tensor

def Preserves {S : Type} {W : Finset S → ℝ} (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Price W (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℚ)) : Prop :=
  ∀ {I : Type} [Finite I] (f : I → S)
    {X Y : Type} [Finite X] [Finite Y] {L : Layout I X} {t : X → ℚ}
    {M : Layout I Y} {u : Y → ℚ},
    Comparison L t M u → p.val (L.map f) t ≤ p.val (M.map f) u

end OAI.NumberTheory.RankCircuits.Modular
end
end
end

/- OAI_NumberTheory_RankCircuits_ModGeo_Basic -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Modular

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Filter Topology
open scoped Classical


open OAI.NumberTheory.Transcendence.Tensor.WireGeometry

variable {S T U X : Type}

section
variable {w : Finset S → ℝ} {p : Price w (trivAV ℚ)}

lemma Preserves.respects [Finite S] (h : Preserves p) : Respects p := by
  intro X Y _ _ L t M u hc
  simpa only [Layout.map_id] using h id hc

lemma Respects.preserves [Finite S] (h : Respects p) : Preserves p :=
  fun f _ _ _ _ _ _ _ _ hc => h (hc.map f)

lemma Preserves.pull (h : Preserves p) (f : T → S) : Preserves (p.pull f) := by
  intro I _ g X Y _ _ L t M u hc
  simpa only [Price.pull_val, Layout.map_comp] using h (f ∘ g) hc

lemma Preserves.scale_triv (h : Preserves p) {r : ℝ} (hr : 0 < r) :
    Preserves (p.scale_triv hr) :=
  fun f _ _ _ _ _ _ _ _ hc => scaleBot_mono hr.le (h f hc)

end

/-- Modular-price bundle. -/
structure MPrice (S : Type) where
  W : Finset S → ℝ
  price : Price W (trivAV ℚ)
  preserves : Preserves price

namespace MPrice

variable (p : MPrice S)

lemma respects [Finite S] : Respects p.price := Preserves.respects p.preserves

/-- Site pseudodistance (pair width). -/
def d : Distance S := p.price.d

lemma d_nonneg (a b : S) : 0 ≤ p.d a b := p.price.d_nonneg ..

@[simp] lemma d_self (a : S) : p.d a a = 0 := p.price.d_self ..

lemma d_comm (a b : S) : p.d a b = p.d b a := p.price.d_comm ..

lemma d_triangle (a b c : S) : p.d a c ≤ p.d a b + p.d b c :=
  p.price.d_triangle ..

lemma isPseudo : IsPseudo p.d := p.price.isPseudo

lemma laws [Price.Geometry] : WireLaws p.d := Price.Geometry.laws p.price

lemma cat [Price.Geometry] {t : ℝ} (ht : t ∈ Set.Icc 0 1) {a b m : S}
    (h : Between p.d a b m t) (z : S) :
    p.d m z ^ 2 ≤ (1-t)*p.d a z ^ 2 + t*p.d b z ^ 2 - t*(1-t)*p.d a b ^ 2 :=
  Price.Geometry.cat p.price ht h z

lemma real_pair (a b : S) (X : Type) [Finite X] [Nonempty X] :
    p.price.real (Layout.wire a b X) (wire X ℚ) = p.d a b * Real.log (Nat.card X) :=
  p.price.real_pair a b X

lemma distances [Fintype S] : Distances S p.d :=
  ⟨p.W, p.price, p.respects, fun _ _ => rfl⟩

def pull (f : T → S) : MPrice T :=
  ⟨_, p.price.pull f, Preserves.pull p.preserves f⟩

@[simp] lemma pull_val (f : T → S) [Finite X] (L : Layout T X) (t : X → ℚ) :
    (p.pull f).price.val L t = p.price.val (L.map f) t := rfl

@[simp] lemma pull_d (f : T → S) (a b : T) :
    (p.pull f).d a b = p.d (f a) (f b) := p.price.pull_d ..

def scale (r : ℝ) (hr : 0 < r) : MPrice S :=
  ⟨_, p.price.scale_triv hr, Preserves.scale_triv p.preserves hr⟩

@[simp] lemma scale_val (r : ℝ) (hr : 0 < r) [Finite X] (L : Layout S X) (t : X → ℚ) :
    (p.scale r hr).price.val L t = scaleBot r (p.price.val L t) := rfl

@[simp] lemma scale_d (r : ℝ) (hr : 0 < r) (a b : S) :
    (p.scale r hr).d a b = r * p.d a b := rfl

/-- Extension along a map of sites. -/
structure Extends (q : MPrice T) (f : S → T) (p : MPrice S) : Prop where
  api : q.price.Extends f p.price

theorem Extends.refl : p.Extends id p := ⟨Price.Extends.refl _⟩

variable {p} {f : S → T} {q : MPrice T}

theorem Extends.val (h : q.Extends f p)
    [Finite X] (L : Layout S X) (t : X → ℚ) :
    q.price.val (L.map f) t = p.price.val L t := h.api L t

theorem Extends.d (h : q.Extends f p) (a b : S) :
    q.d (f a) (f b) = p.d a b := Price.Extends.d h.api a b

theorem Extends.trans {r : MPrice U} {g : T → U} (hr : r.Extends g q)
    (hq : q.Extends f p) : r.Extends (g ∘ f) p :=
  ⟨Price.Extends.trans hr.api hq.api⟩

theorem Extends.pull {a : U → T} {b : S → U}
    (h : q.Extends (a ∘ b) p) : (q.pull a).Extends b p :=
  ⟨Price.Extends.pull h.api⟩

theorem Extends.congr (h : q.Extends f p) {f' : S → T}
    (he : ∀ x, q.d (f' x) (f x) = 0) :
    q.Extends f' p :=
  ⟨Price.Extends.congr h.api he⟩

variable {I : Type*}

/-- Pointwise convergence of modular prices, including widths on
nonempty sets. -/
structure Converges (l : Filter I) (ps : I → MPrice S) (p : MPrice S) : Prop where
  val {X : Type} [Finite X] (L : Layout S X) (t : X → ℚ) :
    Tendsto (fun i => (ps i).price.val L t) l (𝓝 (p.price.val L t))
  d (a b : S) : Tendsto (fun i => (ps i).d a b) l (𝓝 (p.d a b))
  width (s : Finset S) : s.Nonempty → Tendsto (fun i => (ps i).W s) l (𝓝 (p.W s))

/-- Pointwise compactness for modular prices. It suffices to give an
eventual upper bound per pair. -/
theorem compact (u : Ultrafilter I) (ps : I → MPrice S)
    (hb : ∀ a b, ∃ C, ∀ᶠ i in u, (ps i).d a b ≤ C) :
    ∃ p, Converges u ps p := by
  obtain ⟨W,p,hv,hd,hw⟩ := Price.compact u (fun i => (ps i).price) hb
  refine ⟨⟨W,p,?_⟩, hv, hd, hw⟩
  intro J _ g X Y _ _ L t M v h
  exact le_of_tendsto_of_tendsto' (hv _ _) (hv _ _) (fun i => (ps i).preserves g h)

lemma Converges.extends_price {l : Filter I} [l.NeBot] {qs : I → MPrice T}
    (h : Converges l qs q) (he : ∀ᶠ i in l, (qs i).Extends f p) :
    q.Extends f p :=
  ⟨fun L t => tendsto_nhds_unique_of_eventuallyEq (h.val _ _) tendsto_const_nhds
    (he.mono (fun _ hi => hi.val L t))⟩

/-- Project a closed condition to distances. -/
theorem closed_d (P : MPrice S → Prop)
    (hP : ∀ {J : Type} (u : Ultrafilter J) (ps : J → MPrice S) (p),
       Converges u ps p → (∀ᶠ i in u, P (ps i)) → P p) :
    IsClosed {d | ∃ p : MPrice S, P p ∧ p.d = d} := by
  rw [isClosed_iff_ultrafilter]
  intro d u h hu
  change ∀ᶠ d' in u, ∃ p : MPrice S, P p ∧ p.d = d' at hu
  have : Nonempty (MPrice S) := by obtain ⟨_,p,_⟩ := hu.exists; exact ⟨p⟩
  choose! ps hps using (fun d' (h : ∃ p : MPrice S, P p ∧ p.d = d') => h)
  have hh : Tendsto (fun i => (ps i).d) u (𝓝 d) :=
    (tendsto_id'.mpr h).congr' (hu.mono fun i hi => (hps i hi).2.symm)
  simp only [tendsto_pi_nhds] at hh
  obtain ⟨p,hp⟩ := compact u ps fun a b =>
    ⟨d a b + 1, (hh a b).eventually (ge_mem_nhds (lt_add_one _))⟩
  exact ⟨p,hP u ps p hp (hu.mono fun i hi => (hps i hi).1),
    funext (fun a => funext (fun b => tendsto_nhds_unique (hp.d _ _) (hh a b)))⟩

end MPrice

theorem distances_iff [Fintype S] (d : Distance S) :
    Distances S d ↔ ∃ p : MPrice S, p.d = d := by
  constructor
  · rintro ⟨W,p,hp,h⟩
    exact ⟨⟨W,p,hp.preserves⟩, funext fun a => funext fun b => (h a b).symm⟩
  · rintro ⟨p,rfl⟩; exact p.distances

theorem closed_distances (S : Type) [Fintype S] :
    IsClosed {d | Distances S d} := by
  simpa only [true_and, distances_iff] using
    MPrice.closed_d (fun _ : MPrice S => True) (fun _ _ _ _ _ => trivial)

lemma Distances.pull [Fintype S] [Fintype T] {d : Distance S}
    (h : Distances S d) (f : T → S) : Distances T (d.pull f) := by
  obtain ⟨p,rfl⟩ := (distances_iff _).mp h
  exact (distances_iff _).mpr ⟨p.pull f, by ext; simp [Distance.pull]⟩

lemma Distances.smul [Fintype S] {d : Distance S}
    (h : Distances S d) (r : ℝ) (hr : 0 < r) : Distances S (r • d) := by
  obtain ⟨p,rfl⟩ := (distances_iff _).mp h
  exact (p.scale r hr).distances

end OAI.NumberTheory.RankCircuits.Modular
end
end
end

/- OAI_NumberTheory_RankCircuits_PF_Protocol -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

structure Pattern (V : Type) where
  Y : Type
  [finiteY : Fintype Y]
  L : Layout V Y
  pat : Y → ℕ
  bit : ∀ y, pat y ≤ 1
  hits : ∃ y, pat y = 1

instance {V : Type} (x : Pattern V) : Fintype x.Y := x.finiteY

structure Tune (V : Type) extends Pattern V where
  /-- Copies per broadcast bit -/
  c : ℕ
  cpos : 0 < c
  /-- Cost per pattern copy -/
  m : ℝ
  mpos : 0 < m
  /-- Precision penalty -/
  μ : ℝ
  μpos : 0 < μ

namespace Pattern
variable {V : Type} (P : Pattern V)

/-- cost expansion coefficient -/
def C : ℕ := max 1 (Nat.clog 2 (Fintype.card P.Y))

def rat (n) (yy : Fin n → P.Y) : ℚ := tpow (fun y => (P.pat y : ℚ)) n yy

end Pattern

/-- The circle reduction map. -/
def res : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _

/-- Reduction of rationals. -/
def resQ : ℚ →+ UnitAddCircle := res.comp (Rat.castHom ℝ).toAddMonoidHom

def err (τ : ℕ) : ℝ := (2 ^ τ)⁻¹

@[simp] lemma err_pos (τ) : 0 < err τ := by unfold err; positivity


variable {V X : Type}

namespace Pattern

open Modular

def Answers (P : Pattern V) (L : Layout V X) (u : X → UnitAddCircle)
    (τ n k r : ℕ) : Prop :=
  ∃ f : X × (Fin n → P.Y) → ℚ, Mixture k r (L.prod (P.L.pow n)) f ∧
    ∀ x, ‖u x - resQ (∑ y, f (x,y) * P.rat n y)‖ ≤ err τ

variable {P : Pattern V} {L : Layout V X} {u : X → UnitAddCircle} {τ n k r : ℕ}
  [Fintype V]

lemma Answers.succ (h : P.Answers L u τ n k r) : P.Answers L u τ (n+1) k r := by
  classical
  obtain ⟨y,hy⟩ := P.hits
  obtain ⟨f,hf,he⟩ := h
  let L' := L.prod (P.L.pow (n+1))
  have ha : L'.Local (L.prod (P.L.pow n)) (fun a => (a.1, Fin.tail a.2)) :=
    fun _ _ _ e => ⟨e.1, fun _ => e.2 _⟩
  have hb : L'.Local P.L (fun a => a.2 0) := fun _ _ _ e => e.2 _
  have hc : L'.Local P.L (fun _ => y) := fun _ _ _ _ => Layout.refl ..
  refine ⟨_, (hf.pull ha).mul (Pure.eq hb hc).mix, fun x => ?_⟩
  rw [← (Fin.consEquiv (fun _ => P.Y)).sum_comp, Fintype.sum_prod_type_right]
  simpa [rat, tpow_apply, Fin.prod_univ_succ, hy, Fin.consEquiv] using he x


lemma Answers.mono {n' k' r'} (h : P.Answers L u τ n k r)
    (hn : n ≤ n') (hk : k ≤ k') (hr : r ≤ r') : P.Answers L u τ n' k' r' := by
  induction n', hn using Nat.le_induction with
  | base => obtain ⟨f,hf,e⟩ := h; exact ⟨f,hf.mono hk hr,e⟩
  | succ n _ ih => exact ih.succ

end Pattern

variable {I : Type} [Fintype I] {d τ : ℕ}

lemma err_sum {f : I → UnitAddCircle} (h : ∀ i, ‖f i‖ ≤ err (τ+d))
    (hd : Fintype.card I ≤ 2^d) : ‖∑ i, f i‖ ≤ err τ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold err
  rw [pow_add, mul_inv]
  have hc : (Fintype.card I : ℝ) ≤ 2^d := by exact_mod_cast hd
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  field_simp

def Tiny (u : X → UnitAddCircle) (τ : ℕ) : Prop := ∀ x, ‖u x‖ ≤ err τ

namespace Tune

def Answer (P : Tune V) (L : Layout V X) (u : X → UnitAddCircle)
    (τ n : ℕ) : Prop :=
  P.Answers L u τ n (τ + P.C*n) (n / P.c)

def Serves (P : Tune V) (L : Layout V X) (u : X → UnitAddCircle)
    (τ : ℕ) (b : ℝ) : Prop :=
  Tiny u τ ∨ ∃ n : ℕ, P.m * n ≤ b ∧ P.Answer L u τ n


variable {P : Tune V} {L : Layout V X} {u : X → UnitAddCircle} {n : ℕ} {b : ℝ}

lemma Serves.mono {b'} (h : P.Serves L u τ b) (le : b ≤ b') : P.Serves L u τ b' := by
  rcases h with h | ⟨n,c,h⟩
  · exact .inl h
  · exact .inr ⟨n,c.trans le,h⟩

lemma serves_limit (h : ∀ b', b < b' → P.Serves L u τ b') : P.Serves L u τ b := by
  classical
  by_cases ht : Tiny u τ
  · exact .inl ht
  obtain ⟨n,_,h'⟩ := (h (b+1) (by linarith)).resolve_left ht
  let hex : ∃ n, P.Answer L u τ n := ⟨_,h'⟩
  refine .inr ⟨_, ?_, Nat.find_spec hex⟩
  refine le_of_forall_gt_imp_ge_of_dense (fun b' hb' => ?_)
  obtain ⟨n',hn',ha'⟩ := (h b' hb').resolve_left ht
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.find_min' hex ha')) P.mpos.le).trans hn'

open Modular

variable [Fintype V] [Nonempty V]

lemma Serves.answer (h : P.Serves L u τ b) (hb : b < P.m * (n + (1:ℝ))) :
    P.Answer L u τ n := by
  rcases h with h | ⟨n',b',h⟩
  · refine ⟨_, ((Pure.const _ Small.zero).mix.mono le_rfl (Nat.zero_le _)), ?_⟩
    simpa [Tiny] using h
  · have hle : n' ≤ n := by
      have hh := (mul_lt_mul_iff_right₀ P.mpos).mp (b'.trans_lt hb)
      exact Nat.le_of_lt_succ (by exact_mod_cast hh)
    exact Pattern.Answers.mono h hle (by gcongr) (by gcongr)


lemma serves_sum {u : I → X → UnitAddCircle}
    (hd : Fintype.card I ≤ 2^d) (h : ∀ i, P.Serves L (u i) (τ+d) b) :
    P.Serves L (fun x => ∑ i, u i x) τ (b + P.m * P.c * d) := by
  rcases lt_or_ge b 0 with hb | hb
  · refine .inl (fun x => err_sum (fun i => ?_) hd)
    rcases h i with ht | ⟨n,c,_⟩
    · exact ht x
    · exact (hb.not_ge ((mul_nonneg P.mpos.le (Nat.cast_nonneg _)).trans c)).elim
  let n := ⌊b / P.m⌋₊
  have m1 : P.m * n ≤ b := by
    rw [mul_comm]
    exact (le_div_iff₀ P.mpos).mp (Nat.floor_le (div_nonneg hb P.mpos.le))
  have m2 : b < P.m * (n + (1:ℝ)) := by
    rw [mul_comm]
    exact (div_lt_iff₀ P.mpos).mp (Nat.lt_floor_add_one _)
  refine .inr ⟨n + P.c*d, by push_cast; linarith only [m1], ?_⟩
  have H i : P.Answer L (u i) (τ+d) n :=
    (h i).answer m2
  apply Pattern.Answers.mono (n := n) (k := τ+d + P.C*n) (r := d+n/P.c)
  · choose f hf he using H
    refine ⟨fun a => ∑ i, f i a, ?_, ?_⟩
    · choose z hz e using fun i => (hf i).padded
      refine ⟨I × Fin (2^(n/P.c)), inferInstance, _, ?_, fun i => hz i.1 i.2, ?_⟩
      · rw [Fintype.card_prod, Fintype.card_fin, pow_add]; gcongr
      · simp only [e, Fintype.sum_prod_type, implies_true]
    · intro x
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm, map_sum, ← Finset.sum_sub_distrib]
      exact err_sum (fun i => he i x) hd
  · omega
  · have hc : 1 ≤ P.C := le_max_left _ _
    have hcd : d ≤ P.C * (P.c * d) := by
      simpa using Nat.mul_le_mul hc (Nat.mul_le_mul_right d (show 1 ≤ P.c from P.cpos))
    rw [Nat.mul_add P.C]
    omega
  · rw [Nat.add_mul_div_left _ _ P.cpos]
    omega


end Tune

lemma bounded_factors [Fintype V] [Nonempty V]
    {L : Layout V X} {g : X → ℕ} {a : ℕ}
    (h : L.Pure g) (ha : ∀ x, g x ≤ a) :
    ∃ f : V → X → ℕ, (∀ i, L.At i (f i)) ∧ (∀ i x, f i x ≤ a) ∧
      ∀ x, g x = ∏ i, f i x := by
  obtain ⟨f,hf,e⟩ := h.factor_all
  refine ⟨fun i x => min (f i x) a, fun i x y h => by simp only [hf i x y h],
    fun _ _ => min_le_right .., fun x => ?_⟩
  rcases Nat.eq_zero_or_pos (g x) with h|h
  · refine le_antisymm (by omega) ?_
    rw [e]
    exact Finset.prod_le_prod (fun _ _ => min_le_left ..)
  rw [e]
  refine Finset.prod_congr rfl (fun i hi => (min_eq_left ?_).symm)
  exact (Nat.le_of_dvd h (by rw [e]; exact Finset.dvd_prod_of_mem _ hi)).trans (ha x)

/-- Zero-one valued pure. -/
def Box (L : Layout V X) (g : X → ℕ) : Prop :=
  L.Pure g ∧ ∀ x, g x ≤ 1

open Modular

lemma Box.small [Fintype V] [Nonempty V] {L : Layout V X} {g : X → ℕ} (h : Box L g) :
    Pure 0 L (fun x => g x) := by
  obtain ⟨f,hf,h1,e⟩ := bounded_factors h.1 h.2
  refine Pure.iff.mpr ⟨fun i x => f i x, fun i x y h => by simp only [hf i x y h],
    fun i x => ⟨by rw [abs_of_nonneg (Nat.cast_nonneg _),pow_zero]; change (f i x : ℚ) ≤ 1; exact_mod_cast h1 i x, f i x, by simp⟩, fun x => by rw [e, Nat.cast_prod]⟩


lemma norm_res (r : ℝ) : ‖res r‖ ≤ |r| := by
  exact QuotientAddGroup.norm_mk_le_norm

lemma dyadic (u : UnitAddCircle) (τ : ℕ) :
    ∃ q : ℚ, Small τ q ∧ ‖u - resQ q‖ ≤ err τ := by
  let r : ℝ := AddCircle.equivIco 1 0 u
  have h : res r = u := AddCircle.coe_equivIco
  have hr : 0 ≤ r ∧ r < 0 + 1 := (AddCircle.equivIco 1 0 u).property
  let z := ⌊r * 2^τ⌋
  have h₁ : 1 ≤ 2^τ := Nat.one_le_two_pow
  have hz : 0 ≤ z ∧ z ≤ 2^τ := by
    constructor
    · exact Int.floor_nonneg.mpr (mul_nonneg hr.1 (by positivity))
    · have hl : (z:ℝ) ≤ 2^τ :=
        (Int.floor_le _).trans (mul_le_of_le_one_left (by positivity) (by linarith [hr.2]))
      exact_mod_cast hl
  refine ⟨z / 2^τ, ⟨?_, z, div_mul_cancel₀ _ (by positivity)⟩, ?_⟩
  · have h₂ : (1:ℚ) ≤ 2^τ := by exact_mod_cast h₁
    have h₃ : (z:ℚ) ≤ 2^τ := by exact_mod_cast hz.2
    have h₄ : (0:ℚ) ≤ z := by exact_mod_cast hz.1
    rw [abs_of_nonneg (div_nonneg h₄ (by positivity))]
    exact ((div_le_one (by positivity)).mpr h₃).trans h₂
  change ‖u - res (Rat.cast _)‖ ≤ _
  rw [← h, ← map_sub]
  refine (norm_res _).trans ?_
  push_cast
  rw [← mul_div_cancel_right₀ r (by positivity : (2:ℝ)^τ ≠ 0), ← sub_div]
  have h₅ : (z:ℝ) ≤ r * 2^τ := Int.floor_le _
  have h₆ : r * 2^τ < (z:ℝ) + 1 := Int.lt_floor_add_one _
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr h₅) (by positivity)),err,← one_div]
  exact div_le_div_of_nonneg_right (by linarith only [h₆]) (by positivity)


lemma Box.pull {Y} {L : Layout V X} {g : X → ℕ} (h : Box L g)
    {M : Layout V Y} {f : Y → X} (hf : M.Local L f) :
    Box M (fun y => g (f y)) :=
  ⟨h.1.pull hf, fun _ => h.2 _⟩

namespace Pattern

def word (P : Pattern V) (n) : (Fin n → P.Y) → ℕ := tpow P.pat n

lemma word_le (P : Pattern V) (n y) : P.word n y ≤ 1 := by
  rw [word, tpow_apply]
  exact Finset.prod_le_one (fun _ _ => P.bit _)

lemma rat_eq (P : Pattern V) (n y) : P.rat n y = ↑(P.word n y) := by
  simp [rat, word]

end Pattern


namespace Tune

variable [Fintype V] [Nonempty V] (P : Tune V)

lemma serves_pattern {L : Layout V X} {n} {g}
    (h : Box (L.prod (P.L.pow n)) g) (z : UnitAddCircle) (τ) :
    P.Serves L (fun x => ∑ y, (g (x,y) * P.word n y) • z) τ (P.m*n) := by
  obtain ⟨q,hq,e⟩ := dyadic z (τ+P.C*n)
  refine .inr ⟨n,le_rfl, _, ((Pure.const _ hq).mul h.small).mix.mono le_rfl
    (Nat.zero_le _), fun x => ?_⟩
  rw [map_sum, ← Finset.sum_sub_distrib]
  apply err_sum (d := P.C*n)
  · intro y
    rw [Pattern.rat_eq, mul_assoc, ← Nat.cast_mul, mul_comm q, ← nsmul_eq_mul,
      map_nsmul, ← smul_sub]
    have h' : g (x,y) * P.word n y ≤ 1 := Nat.mul_le_mul (h.2 (x,y)) (P.word_le n y)
    rcases Nat.eq_zero_or_pos (g (x,y) * P.word n y) with hz|hz
    · simpa [hz] using (err_pos _).le
    · simpa [show g (x,y) * P.word n y = 1 by omega] using e
  rw [pow_mul, Fintype.card_fun, Fintype.card_fin]
  apply Nat.pow_le_pow_left
  exact (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (le_max_right ..))


lemma serves_box {L : Layout V X} {g} (h : Box L g) (z : UnitAddCircle) (τ) :
    P.Serves L (fun x => g x • z) τ 0 := by
  have hf : (L.prod (P.L.pow 0)).Local L Prod.fst := fun _ _ _ e => e.1
  simpa [Pattern.word] using P.serves_pattern (h.pull hf) z τ

end Tune
end OAI.NumberTheory.RankCircuits.PF
end
end
end

/- OAI_NumberTheory_RankCircuits_PF_Query -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

structure Market (V S : Type) extends Tune V where
  ultra : Ultrafilter ℕ
  ρ : ℕ → ℝ
  ρpos : ∀ n, 0 < ρ n
  ρsmall : Filter.Tendsto ρ ultra (nhds 0)
  inc : V → S
  split : ∃ r, r ∘ inc = id

variable {V S A X Y Z K : Type} [Field K]

def Admits (v : AbsoluteValue K ℝ) (χ : K →+ UnitAddCircle) (β : ℝ) : Prop :=
  ∀ z, ‖χ z‖ ≤ exp β * v z

structure Session (P : Market V S) (K : Type) [Field K] where
  v : AbsoluteValue K ℝ
  na : Bool
  k : ℝ
  knn : 0 ≤ k
  kle : k ≤ P.μ
  nat : na = true → ∀ n : ℕ, v n ≤ 1
  arch : na = false → ∀ n : ℕ, v n = n
  test : ∃ χ : K →+ UnitAddCircle, Admits v χ 0 ∧ 1/8 < ‖χ 1‖

lemma log2pos : 0 < log 2 := Real.log_pos (by norm_num)

def bits (X : Type) : ℕ := Nat.clog 2 (Nat.card X)

def fmt (X : Type) : ℝ := log (Nat.card X)

lemma card_le_bits (X : Type) [Fintype X] : Fintype.card X ≤ 2 ^ bits X := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.le_pow_clog (by decide) _


lemma fmt_nonneg (X : Type) : 0 ≤ fmt X := by
  unfold fmt
  rcases Nat.eq_zero_or_pos (Nat.card X) with h|h
  · simp [h]
  exact Real.log_nonneg (Nat.one_le_cast.mpr h)

lemma bits_le (X : Type) : (bits X : ℝ) * log 2 ≤ 2 * fmt X := by
  rcases le_or_gt (Nat.card X) 1 with hx | hx
  · have : bits X ≤ 0 := (Nat.clog_le_iff_le_pow (by decide)).mpr (by simpa)
    rw [Nat.eq_zero_of_le_zero this, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by norm_num) (fmt_nonneg X)
  have hlo : log 2 ≤ fmt X := Real.log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ Nat.card X from hx))
  let b := ⌈fmt X / log 2⌉₊
  have he : fmt X ≤ b * log 2 := (div_le_iff₀ log2pos).mp (Nat.le_ceil _)
  have h := Real.exp_le_exp.mpr he
  rw [fmt, Real.exp_log (Nat.cast_pos.mpr (by omega)), Real.exp_nat_mul, Real.exp_log (by norm_num)] at h
  have : bits X ≤ b := (Nat.clog_le_iff_le_pow (by decide)).mpr (by exact_mod_cast h)
  have hceil : (b:ℝ) < fmt X / log 2 + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (fmt_nonneg X) log2pos.le)
  have ub := mul_lt_mul_of_pos_right hceil log2pos
  rw [add_mul,div_mul_cancel₀ _ log2pos.ne',one_mul] at ub
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr this) log2pos.le).trans (by linarith only [ub,hlo])

lemma nonempty_tensor {T : X → K} (h : T ≠ 0) : Nonempty X := by
  by_contra! hempty; exact h (Subsingleton.elim ..)

variable {P : Market V S}

namespace Session

variable (s : Session P K)

def ht (T : X → K) : ℝ := log (⨆ x, s.v (T x))

lemma ht_spec [Finite X] {T : X → K} (h : T ≠ 0) :
    (∀ x, s.v (T x) ≤ exp (s.ht T)) ∧
      ∃ x, T x ≠ 0 ∧ s.v (T x) = exp (s.ht T) := by
  have := nonempty_tensor h
  obtain ⟨x,hx⟩ := Finite.exists_max (fun x => s.v (T x))

  obtain ⟨y,hy⟩ : ∃ y, T y ≠ 0 := Function.ne_iff.mp h
  have hp : 0 < s.v (T x) := (s.v.pos hy).trans_le (hx y)
  have he : (⨆ y, s.v (T y)) = s.v (T x) :=
    le_antisymm (ciSup_le hx) (le_ciSup (Set.finite_range (fun x => s.v (T x))).bddAbove x)
  rw [ht, he, Real.exp_log hp]
  exact ⟨hx, x, fun h => by simp [h] at hp, rfl⟩

end Session

def reply [Fintype X] (g : A × X → ℕ) (χ : K →+ UnitAddCircle)
    (T : X → K) (a : A) : UnitAddCircle :=
  ∑ x, g (a,x) • χ (T x)

lemma Box.descend (P : Market V S) {M : Layout V A} {g}
    (h : Box (M.map P.inc) g) : Box M g := by
  obtain ⟨r,hr⟩ := P.split
  refine ⟨?_,h.2⟩
  simpa [← Layout.map_comp, hr, Layout.map_id] using h.1.map r

namespace Session

variable [Fintype X]

def Good (s : Session P K) (L : Layout S X) (T : X → K) (b : ℝ) : Prop :=
  ∀ ⦃A : Type⦄ (M : Layout V A) {g}, Box ((M.map P.inc).prod L) g →
    ∀ {χ β}, Admits s.v χ β → ∀ τ,
      P.Serves M (reply g χ T) τ (b + P.μ * τ * log 2 + s.k * β)

def q (s : Session P K) (L : Layout S X) (T : X → K) : ℝ :=
  sInf {b | s.Good L T b}


end Session

lemma Admits.mul {v : AbsoluteValue K ℝ} {χ β} (h : Admits v χ β)
    {z : K} {r : ℝ} (hz : v z ≤ exp r) :
    Admits v (χ.comp (AddMonoidHom.mulLeft z)) (β + r) := by
  intro w
  refine (h (z*w)).trans ?_
  rw [map_mul, Real.exp_add]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le) (v.nonneg _)

lemma box_eq [Finite Y] [DecidableEq Y] {L : Layout S X} {M : Layout S Y} {f g}
    (hf : L.Local M f) (hg : L.Local M g) :
    Box L (fun x => if f x = g x then 1 else 0) :=
  ⟨Layout.pure_eq hf hg, fun _ => by dsimp; split <;> decide⟩

namespace Session

variable [Fintype X] {s : Session P K} {L : Layout S X} {T : X → K} {b : ℝ}

lemma Good.lower (h : s.Good L T b) (ht : T ≠ 0) :
    s.k * s.ht T - P.μ * 3 * log 2 ≤ b := by
  classical
  obtain ⟨χ,hχ,h1⟩ := s.test
  obtain ⟨x,hx,e⟩ := (s.ht_spec ht).2
  have hz : s.v (T x)⁻¹ ≤ exp (-s.ht T) := by rw [map_inv₀, e, Real.exp_neg]
  let g (a : P.Y × X) := if x = a.2 then (1:ℕ) else 0
  have hb : Box ((P.L.map P.inc).prod L) g :=
    box_eq (M := L) (fun _ _ _ _ => Layout.refl ..) (fun _ _ _ h => h.2)

  rcases h P.L hb (hχ.mul hz) 3 with tiny | ⟨n,c,_⟩
  · have := tiny P.hits.choose
    simp [reply,g,ite_smul,hx] at this
    norm_num [err] at this
    linarith only [h1,this]
  push_cast at c
  linarith only [c, mul_nonneg P.mpos.le (Nat.cast_nonneg (α := ℝ) n)]

lemma Good.bound (h : s.Good L T b) (ht : T ≠ 0) : s.q L T ≤ b :=
  csInf_le ⟨_, fun _ hb => Good.lower hb ht⟩ h

lemma fee {A : Type} {M : Layout V A} {g χ β} {τ : ℕ} (ht : T ≠ 0)
    (hg : Box ((M.map P.inc).prod L) g) (hχ : Admits s.v χ β)
    (h : ¬ Tiny (reply g χ T) τ) :
    0 ≤ s.ht T + β + τ * log 2 + fmt X := by
  by_contra! hh
  apply h
  intro a
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (exp (β + s.ht T)) ?_).trans ?_)
  · intro x _
    have hp : ‖χ (T x)‖ ≤ exp (β + s.ht T) := by
      rw [Real.exp_add]
      exact (hχ _).trans (mul_le_mul_of_nonneg_left ((s.ht_spec ht).1 x) (Real.exp_pos _).le)
    have := hg.2 (a,x)
    interval_cases g (a,x)
    · simpa using (Real.exp_pos (β + s.ht T)).le
    · simpa
  · have := nonempty_tensor ht
    have H := Real.exp_le_exp.mpr (show fmt X + (β + s.ht T) ≤ -(τ * log 2) from by linarith only [hh])
    rw [Finset.card_univ, nsmul_eq_mul]
    rwa [Real.exp_add, fmt, Nat.card_eq_fintype_card, Real.exp_log (by positivity), Real.exp_neg,
      Real.exp_nat_mul, Real.exp_log (by norm_num)] at H


variable [Fintype V] [Nonempty V]

lemma direct {M : Layout V A} {g} (hg : Box ((M.map P.inc).prod L) g)
    (χ : K →+ UnitAddCircle) (T : X → K) (τ) :
    P.Serves M (reply g χ T) τ (P.m * P.c * bits X) := by
  unfold reply
  rw [← zero_add (_ * _ * _)]
  refine Tune.serves_sum (card_le_bits _) (fun x => ?_)
  have hf : (M.map P.inc).Local ((M.map P.inc).prod L) (fun a => (a,x)) :=
    fun _ _ _ h => ⟨h,Layout.refl ..⟩
  exact P.serves_box ((hg.pull hf).descend P) _ _

variable (s L)

lemma direct_good (ht : T ≠ 0) :
    s.Good L T (P.m * P.c * bits X + s.k * (s.ht T + fmt X)) := by
  intro A M g hg χ β hχ τ
  by_cases h : Tiny (reply g χ T) τ
  · exact .inl h
  refine (direct hg χ T τ).mono ?_
  have f := mul_nonneg s.knn (fee ht hg hχ h)
  have k := mul_le_mul_of_nonneg_right s.kle
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) τ) log2pos.le)
  linarith only [f,k]

lemma good (ht : T ≠ 0) : s.Good L T (s.q L T) := by
  intro A M g hg χ β hχ τ
  refine Tune.serves_limit (fun b hb => ?_)
  have h : s.q L T < b - s.k * β - P.μ * τ * log 2 := by linarith only [hb]
  have hne : {a | s.Good L T a}.Nonempty := ⟨_, s.direct_good L ht⟩
  obtain ⟨a,ha,ha'⟩ := exists_lt_of_csInf_lt hne h
  change s.Good L T a at ha
  exact (ha M hg hχ τ).mono (by linarith only [ha'])

end Session
end OAI.NumberTheory.RankCircuits.PF
end
end
end

/- OAI_NumberTheory_RankCircuits_PF_Rules -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Elementary rules for raw query costs. -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open OAI.NumberTheory.ExtendedRiemannHypothesis
open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

lemma Box.mul {L : Layout S X} {g h} (hg : Box L g) (hh : Box L h) :
    Box L (fun x => g x * h x) :=
  ⟨hg.1.mul hh.1, fun x => by dsimp; exact Nat.mul_le_mul (hg.2 x) (hh.2 x)⟩

namespace Market

def fee (P : Market V S) : ℝ := P.m * P.c + P.μ * log 2

def spread (P : Market V S) : ℝ := 2 * P.fee / log 2

lemma fee_pos (P : Market V S) : 0 < P.fee := by
  exact add_pos (mul_pos P.mpos (Nat.cast_pos.mpr P.cpos)) (mul_pos P.μpos log2pos)

lemma spread_pos (P : Market V S) : 0 < P.spread := by
  exact div_pos (mul_pos (by norm_num) P.fee_pos) log2pos

/-- Already including the kβ part of the budget. -/
def Quote (P : Market V S) (M : Layout V A) (u : A → UnitAddCircle) (b : ℝ) : Prop :=
  ∀ τ, P.Serves M u τ (b + P.μ * τ * log 2)


variable {M : Layout V A} {u v : A → UnitAddCircle} {b c : ℝ}

lemma Quote.mono (h : P.Quote M u b) (e : b ≤ c) : P.Quote M u c :=
  fun τ => (h τ).mono (add_le_add_left e _)

lemma Quote.adjust (h : P.Quote M u b) (he : ∀ a, v a = u a) (e : b ≤ c) :
    P.Quote M v c :=
  (funext he).symm ▸ h.mono e

variable [Fintype V] [Nonempty V]

lemma quote_sum {I : Type} [Fintype I] {u : I → A → UnitAddCircle} {d : ℕ}
    (hd : Fintype.card I ≤ 2^d) (h : ∀ i, P.Quote M (u i) b) :
    P.Quote M (fun a => ∑ i, u i a) (b + P.fee * d) :=
  fun τ => (Tune.serves_sum hd (fun i => h i (τ+d))).mono (by unfold fee; push_cast; exact le_of_eq (by ring))

lemma Quote.add (hu : P.Quote M u b) (hv : P.Quote M v c) :
    P.Quote M (fun a => u a + v a) (max b c + P.fee) := by
  let w : Bool → _ := fun b => if b then u else v
  have h (i : Bool) : P.Quote M (w i) (max b c) := by
    cases i
    · exact hv.mono (le_max_right ..)
    · exact hu.mono (le_max_left ..)
  simpa [w] using quote_sum (d := 1) (by simp) h

end Market

namespace Session

variable [Fintype X] [Fintype Y] [Fintype V] [Nonempty V]
  (s : Session P K) {T : X → K} {U : Y → K}
  {L : Layout S X} {N : Layout S Y} {M : Layout V A}


omit [Fintype V] [Nonempty V] in
lemma upper (ht : T ≠ 0) {b : ℝ}
    (h : ∀ {A : Type} (M : Layout V A) {g}, Box ((M.map P.inc).prod L) g →
      ∀ {χ β}, Admits s.v χ β → P.Quote M (reply g χ T) (b + s.k * β)) :
    s.q L T ≤ b :=
  by
    refine Good.bound ?_ ht
    intro A M g hg χ β hχ τ
    exact (h M hg hχ τ).mono (by linarith only)

lemma ask (ht : T ≠ 0) {g χ β}
    (hg : Box ((M.map P.inc).prod L) g) (hχ : Admits s.v χ β) :
    P.Quote M (reply g χ T) (s.q L T + s.k * β) :=
  fun τ => (s.good L ht M hg hχ τ).mono (by linarith only)

lemma q_iso_le (ht : T ≠ 0) (hu : U ≠ 0)
    (e : Y ≃ X) (he : N.Local L e) (h : ∀ y, T (e y) = U y) :
    s.q L T ≤ s.q N U := by
  refine s.upper ht ?_
  intro A M g hg χ β hχ
  have hf : ((M.map P.inc).prod N).Local ((M.map P.inc).prod L) (fun a => (a.1,e a.2)) :=
    fun _ _ _ h => ⟨h.1, he _ h.2⟩
  exact (s.ask hu (hg.pull hf) hχ).adjust (by simp only [reply, ← e.sum_comp, h, implies_true]) le_rfl

lemma q_collapse (ht : T ≠ 0) (f : S → S) (hf : f ∘ P.inc = P.inc) :
    s.q L T ≤ s.q (L.map f) T := by
  refine s.upper ht ?_
  intro A M g hg χ β hχ
  refine s.ask ht ⟨?_,hg.2⟩ hχ
  simpa [Layout.map_prod, ← Layout.map_comp, hf] using hg.1.map f

variable (L)

lemma q_add {U : X → K} (ht : T ≠ 0) (hu : U ≠ 0) (ha : T + U ≠ 0) :
    s.q L (T + U) ≤ max (s.q L T) (s.q L U) + P.fee := by
  refine s.upper ha ?_
  intro A M g hg χ β hχ
  exact ((s.ask ht hg hχ).add (s.ask hu hg hχ)).adjust
    (by simp [reply, Finset.sum_add_distrib]) (by rw [max_add_add_right]; linarith only)


lemma q_smul_le (ht : T ≠ 0) {z : K} (hz : z ≠ 0) :
    s.q L (z • T) ≤ s.q L T + s.k * log (s.v z) := by
  refine s.upper (smul_ne_zero hz ht) ?_
  intro A M g hg χ β hχ
  exact (s.ask ht hg (hχ.mul (Real.exp_log (s.v.pos hz)).ge)).mono (by linarith only)

lemma q_smul (ht : T ≠ 0) {z : K} (hz : z ≠ 0) :
    s.q L (z • T) = s.q L T + s.k * log (s.v z) := by
  have h := s.q_smul_le L (smul_ne_zero hz ht) (inv_ne_zero hz)
  rw [inv_smul_smul₀ hz, map_inv₀, Real.log_inv] at h
  exact le_antisymm (s.q_smul_le L ht hz) (by linarith only [h])

variable (N)

lemma q_inc_lower (ht : T ≠ 0) (hu : U ≠ 0) :
    s.q L T + s.k * s.ht U ≤ s.q (L.prod N) (tmul T U) := by
  classical
  obtain ⟨y,hy,e⟩ := (s.ht_spec hu).2
  have h := s.q_smul L ht hy
  rw [e, Real.log_exp] at h
  rw [← h]
  refine s.upper (smul_ne_zero hy ht) ?_
  intro A M g hg χ β hχ
  let R := (M.map P.inc).prod (L.prod N)
  have hf : R.Local ((M.map P.inc).prod L) (fun a => (a.1,a.2.1)) :=
    fun _ _ _ e => ⟨e.1, e.2.1⟩
  have hf' : R.Local N (fun a => a.2.2) := fun _ _ _ e => e.2.2

  have hf'' : R.Local N (fun _ => y) := fun _ _ _ _ => Layout.refl ..
  refine (s.ask (tmul_ne_zero ht hu) ((hg.pull hf).mul (box_eq hf'' hf')) hχ).adjust ?_ le_rfl
  simp [reply, Fintype.sum_prod_type, mul_ite, ite_smul, mul_comm (U y)]

lemma q_inc_upper (ht : T ≠ 0) (hu : U ≠ 0) :
    s.q (L.prod N) (tmul T U) ≤ s.q L T + s.k * s.ht U + P.spread * fmt Y := by
  refine s.upper (tmul_ne_zero ht hu) ?_
  intro A M g hg χ β hχ
  have hf (y : Y) : ((M.map P.inc).prod L).Local ((M.map P.inc).prod (L.prod N))
      (fun a => (a.1,a.2,y)) := fun _ _ _ e => ⟨e.1,e.2,Layout.refl ..⟩
  have h := Market.quote_sum (card_le_bits Y) (fun y =>
    s.ask ht (hg.pull (hf y)) (hχ.mul ((s.ht_spec hu).1 y)))
  apply h.adjust
  · simp [reply, Fintype.sum_prod_type_right, mul_comm]
  · have hh := mul_le_mul_of_nonneg_left (bits_le Y) P.fee_pos.le
    have hu' : P.fee * bits Y ≤ P.spread * fmt Y := by
      unfold Market.spread
      rw [div_mul_eq_mul_div, le_div_iff₀ log2pos]
      linarith only [hh]
    linarith only [hu']


end Session

namespace Market

def tensor (P : Market V S) (K : Type) [Field K] : P.Y → K :=
  fun y => P.pat y

lemma tensor_ne_zero (P : Market V S) (K : Type) [Field K] :
    P.tensor K ≠ 0 := by
  obtain ⟨y,hy⟩ := P.hits
  exact Function.ne_iff.mpr ⟨y, by simp [tensor, hy]⟩

end Market

lemma Session.q_pattern [Fintype V] [Nonempty V] (s : Session P K) (hk : s.k = 0) (n) :
    s.q ((P.L.map P.inc).pow n) (tpow (P.tensor K) n) ≤ P.m * n := by
  refine Good.bound ?_ (tpow_ne_zero (P.tensor_ne_zero K) n)
  intro A M g hg χ β hχ τ
  have hg' : Box (M.prod (P.L.pow n)) g := by
    apply Box.descend P
    rwa [Layout.map_prod, Layout.pow, Layout.map_pi]
  refine Tune.Serves.mono (b := P.m*n) ?_ (by rw [hk, zero_mul,add_zero]; exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg P.μpos.le (Nat.cast_nonneg _)) log2pos.le))
  have e y : tpow (P.tensor K) n y = P.word n y • (1:K) := by
    simp [Market.tensor, Pattern.word]
  unfold reply
  simpa only [e, map_nsmul, smul_smul] using P.serves_pattern hg' (χ 1) τ

end OAI.NumberTheory.RankCircuits.PF
end
end
end

/- OAI_NumberTheory_RankCircuits_PF_Goods -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Nonzero tensors modulo local reindexing

Using supplied Bursa object monoid.
-/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}

open OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

def goods (S K : Type) [Field K] : Submonoid (Obj K S) where
  carrier := {o | o ≠ 0}
  one_mem' := one_ne_zero
  mul_mem' := mul_ne_zero

abbrev Goods (S K : Type) [Field K] := (goods S K : Type _)

def pack [Finite X] (L : Layout S X) {T : X → K} (h : T ≠ 0) : Goods S K :=
  ⟨(Raw.of L T).obj, Raw.obj_ne.mpr h⟩

lemma pack_mul [Finite X] [Finite Y] (L : Layout S X) (N : Layout S Y)
    {T : X → K} {U : Y → K} (h : T ≠ 0) (k : U ≠ 0) :
    pack L h * pack N k = pack (L.prod N) (tmul_ne_zero h k) := rfl

lemma pack_pow [Finite X] (L : Layout S X) {T : X → K} (h : T ≠ 0) (n : ℕ) :
    pack L h ^ n = pack (L.pow n) (tpow_ne_zero h n) := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  exact (Raw.power_obj (Raw.of L T) n).symm


lemma presentation (g : Goods S K) :
    ∃ (X : Type) (_ : Fintype X) (L : Layout S X) (T : X → K) (h : T ≠ 0),
      g = pack L h := by
  obtain ⟨r,hr⟩ := Obj.exists_rep g.val
  have : r.obj ≠ 0 := hr.symm ▸ (show g.val ≠ 0 from g.property)
  exact ⟨_, Fintype.ofFinite _, r.lay, r.val, Raw.obj_ne.mp this, Subtype.ext hr.symm⟩

section Descend
variable (f : {X : Type} → [Fintype X] → Layout S X → (X → K) → ℝ)

/-- Value on any presentation, if invariant. -/
def descend (g : Goods S K) : ℝ :=
  sInf {v | ∃ (X : Type) (_ : Fintype X) (L : Layout S X) (T : X → K) (h : T ≠ 0),
    g = pack L h ∧ v = f L T}

lemma descend_pack
    (hf : ∀ {X Y} [Fintype X] [Fintype Y] {L : Layout S X} {N : Layout S Y}
      {T U}, T ≠ 0 → U ≠ 0 → ∀ e : X ≃ Y, L.Local N e →
      (∀ x, T x = U (e x)) → f N U ≤ f L T)
    [Fintype X] (L : Layout S X) {T : X → K} (ht : T ≠ 0) :
    descend f (pack L ht) = f L T := by
  apply IsLeast.csInf_eq
  refine ⟨⟨_,_,L,T,ht,rfl,rfl⟩, ?_⟩
  rintro _ ⟨Y,_,N,U,hu,eq,rfl⟩

  have hr : (Raw.of N U).obj = (Raw.of L T).obj := congrArg Subtype.val eq.symm
  obtain ⟨e,he,h⟩ := Raw.iso_of hr (Raw.obj_ne.mpr hu)
  exact hf hu ht e he h

end Descend

def size : Goods S K → ℝ := descend (fun {X} _ _ _ => fmt X)

lemma size_pack [Finite X] (L : Layout S X) {T : X → K} (ht : T ≠ 0) :
    size (pack L ht) = fmt X := by
  let := Fintype.ofFinite X
  unfold size
  refine descend_pack _ ?_ L ht
  intro X Y _ _ L N T U _ _ e _ _
  unfold fmt
  rw [Nat.card_congr e]

lemma size_nonneg (a : Goods S K) : 0 ≤ size a := by
  obtain ⟨X,_,L,T,ht,rfl⟩ := presentation a
  rw [size_pack]
  exact fmt_nonneg X

lemma size_mul (a b : Goods S K) : size (a*b) = size a + size b := by
  obtain ⟨X,_,L,T,ht,rfl⟩ := presentation a
  obtain ⟨Y,_,N,U,hu,rfl⟩ := presentation b
  have := nonempty_tensor ht
  have := nonempty_tensor hu
  rw [pack_mul,size_pack,size_pack,size_pack]
  simp only [fmt, Fintype.card_prod, Nat.card_eq_fintype_card, Nat.cast_mul]
  rw [Real.log_mul (by positivity) (by positivity)]


/-- Relabel sites. -/
def name {S'} (f : S → S') : Goods S K →* Goods S' K :=
  ((Obj.map f).toMonoidHom.comp (goods _ _).subtype).codRestrict (goods _ _)
    (fun g => mt (Obj.map_eq_zero f _).mp g.property)

lemma name_pack {S'} (f : S → S') [Finite X] (L : Layout S X)
    {T : X → K} (ht : T ≠ 0) : name f (pack L ht) = pack (L.map f) ht := rfl

namespace Session

variable (s : Session P K)

def high : Goods S K → ℝ := descend (fun _ T => s.ht T)

lemma ht_le [Finite X] {T : X → K} (ht : T ≠ 0)
    {b : ℝ} (h : ∀ x, s.v (T x) ≤ exp b) :
    s.ht T ≤ b := by
  obtain ⟨x,_,e⟩ := (s.ht_spec ht).2
  exact Real.exp_le_exp.mp (e ▸ h x)

lemma high_pack [Finite X] (L : Layout S X) {T : X → K} (ht : T ≠ 0) :
    s.high (pack L ht) = s.ht T := by
  let := Fintype.ofFinite X
  refine descend_pack _ ?_ L ht
  intro X Y _ _ L N T U ht hu e _ h
  refine s.ht_le hu ?_
  rintro y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [← h]
  exact (s.ht_spec ht).1 x


lemma high_mul (a b : Goods S K) : s.high (a*b) = s.high a + s.high b := by
  obtain ⟨X,_,L,T,ht,rfl⟩ := presentation a
  obtain ⟨Y,_,N,U,hu,rfl⟩ := presentation b
  rw [pack_mul,high_pack,high_pack,high_pack]
  obtain ⟨h1,x,_,hx⟩ := s.ht_spec ht
  obtain ⟨h2,y,_,hy⟩ := s.ht_spec hu
  apply le_antisymm
  · refine s.ht_le (tmul_ne_zero ht hu) (fun a => ?_)
    rw [tmul_apply,map_mul,Real.exp_add]
    exact mul_le_mul (h1 _) (h2 _) (s.v.nonneg _) (Real.exp_pos _).le
  · have h := (s.ht_spec (tmul_ne_zero ht hu)).1 (x,y)
    rwa [tmul_apply,map_mul,hx,hy,← Real.exp_add,Real.exp_le_exp] at h

def raw : Goods S K → ℝ := descend (fun L T => s.q L T)

variable [Fintype V] [Nonempty V]

lemma raw_pack [Fintype X] (L : Layout S X) {T : X → K} (ht : T ≠ 0) :
    s.raw (pack L ht) = s.q L T := by
  refine descend_pack _ ?_ L ht
  intro X Y _ _ L N T U ht hu e he h
  exact s.q_iso_le hu ht e he (fun x => (h x).symm)


lemma raw_inc (a b : Goods S K) :
    s.k * s.high b ≤ s.raw (a*b) - s.raw a ∧
    s.raw (a*b) - s.raw a ≤ s.k * s.high b + P.spread * size b := by
  obtain ⟨X,_,L,T,ht,rfl⟩ := presentation a
  obtain ⟨Y,_,N,U,hu,rfl⟩ := presentation b
  rw [pack_mul, raw_pack, raw_pack, high_pack, size_pack]
  constructor
  · linarith only [s.q_inc_lower L N ht hu]
  · linarith only [s.q_inc_upper L N ht hu]

end Session
end OAI.NumberTheory.RankCircuits.PF
end
end
end

/- OAI_NumberTheory_RankCircuits_PF_Stock -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! Finite-support stocks. -/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

abbrev Stock (E : Type*) := E →₀ ℝ

variable {E F : Type*}

/-- A unit of this good. -/
def lot (e : E) : Stock E := Finsupp.single e 1

def bill (p : E → ℝ) : Stock E →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ p

def ship (f : E → F) : Stock E →ₗ[ℝ] Stock F :=
  Finsupp.linearCombination ℝ (fun e => lot (f e))


lemma lot_nn (e : E) : 0 ≤ lot e := Finsupp.single_nonneg.mpr zero_le_one

@[simp] lemma bill_lot (p : E → ℝ) (e) : bill p (lot e) = p e := by
  simp [bill,lot]

@[simp] lemma ship_lot (f : E → F) (e) : ship f (lot e) = lot (f e) := by
  rw [ship, lot, Finsupp.linearCombination_single, one_smul]

lemma lot_apply [DecidableEq E] (e i : E) : lot e i = if e = i then 1 else 0 :=
  Finsupp.single_apply

def On (s : Finset E) (x : Stock E) : Prop := ∀ e ∉ s, x e = 0

variable {s : Finset E} {x y : Stock E}

lemma on_support (x : Stock E) : On x.support x := by simp [On]

lemma On.mono {t : Finset E} (h : On s x) (le : s ⊆ t) : On t x :=
  fun e he => h e (fun i => he (le i))

lemma On.add (h : On s x) (k : On s y) : On s (x+y) :=
  fun e he => by simp [h e he,k e he]

lemma On.sub (h : On s x) (k : On s y) : On s (x-y) :=
  fun e he => by simp [h e he,k e he]

lemma On.smul (h : On s x) (b : ℝ) : On s (b • x) :=
  fun e he => by simp [h e he]

lemma On.expand (h : On s x) : x = ∑ e ∈ s, x e • lot e := by
  classical
  ext e
  by_cases he : e ∈ s
  · simp [lot_apply,he]
  · simp [lot_apply,he,h e he]


lemma On.cost (h : On s x) (p : E → ℝ) :
    bill p x = ∑ e ∈ s, x e * p e := by
  conv_lhs => rw [h.expand]
  simp

lemma bill_nn (hx : 0 ≤ x) {p : E → ℝ} (hp : ∀ e, 0 ≤ p e) :
    0 ≤ bill p x := by
  rw [(on_support x).cost]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hx i) (hp i))

lemma ship_nn (f : E → F) (hx : 0 ≤ x) : 0 ≤ ship f x := by
  rw [(on_support x).expand, map_sum]
  refine Finset.sum_nonneg (fun e _ => ?_)
  rw [map_smul, ship_lot]
  exact smul_nonneg (hx e) (lot_nn _)

lemma bill_ship (p : F → ℝ) (f : E → F) (x : Stock E) :
    bill p (ship f x) = bill (p ∘ f) x := by
  rw [(on_support x).expand]
  simp

open Filter Topology

lemma eventually_on (x : Stock E) : ∀ᶠ s in atTop, On s x :=
  (eventually_ge_atTop x.support).mono (fun _ => (on_support x).mono)

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

structure Offers (f : A → Stock E) : Prop where
  cont : ∀ e, Continuous fun a => f a e
  fin : ∀ᶠ s in atTop, ∀ a, On s (f a)

namespace Offers

variable {f g : A → Stock E}


lemma comp (h : Offers f) {g : B → A} (hg : Continuous g) : Offers (fun b => f (g b)) :=
  ⟨fun e => (h.cont e).comp hg, h.fin.mono (fun _ h _ => h _)⟩

lemma const (x : Stock E) : Offers (fun _ : A => x) :=
  ⟨fun _ => continuous_const, (eventually_on x).mono (fun _ h _ => h)⟩

lemma smul (h : Offers f) {c : A → ℝ} (hc : Continuous c) :
    Offers (fun a => c a • f a) :=
  ⟨fun e => hc.smul (h.cont e), h.fin.mono (fun _ h _ => (h _).smul _)⟩

lemma add (h : Offers f) (k : Offers g) : Offers (fun a => f a + g a) :=
  ⟨fun e => (h.cont e).add (k.cont e),
    (h.fin.and k.fin).mono (fun _ hk _ => (hk.1 _).add (hk.2 _))⟩

lemma sum {ι : Type*} {f : ι → A → Stock E} {t : Finset ι}
    (h : ∀ i ∈ t, Offers (f i)) : Offers (fun a => ∑ i ∈ t, f i a) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const _)
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

lemma via (h : Offers f) (l : Stock E →ₗ[ℝ] Stock F) :
    Offers (fun a => l (f a)) := by
  obtain ⟨s,hs⟩ := h.fin.exists

  rw [funext (fun a => (hs a).expand)]
  simp only [map_sum, map_smul]
  exact sum (fun e _ => (const _).smul (h.cont e))

lemma pay (h : Offers f) {p : A → E → ℝ} (hp : ∀ e, Continuous (fun a => p a e)) :
    Continuous (fun a => bill (p a) (f a)) := by
  obtain ⟨s,hs⟩ := h.fin.exists
  rw [funext (fun a => (hs a).cost (p a))]
  exact continuous_finsetSum _ (fun e _ => (h.cont e).mul (hp e))

end Offers
end OAI.NumberTheory.RankCircuits.PF
end
end
end

/- OAI_NumberTheory_RankCircuits_PF_Rate -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-!
# Positive real rates

A sequence of goods realizes a rate stock if expressible as products of
powers, each with the assigned exponent growth (limits along a common
ultrafilter). Two realizations of the same stock coincide after multiplying
each by a zero-rate stock.
-/

section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Filter Topology

variable {V S : Type} {P : Market V S} {E F : Type*} [CommMonoid E] [CommMonoid F]

/-- A monoid product at given rates. -/
inductive Rate (P : Market V S) : (ℕ → E) → Stock E → Prop
| one : Rate P (fun _ => 1) 0
| pow {k : ℕ → ℕ} {r : ℝ} (h : Tendsto (fun n => P.ρ n * k n) P.ultra (𝓝 r))
    (e : E) : Rate P (fun n => e ^ k n) (r • lot e)
| mul {a b x y} (ha : Rate P a x) (hb : Rate P b y) :
    Rate P (fun n => a n * b n) (x + y)

namespace Rate

variable {a b : ℕ → E} {x y : Stock E}

lemma prod {ι : Type*} {a : ι → ℕ → E} {x : ι → Stock E} {s : Finset ι}
    (h : ∀ i ∈ s, Rate P (a i) (x i)) :
    Rate P (fun n => ∏ i ∈ s, a i n) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty,Finset.sum_empty]; exact one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi,Finset.sum_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))


lemma map (h : Rate P a x) (f : E →* F) :
    Rate P (fun n => f (a n)) (ship f x) := by
  induction h with
  | one => simp only [map_one, map_zero]; exact one
  | pow h e =>
    simp only [map_pow, map_smul, ship_lot]
    exact pow h _
  | mul _ _ ia ib => simpa only [map_mul,map_add] using ia.mul ib

lemma cost (h : Rate P a x) (p : E → ℝ)
    (hp : ∀ a b, p (a*b) = p a + p b) :
    Tendsto (fun n => P.ρ n * p (a n)) P.ultra (𝓝 (bill p x)) := by
  have h0 := hp 1 1
  rw [mul_one] at h0
  have h1 : p 1 = 0 := by linarith only [h0]
  have hk a (k : ℕ) : p (a^k) = k * p a := by
    induction k with
    | zero => simp [h1]
    | succ k ih => rw [pow_succ, hp, ih, Nat.cast_succ, add_mul, one_mul]
  induction h with
  | one => simp [h1]
  | pow h e => simpa [hk,← mul_assoc] using h.mul_const (p e)
  | mul _ _ ia ib => simpa only [hp,mul_add,map_add] using ia.add ib

lemma nonneg (h : Rate P a x) : 0 ≤ x := by
  induction h with
  | one => rfl
  | pow h e =>
    exact smul_nonneg (ge_of_tendsto' h (fun n => mul_nonneg (P.ρpos n).le (Nat.cast_nonneg _))) (lot_nn _)
  | mul _ _ ia ib => exact add_nonneg ia ib


lemma normal (h : Rate P a x) :
    ∀ᶠ s : Finset E in atTop, ∃ k : E → ℕ → ℕ,
      (∀ e, Tendsto (fun n => P.ρ n * k e n) P.ultra (𝓝 (x e))) ∧
      ∀ n, a n = ∏ e ∈ s, e ^ k e n := by
  classical
  induction h with
  | one =>
    exact Eventually.of_forall (fun _ => ⟨fun _ _ => 0, by simp⟩)
  | @pow k r h e =>
    filter_upwards [eventually_finset_mem_atTop e] with s hs
    refine ⟨fun i n => if e = i then k n else 0, fun i => ?_, fun n => ?_⟩
    · by_cases he : e = i
      · simpa [lot_apply,he] using h
      · simp [lot_apply,he]
    · simp [hs]
  | mul _ _ ia ib =>
    filter_upwards [ia,ib] with s h g
    obtain ⟨k,hk,ek⟩ := h
    obtain ⟨l,hl,el⟩ := g
    refine ⟨fun e n => k e n + l e n, fun e => ?_, fun n => ?_⟩
    · simpa [mul_add] using (hk e).add (hl e)
    · simp [ek,el,pow_add,Finset.prod_mul_distrib]

lemma equalize (h : Rate P a x) (g : Rate P b x) :
    ∃ c d, Rate P c 0 ∧ Rate P d 0 ∧ ∀ n, a n * c n = b n * d n := by
  obtain ⟨s, ⟨k,hk,ek⟩, l,hl,el⟩ := (h.normal.and g.normal).exists

  have aux {k l : E → ℕ → ℕ}
      (hk : ∀ e, Tendsto (fun n => P.ρ n * k e n) P.ultra (𝓝 (x e)))
      (hl : ∀ e, Tendsto (fun n => P.ρ n * l e n) P.ultra (𝓝 (x e))) :
      Rate P (fun n => ∏ e ∈ s, e ^ (l e n - k e n)) 0 := by
    have hdiff e :
        Tendsto (fun n => P.ρ n * (l e n - k e n : ℕ)) P.ultra (𝓝 0) := by
      have lim := ((hl e).sub (hk e)).max (tendsto_const_nhds (x := 0))
      rw [sub_self,max_self] at lim
      refine lim.congr (fun n => ?_)
      change max (P.ρ n * (l e n : ℝ) - P.ρ n * (k e n : ℝ)) 0 = _
      rcases le_total (k e n) (l e n) with he | he
      · rw [Nat.cast_sub he, mul_sub, max_eq_left]
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast he) (P.ρpos n).le)
      · rw [Nat.sub_eq_zero_of_le he, Nat.cast_zero, mul_zero, max_eq_right]
        exact sub_nonpos.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast he) (P.ρpos n).le)
    simpa using prod (s := s) (fun e _ => pow (hdiff e) e)
  refine ⟨_,_,aux hk hl,aux hl hk, fun n => ?_⟩
  simp only [ek,el,← Finset.prod_mul_distrib,← pow_add,show ∀ i j : ℕ, i + (j - i) = max i j from by omega]
  simp [max_comm]

end Rate

lemma Market.exists_rate (P : Market V S) {r : ℝ} (hr : 0 ≤ r) :
    ∃ k : ℕ → ℕ, Tendsto (fun n => P.ρ n * k n) P.ultra (𝓝 r) := by
  refine ⟨fun n => ⌊r / P.ρ n⌋₊, ?_⟩
  have h := tendsto_const_nhds.sub (a := r) P.ρsmall
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n => by
      have u := (div_lt_iff₀ (P.ρpos n)).mp (Nat.lt_floor_add_one (r / P.ρ n))
      linarith only [u])
    (fun n => by
      rw [mul_comm]
      exact (le_div_iff₀ (P.ρpos n)).mp (Nat.floor_le (div_nonneg hr (P.ρpos n).le)))


lemma Market.realize (P : Market V S) {x : Stock E} (hx : 0 ≤ x) :
    ∃ a, Rate P a x := by
  choose k hk using fun e => P.exists_rate (hx e)
  rw [(on_support x).expand]
  exact ⟨_, Rate.prod (fun e _ => Rate.pow (hk e) e)⟩

end OAI.NumberTheory.RankCircuits.PF
end
end
end
