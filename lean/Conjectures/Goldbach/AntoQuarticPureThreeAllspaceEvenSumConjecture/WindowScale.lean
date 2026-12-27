import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.WindowCharts

-- SPDX-License-Identifier: Apache-2.0

/-!
Uniform local estimates for the exponential coordinates. The radius is chosen once
at the identity. Multiplication by any fixed regular element then transports
both the Jacobian estimate and the ball covering estimate.
-/
open MeasureTheory Metric Set Filter
open scoped Classical NNReal ENNReal Topology
noncomputable section
namespace Quartic3.Semi

structure ChartScale (h : ℝ) : Prop where
  positive : 0 < h
  small : h ≤ 1/4
  approx : ApproximatesLinearOn chart (ContinuousLinearMap.id ℝ Space) (closedBall 0 h) (1/2)
  mass : ∀ U ⊆ closedBall (0:Space) h,
    (1-1/10^26) * volume.real U ≤ volume.real (chart '' U) ∧
    volume.real (chart '' U) ≤ (1+1/10^26) * volume.real U

theorem scale_exists : ∃ h, ChartScale h := by
  let A := ContinuousLinearMap.id ℝ Space
  let a : ℝ≥0 := ⟨1-1/10^26,by norm_num⟩
  let b : ℝ≥0 := ⟨1+1/10^26,by norm_num⟩
  have hdet : ENNReal.ofReal |A.det| = 1 := by
    change ENNReal.ofReal |LinearMap.det (LinearMap.id : Space →ₗ[ℝ] Space)| = 1
    simp
  have ha : (a:ℝ≥0∞) < ENNReal.ofReal |A.det| := by
    rw [hdet,← ENNReal.coe_one,ENNReal.coe_lt_coe,←NNReal.coe_lt_coe]
    change (1:ℝ)-1/10^26 < 1
    norm_num
  have hb : ENNReal.ofReal |A.det| < (b:ℝ≥0∞) := by
    rw [hdet,← ENNReal.coe_one,ENNReal.coe_lt_coe,←NNReal.coe_lt_coe]
    change (1:ℝ) < 1+1/10^26
    norm_num
  obtain ⟨c,⟨hl,hu⟩,hc⟩ :=
    (((mul_le_addHaar_image_of_lt_det volume A ha).and
      (addHaar_image_le_mul_of_det_lt volume A hb)).and self_mem_nhdsWithin).exists
  obtain ⟨s,hs,h⟩ := chart_strict.approximates_deriv_on_nhds (c:=c) (Or.inr hc)
  obtain ⟨t,ht,h'⟩ := chart_strict.approximates_deriv_on_nhds (c:=1/2) (Or.inr (by norm_num))
  obtain ⟨d,hd,hd'⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hs ht)
  let r := min d (1/4)
  have hs' := (closedBall_subset_closedBall (min_le_left d (1/4))).trans hd'
  refine ⟨r,lt_min hd (by norm_num),min_le_right _ _,h'.mono_set (hs'.trans inter_subset_right),?_⟩
  intro U hU
  have h₀ := h.mono_set (hU.trans (hs'.trans inter_subset_left))
  have hn : volume U ≠ ∞ := (isBounded_closedBall.subset hU).measure_lt_top.ne
  have hn' : volume (chart '' U) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hn) (hu U chart h₀)
  have h₁ := ENNReal.toReal_mono hn' (hl U chart h₀)
  have h₂ := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hn) (hu U chart h₀)
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal] at h₁ h₂
  exact ⟨h₁,h₂⟩

def chartRadius := scale_exists.choose
theorem chartScale : ChartScale chartRadius := scale_exists.choose_spec

theorem chart_lipschitz {x y : Space}
    (hx : ‖x‖ ≤ chartRadius) (hy : ‖y‖ ≤ chartRadius) :
    ‖chart x - chart y‖ ≤ 2 * ‖x-y‖ := by
  have h := chartScale.approx x (mem_closedBall_zero_iff.mpr hx) y (mem_closedBall_zero_iff.mpr hy)
  simp only [ContinuousLinearMap.id_apply,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] at h
  linarith only [h,norm_sub_norm_le (chart x - chart y) (x-y),norm_nonneg (x-y)]

theorem chart_covers {s : Space} {a : ℝ} (ha : 0 ≤ a) (hs : ‖s‖+a ≤ chartRadius) :
    closedBall (chart s) (a/2) ⊆ chart '' closedBall s a := by
  let inv : (ContinuousLinearMap.id ℝ Space).NonlinearRightInverse :=
    ⟨id,1,fun x => by simp,fun _ => rfl⟩
  have hsub : closedBall s a ⊆ closedBall 0 chartRadius := by
    intro x hx
    rw [mem_closedBall_zero_iff]
    have h₁ := mem_closedBall.mp hx
    rw [dist_eq_norm] at h₁
    linarith only [hs,h₁,norm_sub_norm_le x s]
  have h := chartScale.approx.surjOn_closedBall_of_nonlinearRightInverse inv ha hsub
  unfold SurjOn at h
  convert h using 2
  norm_num [inv]
  <;> ring

def spread {v : Space} (hv : solid v) :=
  2 * (‖(mulEquiv hv).symm.toContinuousLinearMap‖ + 1)

lemma spread_pos {v : Space} (hv : solid v) : 0 < spread hv := by
  unfold spread
  positivity

theorem curve_covers {v s : Space} (hv : solid v) {a : ℝ} (ha : 0 ≤ a)
    (hs : ‖s‖ + spread hv * a ≤ chartRadius) :
    closedBall (curve v s) a ⊆ curve v '' closedBall s (spread hv * a) := by
  intro x hx
  rw [mem_closedBall,dist_eq_norm,curve_eq' hv] at hx
  let B := (mulEquiv hv).symm.toContinuousLinearMap
  have hn := B.le_opNorm (x-mulEquiv hv (chart s))
  change ‖(mulEquiv hv).symm (x-mulEquiv hv (chart s))‖ ≤ _ at hn
  rw [map_sub,ContinuousLinearEquiv.symm_apply_apply] at hn
  have hs' : (mulEquiv hv).symm x ∈ closedBall (chart s) (spread hv * a / 2) := by
    rw [mem_closedBall,dist_eq_norm]
    refine hn.trans ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans ?_)
    change ‖B‖ * a ≤ 2 * (‖B‖+1) * a / 2
    linarith only [ha]
  obtain ⟨u,hu,he⟩ := chart_covers (mul_nonneg (spread_pos hv).le ha) hs hs'
  exact ⟨u,hu,by rw [curve_eq' hv,he,ContinuousLinearEquiv.apply_symm_apply]⟩

theorem curve_mass {U : Set Space} (v : Space) (hU : U ⊆ closedBall 0 chartRadius) :
    (1-1/10^26) * (size v * volume.real U / covol) ≤ vol (curve v '' U) ∧
    vol (curve v '' U) ≤ (1+1/10^26) * (size v * volume.real U / covol) := by
  obtain ⟨h₁,h₂⟩ := chartScale.mass U hU
  rw [vol,volume_curve]
  constructor
  · rw [← mul_div_assoc,mul_left_comm]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (size_nonneg v)) covol_pos.le
  rw [←mul_div_assoc,mul_left_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (size_nonneg v)) covol_pos.le

end Quartic3.Semi
end
