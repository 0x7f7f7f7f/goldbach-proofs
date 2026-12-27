import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.ChartCM
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Adapted from lllpoiuy, AgfHighdegZzetaNineAllspaceBinaryConjecture (daf065f678).

/-! A uniform volume estimate at the origin, before choosing the prime scale.
The relative error works at every later subdivision of the logarithmic boxes. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Classical Topology ENNReal
namespace Quartic5.LogGrid
open Semi

def fluct : ℝ := 1/10^32

lemma fluct_pos : 0 < fluct := by unfold fluct; positivity
lemma fluct_small : fluct < 1/100 := by norm_num [fluct]

def slope (x : Space) := |(fderiv ℝ pilot x).det|

lemma slope_cont : Continuous slope := by
  exact (ContinuousLinearMap.continuous_det.comp
    (pilot_smooth.continuous_fderiv (by decide))).abs

lemma slope_zero : slope 0 = 1 := by
  rw [slope,pilot_derivative]
  change |LinearMap.det (LinearMap.id : Space →ₗ[ℝ] Space)| = 1
  rw [LinearMap.det_id,abs_one]

structure tiny (r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ 10^(-30:ℤ)
  cut : ∀ x, ‖x‖ ≤ 2000*r → x ∈ strip
  close : ∀ x, ‖x‖ ≤ 2000*r → ‖evaluate (pilot x)-1‖ < 1/10
  approx : ∀ x, ‖x‖ ≤ 2000*r → slope x ∈ Set.Icc (1-fluct) (1+fluct)

theorem tiny_late : ∀ᶠ r : ℝ in 𝓝[>] 0, tiny r := by
  have hp : (0:Space) ∈ strip := by
    simp [strip,Real.pi_pos]
  have hs : ∀ᶠ x in 𝓝 (0:Space), slope x ∈ Set.Icc (1-fluct) (1+fluct) :=
    slope_cont.continuousAt.eventually (Icc_mem_nhds
      (by rw [slope_zero]; linarith only [fluct_pos]) (by rw [slope_zero]; linarith only [fluct_pos]))
  have hc : Continuous (fun x => ‖evaluate (pilot x)-1‖) :=
    ((evaluate.continuous.comp pilot_smooth.continuous).sub continuous_const).norm
  have hd : ∀ᶠ x in 𝓝 (0:Space), ‖evaluate (pilot x)-1‖ < 1/10 :=
    hc.continuousAt.eventually (gt_mem_nhds (by simp [pilot_zero]))
  obtain ⟨d,hd₀,hd'⟩ := Metric.mem_nhds_iff.mp
    ((show ∀ᶠ x in 𝓝 (0:Space), x ∈ strip from strip_open.mem_nhds hp).and (hd.and hs))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 10^(-30:ℤ) by positivity)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < d/2000 by positivity))]
    with r hr hr' hr''
  have ha (x : Space) (hx : ‖x‖ ≤ 2000*r) : x ∈ Metric.ball 0 d := by
    rw [Metric.mem_ball,dist_zero_right]
    change r < d/2000 at hr''
    linarith only [hx,hr'']
  exact ⟨hr,le_of_lt hr',fun x h => (hd' (ha x h)).1,
    fun x h => (hd' (ha x h)).2.1,fun x h => (hd' (ha x h)).2.2⟩

variable {r : ℝ} {v : Space} {S : Set Space}

lemma chart_bounded (v : Space) (hs : Bornology.IsBounded S) :
    Bornology.IsBounded (chart v '' S) :=
  (hs.isCompact_closure.image (chart_cont v)).isBounded.subset (Set.image_mono subset_closure)

theorem pilot_volume (hr : tiny r) (hs : MeasurableSet S)
    (h : ∀ x ∈ S, ‖x‖ ≤ 2000*r) :
    (1-fluct)*vol S ≤ vol (pilot '' S) ∧ vol (pilot '' S) ≤ (1+fluct)*vol S := by
  have hj := lintegral_abs_det_fderiv_eq_addHaar_image volume hs
    (f := pilot) (f' := fderiv ℝ pilot)
    (fun x _ => ((pilot_smooth.differentiable (by decide)) x).hasFDerivAt.hasFDerivWithinAt)
    (pilot_inj.mono (fun x hx => hr.cut x (h x hx)))
  have hb : Bornology.IsBounded S :=
    isBounded_iff_forall_norm_le.mpr ⟨2000*r,h⟩
  have hb' : Bornology.IsBounded (pilot '' S) := by
    rw [← chart_unity]
    exact chart_bounded unity hb
  have hlo : ENNReal.ofReal (1-fluct)*volume S ≤ volume (pilot '' S) := by
    rw [← hj,← setLIntegral_const]
    exact setLIntegral_mono' hs (fun x hx => ENNReal.ofReal_le_ofReal (hr.approx x (h x hx)).1)
  have hup : volume (pilot '' S) ≤ ENNReal.ofReal (1+fluct)*volume S := by
    rw [← hj,← setLIntegral_const]
    exact setLIntegral_mono' hs (fun x hx => ENNReal.ofReal_le_ofReal (hr.approx x (h x hx)).2)
  constructor
  · simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith only [fluct_small] :
      0 ≤ 1-fluct),vol,measureReal_def] using ENNReal.toReal_mono hb'.measure_lt_top.ne hlo
  · simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith only [fluct_pos] :
      0 ≤ 1+fluct),vol,measureReal_def] using ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.measure_lt_top.ne) hup

theorem volume_chart (v : Space) (hr : tiny r) (hs : MeasurableSet S)
    (h : ∀ x ∈ S, ‖x‖ ≤ 2000*r) :
    (1-fluct)*(jac v*vol S) ≤ vol (chart v '' S) ∧
    vol (chart v '' S) ≤ (1+fluct)*(jac v*vol S) := by
  rw [chart_vol,mul_left_comm (1-fluct),mul_left_comm (1+fluct)]
  obtain ⟨hl,hu⟩ := pilot_volume hr hs h
  exact ⟨mul_le_mul_of_nonneg_left hl (abs_nonneg _),mul_le_mul_of_nonneg_left hu (abs_nonneg _)⟩

end Quartic5.LogGrid
end
