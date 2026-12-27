import Conjectures.Cuts.Refute00d052e310529964f4462881.Chart
import Conjectures.Cuts.Refute00d052e310529964f4462881.Faber.Polynomials

noncomputable section
open Metric Filter
open scoped Topology

namespace Mesh.Faber

def core := closedBall (0 : ℂ) (1/2)

lemma in_core {w : ℂ} : w ∈ core ↔ ‖w‖ ≤ 1/2 := by
  rw [core, mem_closedBall, dist_zero_right]

lemma in_chart {w : ℂ} (hw : w ∈ core) : w ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball, dist_zero_right]
  exact (in_core.mp hw).trans_lt (by norm_num)

lemma core_bound {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f core) :
    ∃ B : ℝ, 0 < B ∧ ∀ w ∈ core, ‖f w‖ ≤ B := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun w hw => (hC w hw).trans (le_max_left _ _)⟩

lemma slope_identity (f : ℂ → ℂ) (u w : ℂ) :
    (w - u) * dslope f u w = f w - f u := by
  simpa only [smul_eq_mul] using sub_smul_dslope f u w

/-- The divided difference is bounded on the whole disk by bounding
it first on the boundary, where w and u are separated. -/
lemma slope_bound {f : ℂ → ℂ} {B : ℝ} {u : ℂ}
    (hf : AnalyticOnNhd ℂ f core) (hb : ∀ w ∈ core, ‖f w‖ ≤ B)
    (hu : ‖u‖ ≤ 1/4) (z : ℂ) (hz : z ∈ core) :
    ‖dslope f u z‖ ≤ 8 * B := by
  have hd : AnalyticOnNhd ℂ (dslope f u) core := fun w hw => (hf w hw).dslope u
  have hd' : DiffContOnCl ℂ (dslope f u) core := by
    apply DifferentiableOn.diffContOnCl
    rw [show closure core = core from closure_closedBall]
    exact hd.differentiableOn
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall hd' ?_
    (subset_closure hz)
  intro w hw
  have hw' : ‖w‖ = 1/2 := by simpa [mem_sphere] using frontier_closedBall_subset_sphere hw
  have hdist : 1/4 ≤ ‖w-u‖ := by linarith [norm_sub_norm_le w u]
  have hmul := mul_le_mul_of_nonneg_right hdist (norm_nonneg (dslope f u w))
  rw [← norm_mul, slope_identity] at hmul
  have hbw := hb w (in_core.mpr hw'.le)
  have hbu := hb u (in_core.mpr (by linarith))
  linarith [norm_sub_le (f w) (f u)]

end Mesh.Faber

end

noncomputable section
open Filter Metric
open scoped Topology

namespace Mesh.Faber

/-- Factor of w-u in the cross product w H(u) - u H(w). -/
def factor (H : ℂ → ℂ) (u w : ℂ) : ℂ := H u - u * dslope H u w

def regular (T H : ℂ → ℂ) (u w : ℂ) : ℂ :=
  numerator T H w * H w / factor H u w

lemma factor_eq (H : ℂ → ℂ) (u w : ℂ) :
    (w-u) * factor H u w = w * H u - u * H w := by
  unfold factor
  linear_combination -u * slope_identity H u w

lemma factor_self (H : ℂ → ℂ) (u : ℂ) :
    factor H u u = H u - u * deriv H u := by
  rw [factor, dslope_same]

variable {T H : ℂ → ℂ}

private lemma factor_large (hc : Chart T H) :
    ∀ᶠ u in 𝓝 (0:ℂ), ∀ w ∈ core, 1/4 ≤ ‖factor H u w‖ := by
  have ha : AnalyticOnNhd ℂ H core := fun w hw => hc.ha w (in_chart hw)
  obtain ⟨B, hB, hb⟩ := core_bound ha
  have hs : Tendsto (fun u : ℂ => ‖u‖ * (8 * B)) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero, zero_mul] using
      (show Tendsto (fun x : ℂ => x) (𝓝 0) (𝓝 0) from tendsto_id).norm.mul_const (8 * B)
  have hh : Tendsto (fun u => ‖H u‖) (𝓝 0) (𝓝 1) := by
    simpa only [hc.h0, norm_one] using (hc.ha 0 (mem_ball_self zero_lt_one)).continuousAt.tendsto.norm
  filter_upwards [hh.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    hs.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1/4)] with u hhu hu hu'
  have hu4 : ‖u‖ ≤ 1/4 := le_of_lt (by simpa [mem_ball] using hu')
  intro w hw
  have hm : ‖u * dslope H u w‖ ≤ ‖u‖ * (8 * B) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (slope_bound ha hb hu4 w hw) (norm_nonneg _)
  exact le_trans (by linarith : 1/4 ≤ ‖H u‖ - ‖u * dslope H u w‖)
    (norm_sub_norm_le _ _)

/-- The numerator after removing the moving simple pole stays uniformly
bounded, as does its divided difference in the disk. -/
theorem regular_control (hc : Chart T H) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ u in 𝓝 (0:ℂ),
      (∀ w ∈ core, factor H u w ≠ 0) ∧
      AnalyticOnNhd ℂ (regular T H u) core ∧
      ∀ w ∈ core, ‖dslope (regular T H u) u w‖ ≤ B := by
  have ha : AnalyticOnNhd ℂ H core := fun w hw => hc.ha w (in_chart hw)
  have hf : AnalyticOnNhd ℂ (fun w => numerator T H w * H w) core := by
    intro w hw
    exact (numerator_at hc ((in_core.mp hw).trans_lt (by norm_num))).fun_mul (ha w hw)
  obtain ⟨B, hB, hb⟩ := core_bound hf
  refine ⟨8 * (4 * B), by positivity, ?_⟩
  filter_upwards [factor_large hc, ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1/4)]
    with u hu hu'
  have hu4 : ‖u‖ ≤ 1/4 := le_of_lt (by simpa [mem_ball] using hu')
  have hn (w : ℂ) (hw : w ∈ core) : factor H u w ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hu w hw))
  have hg : AnalyticOnNhd ℂ (regular T H u) core := fun w hw =>
    (hf w hw).fun_div (analyticAt_const.fun_sub (analyticAt_const.fun_mul ((ha w hw).dslope u))) (hn w hw)
  refine ⟨hn, hg, slope_bound hg ?_ hu4⟩
  intro w hw
  rw [regular, norm_div, div_le_iff₀ (norm_pos_iff.mpr (hn w hw))]
  exact (hb w hw).trans (by nlinarith [mul_le_mul_of_nonneg_left (hu w hw) hB.le])

end Mesh.Faber

end

noncomputable section
open Filter Metric
open scoped Topology

namespace Mesh.Faber

variable {T H : ℂ → ℂ}

private lemma value_at_pole (hc : Chart T H) {u : ℂ} (hu : u ∈ core)
    (hn : factor H u u ≠ 0) :
    regular T H u u = (T u ^ 3)⁻¹ := by
  have hu' : ‖u‖ < 1 := (in_core.mp hu).trans_lt (by norm_num)
  have ht := hc.tn u hu'
  have hh := hc.hn u hu'
  unfold regular numerator
  rw [factor_self] at hn ⊢
  field_simp

private lemma pole_identity {u w : ℂ} (hu : u ≠ 0) (hw : w ≠ u)
    (hh : H w ≠ 0) (hn : factor H u w ≠ 0) :
    kernel H (numerator T H) (H u / u) w = regular T H u w * (u / (u-w)) := by
  have he : 1 - H u / u * w / H w = (u - w) * factor H u w / (u * H w) := by
    field_simp
    linear_combination factor_eq H u w
  rw [kernel, he, regular]
  have hne := sub_ne_zero.mpr (Ne.symm hw)
  field_simp

/-- Subtract the geometric principal part. The expression on the right
extends through the moving pole and carries an explicit factor u. -/
lemma remove_pole (hc : Chart T H) {u : ℂ} (hu : u ∈ core) (hu0 : u ≠ 0)
    (hn : ∀ w ∈ core, factor H u w ≠ 0) :
    kernel H (numerator T H) (H u / u) =ᶠ[𝓝 0]
      fun w => (T u ^ 3)⁻¹ * (1 / (1 - u⁻¹ * w)) +
        -u * dslope (regular T H u) u w := by
  filter_upwards [closedBall_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1/2),
    eventually_ne_nhds (Ne.symm hu0)] with w hw hw'
  have hh := hc.hn w ((in_core.mp hw).trans_lt (by norm_num))
  have hd : 1 / (1 - u⁻¹ * w) = u / (u-w) := by
    rw [show 1 - u⁻¹ * w = (u-w)/u by field_simp, div_div_eq_mul_div, one_mul]
  rw [pole_identity hu0 hw' hh (hn w hw), hd, ← value_at_pole hc hu (hn u hu)]
  have hne := sub_ne_zero.mpr (Ne.symm hw')
  rw [← sub_eq_iff_eq_add', ← sub_mul, ← slope_identity]
  field_simp
  ring

/-- Coefficient identity with a regular remainder. -/
theorem pole_jet (hc : Chart T H) {u : ℂ} (hu : u ∈ core) (hu0 : u ≠ 0)
    (hn : ∀ w ∈ core, factor H u w ≠ 0)
    (hg : AnalyticOnNhd ℂ (regular T H u) core) (m : ℕ) :
    T u ^ 3 * (poly H m (numerator T H)).eval (H u / u) - (u^m)⁻¹ =
      (T u ^ 3 * -u) * jet m (dslope (regular T H u) u) := by
  have hf : AnalyticAt ℂ (fun w : ℂ => (T u ^ 3)⁻¹ * (1 / (1 - u⁻¹ * w))) 0 :=
    analyticAt_const.fun_mul (analyticAt_const.fun_div
      (analyticAt_const.fun_sub (analyticAt_const.fun_mul analyticAt_id)) (by simp))
  have hk : AnalyticAt ℂ (fun w => -u * dslope (regular T H u) u w) 0 :=
    analyticAt_const.fun_mul ((hg 0 (in_core.mpr (by norm_num))).dslope u)
  have ht := hc.tn u ((in_core.mp hu).trans_lt (by norm_num))
  rw [as_jet hc, jet_congr m (remove_pole hc hu hu0 hn), jet_add m hf hk,
    jet_mul, jet_mul, geometric_jet, inv_pow, mul_add, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 3 ht), one_mul]
  ring

end Mesh.Faber

end

noncomputable section
open Filter Metric HalfLog
open scoped Topology

namespace Mesh.Faber

variable {T H : ℂ → ℂ}

theorem high_limit (hc : Chart T H) (m : ℕ) :
    Tendsto (fun z => family T H m z - (nome z ^ m)⁻¹) Samples.high (𝓝 0) := by
  obtain ⟨B, hB, hreg⟩ := regular_control hc
  have hn : Tendsto nome Samples.high (𝓝 0) := Samples.phase_zero
  have ht : Tendsto (fun z => T (nome z)) Samples.high (𝓝 1) := by
    have h := (hc.ta 0 (mem_ball_self zero_lt_one)).continuousAt.tendsto.comp hn
    rw [hc.t0] at h
    exact h
  have hsmall : Tendsto (fun z => ‖T (nome z) ^ 3 * -nome z‖ * (B / (1/2)^m))
      Samples.high (𝓝 0) := by
    simpa only [neg_zero, mul_zero, norm_zero, zero_mul] using
      (((ht.pow 3).mul hn.neg).norm.mul_const (B / (1/2)^m))
  refine squeeze_zero_norm' ?_ hsmall
  filter_upwards [hn.eventually hreg,
    hn.eventually (closedBall_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1/2))]
    with z hr hz
  obtain ⟨hne, ha, hb⟩ := hr
  have hd : AnalyticOnNhd ℂ (dslope (regular T H (nome z)) (nome z)) core :=
    fun w hw => (ha w hw).dslope _
  have hjet := jet_bound m (by norm_num : (0:ℝ) < 1/2) hd
    (fun w hw => hb w (in_core.mpr hw.le))
  rw [family, seriesForm, pole_jet hc hz (Complex.exp_ne_zero _) hne ha m, norm_mul]
  exact mul_le_mul_of_nonneg_left hjet (norm_nonneg _)

end Mesh.Faber

end
