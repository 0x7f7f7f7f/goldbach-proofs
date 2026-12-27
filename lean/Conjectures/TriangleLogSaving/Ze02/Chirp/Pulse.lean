import Conjectures.TriangleLogSaving.Ze02.Chirp.Majorant
import Conjectures.TriangleLogSaving.Zd04.WaveMellin.Parameter

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Real Topology
namespace GridStability
open Chirp

theorem pulse_int {C : ℝ} {W : ℝ → ℝ} (hC : 0 < C) (hw : envelope W C)
    {z : ℂ} (hz : 0 ≤ z.im) :
    Integrable (fun r : ℝ => (Real.exp (r/2) : ℂ) * W r *
      (Complex.exp (π*Complex.I*z*Real.exp (2*r)) - 1)) := by
  have hi := piece_int hC (control hw) 0 hz
  unfold piece osc at hi
  simpa only [zero_div, sub_zero] using hi

namespace Chirp

private lemma pulse_repr (W : ℝ → ℝ) :
    pulse W = fun z : ℂ => ∫ r : ℝ, piece W 0 z r := by
  funext z
  simp only [pulse, piece, osc, zero_div, sub_zero]

private lemma nearby {z w : ℂ} {a : ℝ} (hw : w ∈ ball z a) : ‖w‖ ≤ ‖z‖ + a := by
  have h := mem_ball_iff_norm.mp hw
  linarith [norm_sub_norm_le w z]

lemma pulse_closed {C : ℝ} {W : ℝ → ℝ} (hC : 0 < C) (hw : Control W C) :
    ContinuousOn (pulse W) {z : ℂ | 0 ≤ z.im} := by
  rw [pulse_repr]
  intro z _
  let R := ‖z‖ + 1
  refine continuousWithinAt_of_dominated (F := piece W 0)
    (Eventually.of_forall fun w => (piece_cont hw.cont 0 w).aestronglyMeasurable)
    ?_ (tail_int.const_mul (C * Real.exp (0/4) * (2 + 2 * π * R))) ?_
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z zero_lt_one)] with w hwz hnear
    exact ae_of_all _ (piece_bound hC hw 0 hwz (nearby hnear))
  · refine ae_of_all _ fun r => ?_
    unfold piece osc
    fun_prop

lemma pulse_open {C : ℝ} {W : ℝ → ℝ} (hC : 0 < C) (hw : Control W C) :
    AnalyticOnNhd ℂ (pulse W) {z : ℂ | 0 < z.im} := by
  rw [pulse_repr]
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const Complex.continuous_im)
  intro z hz
  change 0 < z.im at hz
  let a := z.im / 4
  have ha : 0 < a := by unfold a; positivity
  let R := ‖z‖ + 2*a
  refine (HalfLog.WaveMellin.diff_integral (F := piece W 0) ha
    (tail_int.const_mul (C * Real.exp (0/4) * (2 + 2 * π * R)))
    (fun w _ => (piece_cont hw.cont 0 w).aestronglyMeasurable) ?_).differentiableWithinAt
  refine ae_of_all _ fun r w hwz => ?_
  have hi : 0 ≤ w.im := by
    have h := (Complex.abs_im_le_norm (w-z)).trans_lt (mem_ball_iff_norm.mp hwz)
    rw [Complex.sub_im, abs_lt] at h
    unfold a at h
    linarith
  refine ⟨?_, piece_bound hC hw 0 hi (nearby hwz) r⟩
  unfold piece osc
  fun_prop

lemma profile_cont {C : ℝ} {W : ℝ → ℝ} (hC : 0 < C) (hw : Control W C) :
    Continuous (profile W) := by
  exact (pulse_closed hC hw).comp_continuous Complex.continuous_ofReal
    (fun x => show 0 ≤ (x : ℂ).im from le_rfl)

lemma profile_zero (W : ℝ → ℝ) : profile W 0 = 0 := by
  simp [profile, pulse]

lemma profile_refl (W : ℝ → ℝ) (x : ℝ) : profile W (-x) = star (profile W x) := by
  unfold profile pulse
  rw [Complex.star_def, ← integral_conj]
  apply integral_congr_ae
  refine ae_of_all _ fun r => ?_
  simp only [Complex.ofReal_neg, map_mul, map_sub, map_one, Complex.conj_ofReal,
    ← Complex.exp_conj, Complex.conj_I, mul_neg, neg_mul]

end Chirp

theorem pulse_regular {C : ℝ} {W : ℝ → ℝ} (hC : 0 < C) (hw : envelope W C) :
    ContinuousOn (pulse W) {z : ℂ | 0 ≤ z.im} ∧
      AnalyticOnNhd ℂ (pulse W) {z : ℂ | 0 < z.im} :=
  ⟨pulse_closed hC (control hw), pulse_open hC (control hw)⟩

end GridStability
