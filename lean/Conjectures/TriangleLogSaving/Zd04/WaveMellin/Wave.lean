import Conjectures.TriangleLogSaving.Zd04.WaveMellin.Parameter
import Conjectures.TriangleLogSaving.Zd04.WaveMellin.Bounds

noncomputable section
open MeasureTheory Set Metric Filter Complex ZetaWindow
open scoped Topology
namespace HalfLog.WaveMellin

private lemma scaled_analytic (hw : WaveBound) {s : ℂ} (hs : Strip s) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∫ x : ℝ, scaled s z x) {z : ℂ | 0 < z.im} := by
  obtain ⟨C, hC, hc⟩ := scaled_bound hw
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const continuous_im)
  intro z hz
  change 0 < z.im at hz
  let r := z.im / 4
  have hr : 0 < r := by unfold r; positivity
  let A := 1 / r + 1 / r ^ 3
  have hA : 0 < A := by unfold A; positivity
  have hi (w : ℂ) (hwz : w ∈ ball z (2 * r)) : r ≤ w.im := by
    have hu := (abs_im_le_norm (w - z)).trans_lt (mem_ball_iff_norm.mp hwz)
    rw [sub_im, abs_lt] at hu
    unfold r at *
    linarith
  refine (diff_integral (F := scaled s) hr (exp_tail.const_mul (A * C)) ?_ ?_).differentiableWithinAt
  · exact fun w hwz => (scaled_cont _ (hr.trans_le (hi w hwz))).aestronglyMeasurable
  · refine ae_of_all _ fun x w hwz => ?_
    have hwr := hi w hwz
    have hw' := hr.trans_le hwr
    refine ⟨scaled_diff _ hw' _, ?_⟩
    have h1 : ‖(1 : ℂ)‖ ≤ A * w.im := by
      rw [norm_one]
      calc
        (1 : ℝ) = 1 / r * r := (div_mul_cancel₀ 1 hr.ne').symm
        _ ≤ A * w.im := mul_le_mul (le_add_of_nonneg_right (by positivity)) hwr hr.le hA.le
    have h3 : ‖(1 : ℂ)‖ ≤ A * w.im ^ 3 := by
      rw [norm_one]
      calc
        (1 : ℝ) = 1 / r ^ 3 * r ^ 3 := (div_mul_cancel₀ 1 (by positivity : r ^ 3 ≠ 0)).symm
        _ ≤ A * w.im ^ 3 := mul_le_mul (le_add_of_nonneg_left (by positivity))
          (pow_le_pow_left₀ hr.le hwr 3) (by positivity) hA.le
    simpa only [one_mul] using hc s hs w hw' 1 A hA.le h1 h3 x

private theorem tendsto_axis :
    Tendsto (fun y : ℝ => I * (y : ℂ)) (𝓝[≠] 1) (𝓝[≠] I) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have hh : Continuous (fun y : ℝ => I * (y : ℂ)) := by fun_prop
    simpa using (hh.tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := {(1 : ℝ)}ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with y hy
    change y ≠ 1 at hy
    change I * (y : ℂ) ≠ I
    intro he
    apply hy
    simpa [mul_im] using congrArg Complex.im he

theorem wave_integral (hw : WaveBound) {s z : ℂ} (hs : Strip s) (hz : 0 < z.im) :
    (∫ x : ℝ, scaled s z x) = completedRiemannZeta s * phase s z := by
  have hr : AnalyticOnNhd ℂ (fun w => completedRiemannZeta s * phase s w)
      {w : ℂ | 0 < w.im} := by
    refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const continuous_im)
    exact fun w hw' => ((phase_diff hw' s).const_mul _).differentiableWithinAt
  refine (scaled_analytic hw hs).eqOn_of_preconnected_of_frequently_eq hr
    (convex_halfSpace_im_gt 0).isPreconnected (z₀ := I) (by simp) ?_ hz
  apply tendsto_axis.frequently
  apply Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with y hy
  exact axis_integral (lt_trans (by norm_num) hs.1) hy

end HalfLog.WaveMellin
