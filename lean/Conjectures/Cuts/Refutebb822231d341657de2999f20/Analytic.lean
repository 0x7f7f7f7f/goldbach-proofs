import Conjectures.Cuts.Refutebb822231d341657de2999f20.Base

noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology
namespace OneSide

private def wave (g : ℝ → ℝ) (w : ℂ) (r : ℝ) : ℂ :=
  (g r : ℂ) * (Complex.exp (w * ↑(2 * π * Real.exp r) * Complex.I) - 1)

private def slopeWave (g : ℝ → ℝ) (w : ℂ) (r : ℝ) : ℂ :=
  (g r : ℂ) * (Complex.exp (w * ↑(2 * π * Real.exp r) * Complex.I) *
    (↑(2 * π * Real.exp r) * Complex.I))

private theorem wave_diff (g : ℝ → ℝ) (r : ℝ) (w : ℂ) :
    HasDerivAt (fun t => wave g t r) (slopeWave g w r) w := by
  simpa only [wave, slopeWave, one_mul] using
    (((((hasDerivAt_id' w).mul_const (↑(2 * π * Real.exp r) : ℂ)).mul_const
      Complex.I).cexp.sub_const 1).const_mul (g r : ℂ))

private theorem slope_bound (g : ℝ → ℝ) (a r : ℝ) (w : ℂ)
    (hw : -a / (2 * π) < w.im) :
    ‖slopeWave g w r‖ ≤ (2 * π) * ‖g r * Real.exp r * Real.exp (a * Real.exp r)‖ := by
  have hp : 0 < 2 * π := by positivity
  have hu : (w * ↑(2 * π * Real.exp r) * Complex.I).re ≤ a * Real.exp r := by
    rw [Complex.mul_I_re, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      mul_zero, zero_add, ← mul_assoc, ← neg_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [(div_lt_iff₀ hp).mp hw])
      (Real.exp_pos r).le
  simp only [slopeWave, norm_mul, Complex.norm_real, Complex.norm_exp,
    Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    abs_of_pos Real.pi_pos, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  calc
    _ ≤ |g r| * (Real.exp (a * Real.exp r) * (2 * π * Real.exp r)) := by
      gcongr
    _ = _ := by ring

theorem analytic_cos {g : ℝ → ℝ} (hg : Good g) : RealAnalytic (C g) := by
  obtain ⟨hg, a, ha, hga⟩ := hg
  let S : Set ℂ := {w | -a / (2 * π) < w.im}
  have ho : IsOpen S := isOpen_lt continuous_const Complex.continuous_im
  have hc : Convex ℝ S := convex_halfSpace_gt Complex.imLm.isLinear _
  have hreal (u : ℝ) : (u : ℂ) ∈ S := by
    change -a / (2 * π) < (u : ℂ).im
    rw [Complex.ofReal_im]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr ha) (by positivity)
  have hzero : (0 : ℂ) ∈ S := by simpa only [Complex.ofReal_zero] using hreal 0
  let b := fun r => (2 * π) * ‖g r * Real.exp r * Real.exp (a * Real.exp r)‖
  have hb : Integrable b := hga.norm.const_mul _
  have hbnd (r : ℝ) (w : ℂ) (hw : w ∈ S) : ‖slopeWave g w r‖ ≤ b r :=
    slope_bound g a r w hw
  have hm (w : ℂ) : AEStronglyMeasurable (wave g w) volume := by
    apply Continuous.aestronglyMeasurable
    unfold wave
    fun_prop
  have hi (w : ℂ) (hw : w ∈ S) : Integrable (wave g w) := by
    apply (hb.mul_const ‖w‖).mono' (hm w)
    refine ae_of_all _ fun r => ?_
    have he := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (wave_diff g r t).hasDerivWithinAt) (hbnd r) hzero hw
    have h0 : wave g 0 r = 0 := by simp [wave]
    simpa only [h0, sub_zero] using he
  let H : ℂ → ℂ := fun w => ∫ r, wave g w r
  have hd : DifferentiableOn ℂ H S := by
    intro w hw
    have hm' : AEStronglyMeasurable (slopeWave g w) volume := by
      apply Continuous.aestronglyMeasurable
      unfold slopeWave
      fun_prop
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := wave g) (F' := slopeWave g) (ho.mem_nhds hw)
      (Eventually.of_forall hm) (hi w hw) hm' (ae_of_all _ hbnd) hb
      (ae_of_all _ fun r t _ => wave_diff g r t)
    exact h.2.differentiableAt.differentiableWithinAt
  have heq : C g = Complex.reCLM ∘ H ∘ Complex.ofRealCLM := by
    funext u
    change C g u = RCLike.re (∫ r, wave g (u : ℂ) r)
    rw [← integral_re (hi _ (hreal u))]
    apply integral_congr_ae
    refine ae_of_all _ fun r => ?_
    have harg : (u : ℂ) * ↑(2 * π * Real.exp r) = ↑(2 * π * u * Real.exp r) := by
      push_cast
      ring
    change _ = (wave g (u : ℂ) r).re
    rw [wave, Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re, harg,
      Complex.exp_ofReal_mul_I_re]
  rw [heq]
  intro u
  have haH : AnalyticAt ℝ H (Complex.ofRealCLM u) :=
    (hd.analyticAt (ho.mem_nhds (hreal u))).restrictScalars
  exact (Complex.reCLM.analyticAt _).comp (haH.comp (Complex.ofRealCLM.analyticAt u))

end OneSide
