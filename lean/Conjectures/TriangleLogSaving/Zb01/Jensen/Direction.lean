import Conjectures.TriangleLogSaving.Zb01.Jensen.Window

noncomputable section
open Real Metric MeasureTheory
open scoped Real

namespace ZeroWindow.Jensen

/-- A period of the absolute cosine can be centered at zero. -/
private lemma abs_cos_integral :
    (∫ θ : ℝ in 0..2 * π, |cos θ|) = 4 := by
  have hp : Function.Periodic (fun θ => |cos θ|) π := by
    intro θ
    simp [cos_add_pi]
  have hhalf : (∫ θ : ℝ in 0..π, |cos θ|) = 2 := by
    have h := hp.intervalIntegral_add_eq 0 (-(π / 2))
    rw [zero_add, show -(π / 2) + π = π / 2 by ring] at h
    refine h.trans ?_
    calc
      _ = ∫ θ : ℝ in -(π / 2)..π / 2, cos θ := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le (by linarith [pi_pos] : -(π / 2) ≤ π / 2)]
        exact fun θ hθ => abs_of_nonneg (cos_nonneg_of_mem_Icc hθ)
      _ = 2 := by rw [integral_cos, sin_neg, sin_pi_div_two]; norm_num
  have h := hp.intervalIntegral_add_eq_add 0 π continuous_cos.abs.intervalIntegrable
  rw [zero_add, ← two_mul, hhalf] at h
  norm_num at h
  exact h

private lemma direction_average (c : ℂ) {T : ℝ} (ht : 0 < T) (w : ℝ) :
    circleAverage (fun z : ℂ => w / 2 * |(z - c).re|) c T = w * T / π := by
  have he (θ : ℝ) :
      w / 2 * |(circleMap c T θ - c).re| = w / 2 * T * |cos θ| := by
    rw [circleMap_sub_center, circleMap_zero_re, abs_mul, abs_of_pos ht, mul_assoc]
  rw [circleAverage_def, smul_eq_mul]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, abs_cos_integral]
  field_simp
  <;> ring

/-- Averaging the directional exponential type costs exactly a factor 2/π. -/
theorem mean_upper {f : ℝ → ℝ} {w T : ℝ} (hf : win f w) (hw : 0 ≤ w) (ht : 0 < T) :
    circleAverage (fun z => log ‖ZetaWindow.trans f z‖) (1 / 2) T ≤ w * T / π := by
  have ha : AnalyticOnNhd ℂ (ZetaWindow.trans f) (sphere (1 / 2 : ℂ) |T|) :=
    fun z _ => (entire hf).analyticAt z
  have hb : Continuous (fun z : ℂ => w / 2 * |(z - 1 / 2).re|) := by fun_prop
  exact (circleAverage_mono ha.meromorphicOn.circleIntegrable_log_norm
    hb.continuousOn.circleIntegrable' (fun z _ => directional_log hf hw z)).trans_eq
    (direction_average _ ht w)

end ZeroWindow.Jensen
