import Conjectures.TriangleLogSaving.Ze02.Basic

noncomputable section
open Metric InnerProductSpace Real

namespace GridStability.Strip

private lemma inner_point {z : ℂ} (hz : ‖z‖ ≤ 3/4) :
    z ∈ ball (0 : ℂ) (17/20) := by
  rw [mem_ball, dist_zero_right]
  linarith

private lemma kernel_cont {z : ℂ} (hz : ‖z‖ ≤ 3/4) :
    ContinuousOn (Complex.re ∘ herglotzRieszKernel 0 z) (sphere (0 : ℂ) (17/20)) := by
  have hne : ∀ w ∈ sphere (0 : ℂ) (17/20), w - 0 - (z - 0) ≠ 0 := by
    intro w hw
    have hw' : ‖w‖ = 17/20 := by simpa [mem_sphere] using hw
    simp only [sub_zero, sub_ne_zero]
    intro he
    rw [he] at hw'
    linarith
  rw [herglotzRieszKernel_fun_def]
  fun_prop

/-- The Poisson kernel on the inner disk is between 1/16 and 16
for either evaluation point. -/
private lemma kernel_compare {z p w : ℂ} (hz : ‖z‖ ≤ 3/4) (hp : ‖p‖ ≤ 3/4)
    (hw : w ∈ sphere (0 : ℂ) (17/20)) :
    (Complex.re ∘ herglotzRieszKernel 0 z) w ≤
      256 * (Complex.re ∘ herglotzRieszKernel 0 p) w := by
  have hi : (Complex.re ∘ herglotzRieszKernel 0 z) w ≤ 16 := by
    refine (re_herglotzRieszKernel_le hw (inner_point hz)).trans ?_
    rw [sub_zero, div_le_iff₀ (by linarith : 0 < 17/20 - ‖z‖)]
    linarith
  have lo : 1/16 ≤ (Complex.re ∘ herglotzRieszKernel 0 p) w := by
    refine le_trans ?_ (le_re_herglotzRieszKernel hw (inner_point hp))
    rw [sub_zero, le_div_iff₀ (by positivity : 0 < 17/20 + ‖p‖)]
    linarith
  linarith only [hi, lo]

/-- Harnack comparison between two points, neither required to be central. -/
theorem compare_values {u : ℂ → ℝ} {z p : ℂ}
    (hu : HarmonicOnNhd u (closedBall (0 : ℂ) (17/20)))
    (hn : ∀ w ∈ sphere (0 : ℂ) (17/20), 0 ≤ u w)
    (hz : ‖z‖ ≤ 3/4) (hp : ‖p‖ ≤ 3/4) :
    u z ≤ 256 * u p := by
  have hu' := hu.continuousOn.mono sphere_subset_closedBall
  have hR : (0:ℝ) ≤ 17/20 := by norm_num
  calc
    u z = circleAverage ((Complex.re ∘ herglotzRieszKernel 0 z) • u) 0 (17/20) :=
      (hu.circleAverage_re_herglotzRieszKernel_smul (inner_point hz)).symm
    _ ≤ circleAverage ((256 : ℝ) • ((Complex.re ∘ herglotzRieszKernel 0 p) • u)) 0 (17/20) := by
      apply circleAverage_mono (((kernel_cont hz).smul hu').circleIntegrable hR)
        ((((kernel_cont hp).smul hu').const_smul (256 : ℝ)).circleIntegrable hR)
      rw [abs_of_nonneg hR]
      intro w hw
      simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (kernel_compare hz hp hw) (hn w hw)
    _ = 256 * u p := by
      rw [circleAverage_smul,
        hu.circleAverage_re_herglotzRieszKernel_smul (inner_point hp), smul_eq_mul]

end GridStability.Strip
