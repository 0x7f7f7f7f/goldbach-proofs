import Conjectures.TriangleLogSaving.Ze02.Strip.Multiplier
import Conjectures.TriangleLogSaving.Ze02.Strip.Harnack

noncomputable section
open Metric InnerProductSpace Real

namespace GridStability.Strip

/-- A lower bound at one inner point and common upper bounds on the
outer disk control the quotient on the full target disk. -/
theorem disk_bound {G Q : ℂ → ℂ} {p z : ℂ} {M D : ℝ}
    (hG : Differentiable ℂ G)
    (hQ : AnalyticOnNhd ℂ Q (closedBall (0 : ℂ) (19/20)))
    (hb : ∀ w ∈ closedBall (0 : ℂ) (19/20), ‖G w‖ ≤ exp M ∧ ‖Q w * G w‖ ≤ exp M)
    (hp : ‖p‖ ≤ 3/4) (hl : exp (-D) ≤ ‖G p‖) (hz : ‖z‖ ≤ 3/4) :
    ‖Q z‖ ≤ exp (256 * (M + D)) := by
  have hGp := norm_pos_iff.mp ((exp_pos _).trans_le hl)
  obtain ⟨g, hg, hgp, hb'⟩ := multiplier hG hQ hp hGp hb
  have hh : HarmonicOnNhd (fun w => log ‖g w‖) (closedBall (0 : ℂ) (17/20)) :=
    fun w hw => (hg.analyticAt w).harmonicAt_log_norm (hb' w hw).1
  have hu := (harmonicOnNhd_const M).sub hh
  have hn (w : ℂ) (hw : w ∈ sphere (0 : ℂ) (17/20)) : 0 ≤ M - log ‖g w‖ := by
    obtain ⟨hne, hbound, _⟩ := hb' w (sphere_subset_closedBall hw)
    exact sub_nonneg.mpr ((log_le_iff_le_exp (norm_pos_iff.mpr hne)).mpr hbound)
  have hc : M - log ‖g z‖ ≤ 256 * (M - log ‖g p‖) := compare_values hu hn hz hp
  have hz' : z ∈ closedBall (0 : ℂ) (17/20) := by
    rw [mem_closedBall, dist_zero_right]
    linarith
  obtain ⟨hgz, _, hQgz⟩ := hb' z hz'
  by_cases hqz : Q z = 0
  · simp [hqz, (exp_pos _).le]
  have hpos := norm_pos_iff.mpr hgz
  have hq := norm_pos_iff.mpr hqz
  rw [norm_mul] at hQgz
  have hsum := (log_le_iff_le_exp (mul_pos hq hpos)).mpr hQgz
  rw [log_mul hq.ne' hpos.ne'] at hsum
  have hlo := log_le_log (exp_pos _) (hl.trans hgp)
  rw [log_exp] at hlo
  apply (log_le_iff_le_exp hq).mp
  linarith only [hlo, hsum, hc]

end GridStability.Strip
