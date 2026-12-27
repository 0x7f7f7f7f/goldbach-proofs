import Conjectures.TriangleLogSaving.Za01.Division.ZeroFree

noncomputable section
open Metric InnerProductSpace Real

namespace ZetaWindow

namespace Division

/-- Harnack's inequality on the concentric disk of half the radius. -/
private lemma harnack_half {R : ℝ} {u : ℂ → ℝ} {z : ℂ}
    (hR : 0 < R) (hz : 2 * ‖z‖ ≤ R)
    (hu : HarmonicOnNhd u (closedBall (0 : ℂ) R))
    (hn : ∀ w ∈ sphere (0 : ℂ) R, 0 ≤ u w) :
    u z ≤ 3 * u 0 := by
  have hzR : ‖z‖ < R := by linarith
  have hz' : z ∈ ball (0 : ℂ) R := by simpa [mem_ball] using hzR
  have hu' := hu.continuousOn.mono sphere_subset_closedBall
  have hc : ContinuousOn (Complex.re ∘ herglotzRieszKernel 0 z) (sphere (0 : ℂ) R) := by
    have hne : ∀ w ∈ sphere (0 : ℂ) R, w - 0 - (z - 0) ≠ 0 := by
      intro w hw
      have hw' : ‖w‖ = R := by simpa [mem_sphere] using hw
      simp only [sub_zero, sub_ne_zero]
      exact fun he => (ne_of_lt hzR) (he ▸ hw')
    rw [herglotzRieszKernel_fun_def]
    fun_prop
  have he : circleAverage u 0 R = u 0 := by
    apply InnerProductSpace.HarmonicOnNhd.circleAverage_eq
    rwa [abs_of_pos hR]
  calc
    u z = circleAverage ((Complex.re ∘ herglotzRieszKernel 0 z) • u) 0 R :=
      (hu.circleAverage_re_herglotzRieszKernel_smul hz').symm
    _ ≤ circleAverage ((3 : ℝ) • u) 0 R := by
      apply circleAverage_mono ((hc.smul hu').circleIntegrable hR.le)
        ((hu'.const_smul (3 : ℝ)).circleIntegrable hR.le)
      rw [abs_of_pos hR]
      intro w hw
      simp only [Pi.smul_apply, smul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (hn w hw)
      refine (re_herglotzRieszKernel_le hw hz').trans ?_
      rw [sub_zero, div_le_iff₀ (by linarith : 0 < R - ‖z‖)]
      linarith
    _ = 3 * u 0 := by rw [circleAverage_smul, he, smul_eq_mul]

/-- A uniform bound for both the numerator and denominator on the outer
circle gives an estimate for the quotient on the inner disk. -/
private lemma quotient_disk {F G Q : ℂ → ℂ} {R M : ℝ} {z : ℂ}
    (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) (hQ : Differentiable ℂ Q)
    (h : ∀ z, F z = Q z * G z) (h0 : G 0 ≠ 0)
    (hR : 0 < R) (hz : 2 * ‖z‖ ≤ R)
    (hb : ∀ w : ℂ, ‖w‖ = 3 * R → ‖G w‖ ≤ exp M ∧ ‖F w‖ ≤ exp M) :
    ‖Q z‖ ≤ exp (3 * (M - log ‖G 0‖)) := by
  obtain ⟨g, hg, hg0, hgB⟩ := exists_zeroFree_multiplier hR hF hG hQ h h0 hb
  have hz' : z ∈ closedBall (0 : ℂ) R := by
    rw [mem_closedBall, dist_zero_right]
    linarith
  have hl : HarmonicOnNhd (fun w => log ‖g w‖) (closedBall (0 : ℂ) R) :=
    fun w hw => (hg.analyticAt w).harmonicAt_log_norm (hgB w hw).1
  have hu := (harmonicOnNhd_const M).sub hl
  have hn : ∀ w ∈ sphere (0 : ℂ) R, 0 ≤ M - log ‖g w‖ := by
    intro w hw
    obtain ⟨hne, hbound, _⟩ := hgB w (sphere_subset_closedBall hw)
    exact sub_nonneg.mpr ((log_le_iff_le_exp (norm_pos_iff.mpr hne)).mpr hbound)
  have hlow : M - log ‖g z‖ ≤ 3 * (M - log ‖g 0‖) := harnack_half hR hz hu hn
  obtain ⟨hgz, _, hQgz⟩ := hgB z hz'
  by_cases hqz : Q z = 0
  · simp [hqz, (exp_pos _).le]
  have hp := norm_pos_iff.mpr hgz
  have hq := norm_pos_iff.mpr hqz
  rw [norm_mul] at hQgz
  have hsum := (log_le_iff_le_exp (mul_pos hq hp)).mpr hQgz
  rw [log_mul hq.ne' hp.ne'] at hsum
  apply (log_le_iff_le_exp hq).mp
  linarith [log_le_log (norm_pos_iff.mpr h0) hg0]

private lemma scale_bound {r : ℝ} (hr : 0 ≤ r) :
    (1 + 3 * (2 * (1 + r))) * log (2 + 3 * (2 * (1 + r))) ≤
      21 * ((1 + r) * log (2 + r)) := by
  have h1 : 1 + 3 * (2 * (1 + r)) ≤ 7 * (1 + r) := by linarith
  have h2 : log (2 + 3 * (2 * (1 + r))) ≤ 3 * log (2 + r) := by
    have hc : 2 + 3 * (2 * (1 + r)) ≤ (2 + r)^3 := by
      nlinarith [pow_nonneg hr 3, sq_nonneg r]
    have hl := log_le_log (by positivity) hc
    simpa [log_pow] using hl
  have h3 : 0 ≤ log (2 + 3 * (2 * (1 + r))) := log_nonneg (by linarith)
  calc
    _ ≤ (7 * (1 + r)) * (3 * log (2 + r)) := mul_le_mul h1 h2 h3 (by positivity)
    _ = _ := by ring

private lemma absorb_constant {r : ℝ} (hr : 0 ≤ r) (c : ℝ) :
    -c ≤ |c| / log 2 * ((1 + r) * log (2 + r)) := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have hl : log 2 ≤ (1 + r) * log (2 + r) := by
    calc
      log 2 ≤ log (2 + r) := log_le_log (by norm_num) (by linarith)
      _ ≤ _ := le_mul_of_one_le_left (log_nonneg (by linarith)) (by linarith)
  calc
    -c ≤ |c| := neg_le_abs _
    _ = |c| / log 2 * log 2 := (div_mul_cancel₀ _ h2.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

end Division

/-- The growth bound passes to an entire quotient when the denominator
is nonzero at the origin. -/
theorem growth_quotient {F G Q : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hG : Differentiable ℂ G) (hQ : Differentiable ℂ Q) (h : ∀ z, F z = Q z * G z)
    (h0 : G 0 ≠ 0) (bF : growth F) (bG : growth G) : growth Q := by
  obtain ⟨A, hA, hFA⟩ := bF
  obtain ⟨B, hB, hGB⟩ := bG
  have h2 : 0 < log 2 := log_pos (by norm_num)
  refine ⟨3 * (21 * (A + B) + |log ‖G 0‖| / log 2), by positivity, ?_⟩
  intro z
  let R := 2 * (1 + ‖z‖)
  let L := (1 + 3 * R) * log (2 + 3 * R)
  have hR : 0 < R := by
    unfold R
    positivity
  have hL : 0 ≤ L := mul_nonneg (by positivity) (log_nonneg (by linarith))
  have hb : ∀ w : ℂ, ‖w‖ = 3 * R →
      ‖G w‖ ≤ exp ((A + B) * L) ∧ ‖F w‖ ≤ exp ((A + B) * L) := by
    intro w hw
    constructor
    · refine (hGB w).trans (exp_le_exp.mpr ?_)
      rw [hw]
      exact mul_le_mul_of_nonneg_right (by linarith : B ≤ A + B) hL
    · refine (hFA w).trans (exp_le_exp.mpr ?_)
      rw [hw]
      exact mul_le_mul_of_nonneg_right (by linarith : A ≤ A + B) hL
  have hz : 2 * ‖z‖ ≤ R := by
    unfold R
    linarith
  refine (Division.quotient_disk hF hG hQ h h0 hR hz hb).trans (exp_le_exp.mpr ?_)
  have hscale : L ≤ 21 * ((1 + ‖z‖) * log (2 + ‖z‖)) :=
    Division.scale_bound (norm_nonneg z)
  have hmain := mul_le_mul_of_nonneg_left hscale (add_pos hA hB).le
  have hconst := Division.absorb_constant (norm_nonneg z) (log ‖G 0‖)
  linarith only [hmain, hconst]

end ZetaWindow
