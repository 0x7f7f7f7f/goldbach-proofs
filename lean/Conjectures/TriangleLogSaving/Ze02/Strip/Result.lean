import Conjectures.TriangleLogSaving.Ze02.Strip.Disk

noncomputable section
open Metric Real

namespace GridStability

/-- The same disk estimate applies at every height. The reference point
is on the line of real part 5/4 and the center has real part 1/2. -/
theorem strip_bound {F G Q : ℂ → ℂ} (hG : Differentiable ℂ G)
    (hQ : AnalyticOnNhd ℂ Q band) (he : ∀ z ∈ band, F z = Q z * G z)
    (hb : ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, |z.re - 1/2| ≤ 19/20 → ‖G z‖ ≤ M ∧ ‖F z‖ ≤ M)
    (hl : ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, line z → Real.exp (-A*(1+z.im^2)) ≤ ‖G z‖) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, |z.re-1/2| ≤ 3/4 → ‖Q z‖ ≤ Real.exp (B*(1+z.im^2)) := by
  obtain ⟨M, hM, hbound⟩ := hb
  obtain ⟨A, hA, hlower⟩ := hl
  refine ⟨256 * (M + A), by positivity, ?_⟩
  intro z hz
  let c : ℂ := ⟨1/2, z.im⟩
  let p : ℂ := ((3/4 : ℝ) : ℂ)
  have hp : ‖p‖ ≤ 3/4 := (Complex.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/4)).le
  have hline : line (c + p) := by
    unfold line c p
    rw [Complex.add_re, Complex.ofReal_re]
    norm_num
  have him : (c + p).im = z.im := by
    unfold c p
    rw [Complex.add_im, Complex.ofReal_im, add_zero]
  have hlow : exp (-(A * (1 + z.im^2))) ≤ ‖G (c + p)‖ := by
    rw [← neg_mul]
    simpa only [him] using hlower (c + p) hline
  have hinner : ‖z - c‖ ≤ 3/4 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, Complex.sub_im]
    change |z.re - 1/2| + |z.im - z.im| ≤ 3/4
    simpa only [sub_self, abs_zero, add_zero] using hz
  have hwidth (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) (19/20)) :
      |(c + w).re - 1/2| ≤ 19/20 := by
    rw [mem_closedBall, dist_zero_right] at hw
    rw [Complex.add_re, show c.re = 1/2 from rfl, add_sub_cancel_left]
    exact (Complex.abs_re_le_norm w).trans hw
  have hband (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) (19/20)) : c + w ∈ band :=
    (hwidth w hw).trans_lt (by norm_num : (19:ℝ)/20 < 1)
  have hshift : Differentiable ℂ (fun w : ℂ => c + w) :=
    by fun_prop
  have hg : Differentiable ℂ (fun w => G (c + w)) := hG.comp hshift
  have hq : AnalyticOnNhd ℂ (fun w => Q (c + w)) (closedBall (0 : ℂ) (19/20)) :=
    fun w hw => (hQ _ (hband w hw)).comp (hshift.analyticAt w)
  have houter (w : ℂ) (hw : w ∈ closedBall (0 : ℂ) (19/20)) :
      ‖G (c + w)‖ ≤ exp M ∧ ‖Q (c + w) * G (c + w)‖ ≤ exp M := by
    rw [← he _ (hband w hw)]
    obtain ⟨hgw, hfw⟩ := hbound _ (hwidth w hw)
    have hme : M ≤ exp M := by linarith [Real.add_one_le_exp M]
    exact ⟨hgw.trans hme, hfw.trans hme⟩
  have hd := Strip.disk_bound hg hq houter hp hlow hinner
  rw [add_sub_cancel] at hd
  refine hd.trans (exp_le_exp.mpr ?_)
  linarith only [mul_nonneg hM.le (sq_nonneg z.im)]

end GridStability
