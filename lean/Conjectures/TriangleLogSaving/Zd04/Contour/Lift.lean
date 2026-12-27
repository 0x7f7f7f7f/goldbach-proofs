import Conjectures.TriangleLogSaving.Zd04.Basic

noncomputable section
open Set Metric Complex MeasureTheory ZetaWindow

namespace HalfLog.Contour

/-- After a positive vertical translation, the upper half of the closed unit
disk lies in the domain of a single primitive. Use the open disk centered at
i/y with radius 1/y + y for the translated integrand. -/
theorem lifted_primitive {g : ℂ → ℂ} (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ g z)
    {y : ℝ} (hy : 0 < y) :
    ∃ P : ℂ → ℂ, ∀ z : ℂ, ‖z‖ ≤ 1 → 0 ≤ z.im → HasDerivAt P (g (z + I * y)) z := by
  let R := y⁻¹
  have hR : 0 < R := inv_pos.mpr hy
  have hRy : R * y = 1 := inv_mul_cancel₀ hy.ne'
  have hg : DifferentiableOn ℂ (fun z : ℂ => g (z + I * y)) (ball (I * R) (R + y)) := by
    intro z hz
    have him : 0 < (z + I * y).im := by
      rw [mem_ball, dist_eq_norm] at hz
      have h := (neg_le_abs _).trans (Complex.abs_im_le_norm (z - I * R))
      simp only [sub_im, add_im, I_mul_im, ofReal_re] at h ⊢
      linarith
    exact ((hd _ him).comp z (differentiableAt_id.add_const (I * y))).differentiableWithinAt
  obtain ⟨P, hP⟩ := hg.isExactOn_ball
  refine ⟨P, ?_⟩
  intro z hz him
  apply hP
  rw [mem_ball, Complex.dist_eq_re_im, Real.sqrt_lt' (add_pos hR hy)]
  simp only [I_mul_re, I_mul_im, ofReal_re, ofReal_im, neg_zero, sub_zero]
  have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  nlinarith [Complex.sq_norm_sub_sq_re z, mul_nonneg him hR.le, sq_nonneg y]

/-- The vertical edges of a rectangle of width two cancel by periodicity. -/
theorem horizontal_eq {g : ℂ → ℂ} (hd : ∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ g z)
    (hp : ∀ z : ℂ, 0 < z.im → g (2 + z) = g z) {y Y : ℝ} (hy : 0 < y) (hY : 0 < Y) :
    (∫ x : ℝ in (-1 : ℝ)..1, g (x + I * y)) =
      ∫ x : ℝ in (-1 : ℝ)..1, g (x + I * Y) := by
  have hpos (t : ℝ) (ht : t ∈ uIcc y Y) : 0 < t := by
    rcases mem_uIcc.mp ht with ht | ht
    · exact hy.trans_le ht.1
    · exact hY.trans_le ht.1
  have hside : (∫ t : ℝ in y..Y, g ((1 : ℂ) + t * I)) =
      ∫ t : ℝ in y..Y, g ((-1 : ℂ) + t * I) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have him : 0 < ((-1 : ℂ) + t * I).im := by simpa using hpos t ht
    have he : (1 : ℂ) + t * I = 2 + (-1 + t * I) := by ring
    exact (congrArg g he).trans (hp _ him)
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
    (⟨-1, y⟩ : ℂ) (⟨1, Y⟩ : ℂ) (by
      intro z hz
      exact (hd z (hpos z.im hz.2)).differentiableWithinAt)
  change (∫ x : ℝ in (-1 : ℝ)..1, g (x + y * I)) -
      (∫ x : ℝ in (-1 : ℝ)..1, g (x + Y * I)) +
      I • (∫ t : ℝ in y..Y, g (((1 : ℝ) : ℂ) + t * I)) -
      I • (∫ t : ℝ in y..Y, g (((-1 : ℝ) : ℂ) + t * I)) = 0 at hrect
  rw [ofReal_neg, ofReal_one, hside, add_sub_cancel_right] at hrect
  simpa only [mul_comm I] using sub_eq_zero.mp hrect

end HalfLog.Contour
