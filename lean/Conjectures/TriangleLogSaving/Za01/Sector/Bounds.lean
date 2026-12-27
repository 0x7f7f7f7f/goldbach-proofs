import Conjectures.TriangleLogSaving.Za01.Sector.Barrier

/- The positive real part of the barrier absorbs order-one growth on a large arc. -/
noncomputable section
namespace ZetaWindow.Sector

def damp (δ ε t : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  F z * Complex.exp (-(ε:ℂ) * z - (t:ℂ) * barrier δ z)

theorem norm_damp (δ ε t : ℝ) (F : ℂ → ℂ) (z : ℂ) :
    ‖damp δ ε t F z‖ =
      ‖F z‖ * Real.exp (-ε*z.re - t*(barrier δ z).re) := by
  simp only [damp, norm_mul, Complex.norm_exp, Complex.sub_re, Complex.mul_re,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    neg_zero, zero_mul, sub_zero]

theorem damp_diff {F : ℂ → ℂ} (δ ε t : ℝ) {z : ℂ} (hz : 0 ≤ z.re)
    (hf : DifferentiableAt ℂ F z) : DifferentiableAt ℂ (damp δ ε t F) z := by
  exact hf.mul (((differentiableAt_const _ |>.mul differentiableAt_id).sub
    (differentiableAt_const _ |>.mul (barrier_diff δ hz))).cexp)

private theorem large_radius {A t δ : ℝ} (ha : 0 < A) (ht : 0 < t) (hd : 0 < δ)
    (hd' : δ ≤ 1) {z : ℂ} (hz : δ*‖z‖ ≤ z.re) (hr : 4 ≤ ‖z‖)
    (hr' : Real.exp (2*A/(t*δ)) ≤ ‖z‖) :
    A*‖z‖*Real.log ‖z‖ ≤ t*(barrier δ z).re := by
  have hr0 : 0 < ‖z‖ := by linarith
  have hz0 : 0 ≤ z.re := le_trans (by positivity) hz
  let L := Real.log ‖(Real.exp (64/δ) : ℂ)+z‖
  have hlog : Real.log ‖z‖ ≤ L :=
    Real.log_le_log hr0 (translated_norm hz0 (Real.exp_pos _).le).2
  have hl : 2*A/(t*δ) ≤ L :=
    (Real.log_exp _).symm.le.trans
      ((Real.log_le_log (Real.exp_pos _) hr').trans hlog)
  have hp : 0 ≤ L := (Real.log_nonneg (by linarith : 1 ≤ ‖z‖)).trans hlog
  calc
    _ ≤ A*‖z‖*L := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ t*(δ/2*‖z‖*L^2) := by
      have h := (div_le_iff₀ (by positivity : 0 < t*δ)).mp hl
      linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ ‖z‖*L by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (barrier_bound hd hd' hz) ht.le

theorem damp_outer {F : ℂ → ℂ} {δ ε t A : ℝ}
    (ha : 0 < A) (ht : 0 < t) (he : 0 < ε) (hd : 0 < δ) (hd' : δ ≤ 1)
    {z : ℂ} (hz : δ*‖z‖ ≤ z.re) (hr : 4 ≤ ‖z‖)
    (hr' : Real.exp (2*A/(t*δ)) ≤ ‖z‖)
    (hb : ‖F z‖ ≤ Real.exp (A*‖z‖*Real.log ‖z‖)) :
    ‖damp δ ε t F z‖ ≤ 1 := by
  rw [norm_damp]
  refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_one_iff]
  have hz0 : 0 ≤ z.re := le_trans (by positivity) hz
  linarith [large_radius ha ht hd hd' hz hr hr', mul_nonneg he.le hz0]

theorem damp_side {F : ℂ → ℂ} {δ ε t C : ℝ} (hc : 0 ≤ C)
    (ht : 0 < t) (hd : 0 < δ) (hd' : δ ≤ 1)
    {z : ℂ} (hz : δ*‖z‖ ≤ z.re)
    (hb : ‖F z‖ ≤ C * Real.exp (ε*z.re)) :
    ‖damp δ ε t F z‖ ≤ C := by
  rw [norm_damp]
  refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr ?_)
  linarith [mul_nonneg ht.le (barrier_nonneg hd hd' hz)]

end ZetaWindow.Sector
