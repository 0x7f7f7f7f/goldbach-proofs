import Conjectures.TriangleLogSaving.Ze02.Chirp.Majorant

/- Translation by t/2 removes the dilation exp t from the oscillating factor. -/
noncomputable section
open MeasureTheory
open scoped Real
namespace GridStability.Chirp

lemma dilate (W : ℝ → ℝ) (a t : ℝ) :
    profile W (a * Real.exp t) = ∫ r : ℝ, piece W t a r := by
  unfold profile pulse
  rw [← integral_sub_right_eq_self _ (t/2)]
  apply integral_congr_ae
  refine ae_of_all _ fun r => ?_
  have he : Real.exp t * Real.exp (2 * (r - t/2)) = Real.exp (2*r) := by
    rw [← Real.exp_add, show t + 2 * (r - t/2) = 2*r by ring]
  have hm : (π:ℂ) * Complex.I * (↑(a * Real.exp t) : ℂ) * Real.exp (2 * (r - t/2)) =
      (π:ℂ) * Complex.I * a * Real.exp (2*r) := by
    rw [Complex.ofReal_mul, ← mul_assoc, mul_assoc _ (Real.exp t : ℂ),
      ← Complex.ofReal_mul, he]
  simp only [piece, osc, hm]

def cost (C : ℝ) : ℝ := C * (2 + 2 * π) * 4

lemma cost_pos {C : ℝ} (hC : 0 < C) : 0 < cost C := by
  unfold cost
  positivity

lemma profile_bound {C : ℝ} {W : ℝ → ℝ} (hC : 0 < C) (hw : Control W C)
    {x : ℝ} (hx : x ≠ 0) :
    ‖profile W x‖ ≤ cost C * |x| ^ ((1:ℝ)/4) := by
  let a := x / |x|
  have ha : ‖(a : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, show a = x / |x| from rfl, abs_div, abs_abs,
      div_self (abs_ne_zero.mpr hx)]
  have he : a * Real.exp (Real.log x) = x := by
    rw [Real.exp_log_eq_abs hx]
    exact div_mul_cancel₀ _ (abs_ne_zero.mpr hx)
  have hd := dilate W a (Real.log x)
  rw [he] at hd
  rw [hd]
  have hb := norm_integral_le_of_norm_le (tail_int.const_mul _)
    (ae_of_all _ (piece_bound hC hw (Real.log x) (by simp : 0 ≤ (a:ℂ).im) ha))
  refine hb.trans (le_of_eq ?_)
  rw [integral_const_mul, tail_mass, Real.rpow_def_of_pos (abs_pos.mpr hx), Real.log_abs,
    show Real.log x * (1 / 4) = Real.log x / 4 by ring]
  unfold cost
  ring

end GridStability.Chirp
