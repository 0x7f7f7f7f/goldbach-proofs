import Conjectures.TriangleLogSaving.Rv01.SupportEnergy
import Mathlib.Analysis.MeanInequalitiesPow

/-! A common integrable majorant. The 1/48 power in the logarithmic
modulus leaves two applications of squaring before the inverse moment
of order 1/12 is needed. -/
noncomputable section
namespace TriangleRv01.Support

def expense (x : ℂ) : ℝ := ‖x‖^2 + ‖x‖ ^ (-(1/12):ℝ)
def bill (H : ℝ) (x y : ℂ) : ℝ :=
  1 + expense x + expense y + (H^48000)^2 * ‖x-y‖^2

lemma expense_nn (x : ℂ) : 0 ≤ expense x := by unfold expense; positivity

lemma bill_ge (H : ℝ) (x y : ℂ) : 1 ≤ bill H x y :=
  le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right (expense_nn x)) (expense_nn y))
    (by positivity)

lemma bill_comm (H : ℝ) (x y : ℂ) : bill H x y = bill H y x := by
  rw [bill,bill,norm_sub_rev,add_right_comm 1 (expense x)]

lemma log_bound (H : ℝ) (x y : ℂ) : |Real.log ‖x‖| ≤ 48 * Real.sqrt (bill H x y) := by
  have hg := zero_le_one.trans (bill_ge H x y)
  have hu : Real.log ‖x‖ ^ 2 ≤ 576 * expense x := by
    rcases le_total 0 (Real.log ‖x‖) with h | h
    · have he := pow_le_pow_left₀ h (Real.log_le_self (norm_nonneg x)) 2
      unfold expense
      linarith only [he,sq_nonneg ‖x‖,Real.rpow_nonneg (norm_nonneg x) (-(1/12):ℝ)]
    · have he := Real.log_le_rpow_div (inv_nonneg.mpr (norm_nonneg x))
        (by norm_num : (0:ℝ)<1/24)
      rw [Real.log_inv,← Real.rpow_neg_eq_inv_rpow] at he
      have h₂ := pow_le_pow_left₀ (neg_nonneg.mpr h) he 2
      rw [neg_sq,div_pow,← Real.rpow_mul_natCast (norm_nonneg _),
        show (-(1/24):ℝ) * (↑(2:ℕ):ℝ) = -(1/12) by norm_num] at h₂
      unfold expense
      refine h₂.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (sq_nonneg ‖x‖)) (by norm_num)))
      ring
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hg]
  unfold bill
  linarith only [hu,expense_nn x,expense_nn y,
    mul_nonneg (sq_nonneg (H^48000)) (sq_nonneg ‖x-y‖)]

private lemma log_increment {x y u : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : 0 ≤ u) (he : x ≤ y+u) :
    Real.log x - Real.log y ≤ 48 * (u/y) ^ ((1/48):ℝ) := by
  have hm : x/y ≤ 1+u/y := by
    rw [← div_self hy.ne',← add_div]
    exact div_le_div_of_nonneg_right he hy.le
  have h₁ := Real.log_le_log (div_pos hx hy) hm
  rw [Real.log_div hx.ne' hy.ne'] at h₁
  have hpos : 0 < 1 + u/y := by positivity
  have h₂ := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos ((1/48):ℝ))
  rw [Real.log_rpow hpos] at h₂
  have h₃ := Real.rpow_add_le_add_rpow zero_le_one (div_nonneg hu hy.le)
    (by norm_num : (0:ℝ) ≤ 1/48) (by norm_num)
  rw [Real.one_rpow] at h₃
  linarith only [h₁,h₂,h₃]

private lemma fractional_sq (u : ℝ) (hu : 0 ≤ u) (x : ℝ) (hx : 0 ≤ x) :
    ((u/x) ^ ((1/48):ℝ))^2 ≤ 1 + u^2 + x ^ (-(1/12):ℝ) := by
  have he (v : ℝ) (hv : 0 ≤ v) :
      (v ^ ((1/24):ℝ)) ^ 2 = v ^ ((1/12):ℝ) := by
    rw [← Real.rpow_mul_natCast hv]
    norm_num
  have hu' : u ^ ((1/12):ℝ) ≤ 1 + u^2 := by
    rcases le_total u 1 with hl | hl
    · exact (Real.rpow_le_one hu hl (by norm_num : (0:ℝ) ≤ 1/12)).trans
        (le_add_of_nonneg_right (sq_nonneg _))
    refine le_add_of_nonneg_of_le zero_le_one ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hl (by norm_num)
  have h := sq_nonneg (u ^ ((1/24):ℝ) - x⁻¹ ^ ((1/24):ℝ))
  rw [sub_sq,he _ hu,he _ (inv_nonneg.mpr hx),← Real.rpow_neg_eq_inv_rpow x (1/12)] at h
  rw [← Real.rpow_mul_natCast (div_nonneg hu hx),
    show (1/48:ℝ) * (↑(2:ℕ):ℝ) = 1/24 by norm_num,div_eq_mul_inv,
    Real.mul_rpow hu (inv_nonneg.mpr hx)]
  linarith only [h,hu',sq_nonneg u,Real.rpow_nonneg hx (-(1/12):ℝ)]

private lemma one_sided {H : ℝ} (hh : 0 ≤ H) {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    H^1000 * (Real.log ‖x‖ - Real.log ‖y‖) ≤ 48 * Real.sqrt (bill H x y) := by
  have hl := log_increment (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)
    (norm_nonneg (x-y)) (by linarith [le_trans (le_abs_self _) (abs_norm_sub_norm_le x y)])
  have he : H^1000 * (‖x-y‖/‖y‖) ^ ((1/48):ℝ) =
      (H^48000 * ‖x-y‖/‖y‖) ^ ((1/48):ℝ) := by
    rw [mul_div_assoc,Real.mul_rpow (pow_nonneg hh _) (by positivity),
      ← Real.rpow_natCast_mul hh,
      show (↑(48000:ℕ):ℝ)*(1/48:ℝ) = (↑(1000:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  refine (mul_le_mul_of_nonneg_left hl (pow_nonneg hh 1000)).trans ?_
  rw [mul_left_comm,he]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (zero_le_one.trans (bill_ge ..))]
  refine (fractional_sq _ (show 0 ≤ H^48000 * ‖x-y‖ by positivity) _ (norm_nonneg y)).trans ?_
  rw [mul_pow,bill,show expense y = ‖y‖^2 + ‖y‖ ^ (-(1/12):ℝ) from rfl]
  linarith only [expense_nn x,sq_nonneg ‖y‖]

lemma log_change {H : ℝ} (hh : 0 ≤ H) {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    H^1000 * |Real.log ‖x‖ - Real.log ‖y‖| ≤ 48 * Real.sqrt (bill H x y) := by
  rw [← abs_of_nonneg (pow_nonneg hh 1000),← abs_mul,abs_le]
  refine ⟨?_,one_sided hh hx hy⟩
  rw [neg_le,← mul_neg,neg_sub,bill_comm H x y]
  exact one_sided hh hy hx

end TriangleRv01.Support
