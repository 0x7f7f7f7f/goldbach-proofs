import Conjectures.SunTwentyFour.TargetExceptionalSetHalf.Base

-- Uses allezgavin's geometric progression bound XG.coeff_le.
open Finset S24
open scoped Classical
namespace HalfSun
theorem orbitCoeff {q L Y a : ℕ} [NeZero q] (_hY : 1 ≤ Y) (hL : 1 ≤ L)
    (x : ZMod q) (hx : (L:ZMod q)*x ≠ 0) :
    ‖xvSegCoeff q (seg L a Y) x‖ ≤
      (min ((L:ZMod q)*x).val (-((L:ZMod q)*x)).val : ℝ)⁻¹ := by
  let : NeZero ((L:ZMod q)*x) := ⟨hx⟩
  rw [ZMod.val_neg_of_ne_zero,mul_comm (L:ZMod q) x,← Nat.cast_min]
  exact S24.XG.coeff_le hL a Y x
    (by rw [mul_comm]; exact (ZMod.val_ne_zero _).mpr hx)

theorem orbitCap {q L Y a : ℕ} [NeZero q] (hY : 1 ≤ Y) (_hL : 1 ≤ L)
    (x : ZMod q) : ‖xvSegCoeff q (seg L a Y) x‖ ≤ 2*(Y:ℝ)/q := by
  rw [xvSegCoeff,norm_mul,norm_inv,Complex.norm_natCast,mul_comm,←div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine le_trans (norm_sum_le _ _) ?_
  simp only [AddChar.norm_apply,sum_const,nsmul_eq_mul,mul_one]
  have h : (seg L a Y).card ≤ 2*Y :=
    (card_filter_le _ _).trans (by rw [card_range]; omega)
  exact_mod_cast h
