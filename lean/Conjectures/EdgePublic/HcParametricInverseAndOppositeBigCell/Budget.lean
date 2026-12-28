import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace OpCell

theorem budget {q D C x y z d b : ℝ}
    (hq : 1 < q) (hD : 1 ≤ D) (hC : 1 ≤ C) (hx : 1 ≤ x)
    (hz : q * (C * (8*D)) * D < z) (hy : x*z ≤ y)
    (hd : (x*D)⁻¹ ≤ d) (hb : b*d ≤ C) (hn : 0 ≤ b) :
    y⁻¹ < 1/2 ∧ 8 * D * y⁻¹ ≤ 1 ∧
    C * (8 * D * y⁻¹) < d ∧
    b * (8 * D * y⁻¹) ≤ q⁻¹ ∧ b * (y*x*z)⁻¹ ≤ y⁻¹ := by
  have h8 : 8 ≤ 8*D := by linarith
  have hz' : 8 < z := by
    apply lt_of_le_of_lt _ hz
    calc
      (8:ℝ) ≤ 1 * (1 * (8 * D)) * 1 := by linarith
      _ ≤ _ := by gcongr
  have hzy : z ≤ y := (le_mul_of_one_le_left (by linarith) hx).trans hy
  have hyy : 0 < y := by linarith
  have hz0 : 0 < z := by linarith
  have hbc : b ≤ C * (x * D) := by
    rw [← div_le_iff₀ (by positivity : 0 < x * D),div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left hd hn).trans hb
  have hs : C * (8*D) * (x*D) * q < y := by
    rw [show C * (8*D) * (x*D) * q = x * (q * (C * (8*D)) * D) by ring]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hz (by positivity)) hy
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [inv_lt_iff_one_lt_mul₀ hyy]
    linarith
  · rw [← div_eq_mul_inv,div_le_iff₀ hyy,one_mul]
    apply le_of_lt (lt_of_le_of_lt ?_ hs)
    calc
      _ = 1 * (8*D) * (1 * 1) * 1 := by ring
      _ ≤ _ := by gcongr
  · apply lt_of_lt_of_le _ hd
    rw [← mul_assoc,← div_eq_mul_inv,← one_div,div_lt_div_iff₀ hyy (by positivity),one_mul]
    exact lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) hq.le) hs
  · rw [← mul_assoc,← div_eq_mul_inv,← one_div,div_le_div_iff₀ hyy (by positivity),one_mul]
    calc
      _ ≤ C * (x*D) * (8*D) * q := by gcongr
      _ = C * (8*D) * (x*D) * q := by ring
      _ ≤ _ := hs.le
  · rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) hyy,one_mul]
    calc
      _ ≤ C * (x*D) * y := by gcongr
      _ = y*x * (1 * (C * 1) * D) := by ring
      _ ≤ y*x*z := by
        have : 1 * (C * 1) * D ≤ q * (C * (8*D)) * D := by gcongr; linarith
        gcongr
        exact this.trans hz.le

end OpCell
