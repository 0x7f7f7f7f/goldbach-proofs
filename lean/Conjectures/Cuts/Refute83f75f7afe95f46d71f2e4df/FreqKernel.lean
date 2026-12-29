import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.Base
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace EG02

variable {P : ℕ} [Fact P.Prime]

private def ksum (Z : ℕ) (y : ZMod P) : ℂ :=
  ∑ j ∈ range Z, ZMod.stdAddChar ((j : ZMod P) * y)

private theorem ksum_norm_le (Z : ℕ) (y : ZMod P) : ‖ksum Z y‖ ≤ (Z : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp [ZMod.stdAddChar_apply]

private theorem char_near_one (n : ℕ) :
    ‖ZMod.stdAddChar (n : ZMod P) - 1‖ ≤ 8 * (n : ℝ) / P := by
  have hc : ZMod.stdAddChar (n : ZMod P) =
      Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) / P : ℝ) : ℂ)) := by
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
    push_cast
    congr 1
    ring
  rw [hc]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (by positivity))
    (by positivity)

theorem kernel_nonneg (Z : ℕ) (y : ZMod P) : 0 ≤ kernel Z y := by
  unfold kernel
  positivity

theorem kernel_le (Z : ℕ) (y : ZMod P) : kernel Z y ≤ (Z : ℝ) := by
  change ‖ksum Z y‖ ^ 2 / (Z : ℝ) ≤ _
  rcases Z.eq_zero_or_pos with rfl | hZ
  · simp
  rw [div_le_iff₀ (by positivity), ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (ksum_norm_le Z y) _

theorem kernel_lower (Z : ℕ) (y : ZMod P) (h : 50 * Z * y.val ≤ P) :
    (Z : ℝ) / 4 ≤ kernel Z y := by
  rcases Z.eq_zero_or_pos with rfl | hZ
  · simp [kernel]
  have hP : 0 < (P : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime P).pos
  have hj (j : ℕ) (hj : j ∈ range Z) :
      ‖ZMod.stdAddChar ((j : ZMod P) * y) - 1‖ ≤ (1 : ℝ) / 2 := by
    have hh : 50 * (j * y.val) ≤ P := by
      rw [← Nat.mul_assoc]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 50 (mem_range.mp hj).le)).trans h
    have hc := char_near_one (P := P) (j * y.val)
    rw [Nat.cast_mul, ZMod.natCast_zmod_val] at hc
    refine hc.trans ((div_le_iff₀ hP).mpr ?_)
    have hhr : (50 : ℝ) * ((j * y.val : ℕ) : ℝ) ≤ P := by exact_mod_cast hh
    linarith [show (0 : ℝ) ≤ ((j * y.val : ℕ) : ℝ) by positivity]
  have hsum : ‖ksum Z y - (Z : ℂ)‖ ≤ (Z : ℝ) / 2 := by
    have he : (∑ _j ∈ range Z, (1 : ℂ)) = (Z : ℂ) := by simp
    unfold ksum
    rw [← he, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum hj).trans ?_)
    simp [div_eq_mul_inv]
  have hnorm : (Z : ℝ) / 2 ≤ ‖ksum Z y‖ := by
    have ht := norm_sub_norm_le (Z : ℂ) (ksum Z y)
    rw [norm_sub_rev, Complex.norm_natCast] at ht
    linarith
  change _ ≤ ‖ksum Z y‖ ^ 2 / (Z : ℝ)
  rw [le_div_iff₀ (by positivity)]
  linarith [pow_le_pow_left₀ (by positivity) hnorm 2]

theorem kernel_step (Z : ℕ) (y : ZMod P) :
    |kernel Z (y+1) - kernel Z y| ≤ 100 * (Z : ℝ)^2 / P := by
  rcases Z.eq_zero_or_pos with rfl | hZ
  · simp [kernel]
  have hj (j : ℕ) (hj : j ∈ range Z) :
      ‖ZMod.stdAddChar ((j : ZMod P) * (y+1)) - ZMod.stdAddChar ((j : ZMod P)*y)‖ ≤
        8 * (Z : ℝ) / P := by
    rw [mul_add, mul_one, AddChar.map_add_eq_mul, ← mul_sub_one, norm_mul]
    have hu : ‖ZMod.stdAddChar ((j : ZMod P)*y)‖ = 1 := by simp [ZMod.stdAddChar_apply]
    rw [hu, one_mul]
    refine (char_near_one j).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_range.mp hj).le) (by positivity))
      (by positivity)
  have hsum : ‖ksum Z (y+1) - ksum Z y‖ ≤ 8 * (Z : ℝ)^2 / P := by
    unfold ksum
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum hj).trans ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    exact le_of_eq (by ring)
  have hsum' := (abs_norm_sub_norm_le (ksum Z (y+1)) (ksum Z y)).trans hsum
  have hadd : |‖ksum Z (y+1)‖ + ‖ksum Z y‖| ≤ 2 * (Z : ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    linarith [ksum_norm_le Z (y+1), ksum_norm_le Z y]
  change |‖ksum Z (y+1)‖ ^ 2 / (Z : ℝ) - ‖ksum Z y‖ ^ 2 / (Z : ℝ)| ≤ _
  rw [← sub_div, abs_div, abs_of_nonneg (show 0 ≤ (Z : ℝ) by positivity), sq_sub_sq,
    abs_mul, div_le_iff₀ (by positivity)]
  refine (mul_le_mul hadd hsum' (abs_nonneg _) (by positivity)).trans ?_
  have hpos : 0 ≤ (Z : ℝ)^3 / P := by positivity
  calc
    _ = 16 * ((Z : ℝ)^3 / P) := by ring
    _ ≤ 100 * ((Z : ℝ)^3 / P) := mul_le_mul_of_nonneg_right (by norm_num) hpos
    _ = _ := by ring

end EG02
