import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedBumpDeriv
import Mathlib.Data.Nat.Choose.Bounds

namespace P61.Base.Seed
noncomputable section

private theorem abs_glue_step (n : ℕ) {x : ℝ} (hx : 0 < x) :
    |x^2 * iteratedDeriv (n+2) expNegInvGlue x| ≤
      |iteratedDeriv (n+1) expNegInvGlue x| +
        2 * ((n:ℝ) + 1) * x * |iteratedDeriv (n+1) expNegInvGlue x| +
        ((n:ℝ) + 1) * n * |iteratedDeriv n expNegInvGlue x| := by
  rw [glue_recurrence (n+1)]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.add_sub_cancel, sub_mul, one_mul]
  apply (abs_sub _ _).trans
  apply add_le_add
  · apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * ((n:ℝ) + 1) * x)]
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((n:ℝ) + 1) * n)]

private theorem weighted_step (n m : ℕ) {x : ℝ} (hx : 0 < x) :
    (x⁻¹)^m * |iteratedDeriv (n+2) expNegInvGlue x| ≤
      (x⁻¹)^(m+2) * |iteratedDeriv (n+1) expNegInvGlue x| +
      2 * ((n:ℝ) + 1) * ((x⁻¹)^(m+1) * |iteratedDeriv (n+1) expNegInvGlue x|) +
      ((n:ℝ)+1) * n * ((x⁻¹)^(m+2) * |iteratedDeriv n expNegInvGlue x|) := by
  have he : (x⁻¹)^m * |iteratedDeriv (n+2) expNegInvGlue x| =
      (x⁻¹)^(m+2) * |x^2 * iteratedDeriv (n+2) expNegInvGlue x| := by
    rw [abs_mul (x^2), abs_of_nonneg (sq_nonneg x), pow_add]
    field_simp
  rw [he]
  apply (mul_le_mul_of_nonneg_left (abs_glue_step n hx) (by positivity : 0 ≤ (x⁻¹)^(m+2))).trans
  refine le_of_eq ?_
  rw [pow_add x⁻¹ m 2, pow_succ x⁻¹ m]
  field_simp

private theorem quota_middle (n j : ℕ) (hj : 2*n ≤ j) :
    2 * ((n:ℝ)+1) * ((3:ℝ)^(n+1) * ((j+1).factorial : ℝ)) ≤
      (3:ℝ)^(n+1) * ((j+2).factorial : ℝ) := by
  rw [Nat.factorial_succ (j+1), Nat.cast_mul]
  have h : 2 * ((n:ℝ)+1) ≤ ((j+1+1:ℕ):ℝ) := by exact_mod_cast (show 2*(n+1) ≤ j+1+1 by omega)
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (3:ℝ)^(n+1) * ((j+1).factorial : ℝ))).trans
  exact le_of_eq (by ring)

private theorem quota_last (n j : ℕ) (hj : 2*n ≤ j) :
    ((n:ℝ)+1) * n * ((3:ℝ)^n * (j.factorial : ℝ)) ≤
      (3:ℝ)^(n+1) * ((j+2).factorial : ℝ) := by
  rw [Nat.factorial_succ (j+1), Nat.factorial_succ j]
  push_cast
  have h : (n:ℝ) ≤ j := by exact_mod_cast (show n ≤ j by omega)
  calc
    _ ≤ ((j:ℝ)+1+1) * (j+1) * (3^(n+1) * (j.factorial : ℝ)) := by
      gcongr <;> linarith
    _ = _ := by ring

private theorem glue_weight_zero (m : ℕ) {x : ℝ} (hx : 0 < x) :
    (x⁻¹)^m * |expNegInvGlue x| ≤ (m.factorial : ℝ) := by
  have hm : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rw [abs_of_nonneg (expNegInvGlue.nonneg _), expNegInvGlue, ite_eq_right hx.not_ge,
    Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm (m.factorial:ℝ)]
  exact (div_le_iff₀ hm).mp (Real.pow_div_factorial_le_exp _ (inv_pos.mpr hx).le m)

theorem glue_weighted (n m : ℕ) {x : ℝ} (hx : 0 < x) :
    (x⁻¹)^m * |iteratedDeriv n expNegInvGlue x| ≤
      3^n * ((m + 2*n).factorial : ℝ) := by
  induction n using Nat.twoStepInduction generalizing m with
  | zero => simpa using glue_weight_zero m hx
  | one =>
    have hw := glue_weight_zero (m+2) hx
    rw [← glue_ode x, abs_mul, abs_of_nonneg (sq_nonneg _), pow_add] at hw
    have he : (x⁻¹)^m * (x⁻¹)^2 * (x^2 * |iteratedDeriv 1 expNegInvGlue x|) =
        (x⁻¹)^m * |iteratedDeriv 1 expNegInvGlue x| := by field_simp
    rw [he] at hw
    simpa using hw.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num : (1:ℝ) ≤ 3))
  | more n ih ih' =>
    let j := m + 2 + 2*n
    have hj : 2*n ≤ j := by unfold j; omega
    have ha := ih' (m+2)
    have hb := ih' (m+1)
    have hc := ih (m+2)
    rw [show m + 2 + 2*(n+1) = j+2 by unfold j; omega] at ha
    rw [show m + 1 + 2*(n+1) = j+1 by unfold j; omega] at hb
    rw [show m + 2*(n+2) = j+2 by unfold j; omega]
    have hb' := (mul_le_mul_of_nonneg_left hb
      (by positivity : 0 ≤ 2 * ((n:ℝ)+1))).trans (quota_middle n j hj)
    have hc' := (mul_le_mul_of_nonneg_left hc
      (by positivity : 0 ≤ ((n:ℝ)+1) * n)).trans (quota_last n j hj)
    apply (weighted_step n m hx).trans
    apply (add_le_add (add_le_add ha hb') hc').trans
    rw [pow_succ (3:ℝ) (n+1)]
    exact le_of_eq (by ring)

theorem glue_deriv_le (n : ℕ) (x : ℝ) :
    |iteratedDeriv n expNegInvGlue x| ≤ 12^n * (n.factorial : ℝ)^2 := by
  rcases le_or_gt x 0 with h|h
  · rw [glue_flat n h, abs_zero]
    positivity
  have hw : |iteratedDeriv n expNegInvGlue x| ≤ 3^n * ((2*n).factorial : ℝ) := by
    simpa using glue_weighted n 0 h
  have hc : (2*n).factorial ≤ 2^(2*n) * n.factorial^2 := by
    have he := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
    rw [show 2*n-n = n by omega] at he
    rw [← he, sq, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))
  have hc' : ((2*n).factorial:ℝ) ≤ (2:ℝ)^(2*n) * (n.factorial:ℝ)^2 := by exact_mod_cast hc
  apply hw.trans
  apply (mul_le_mul_of_nonneg_left hc' (by positivity : 0 ≤ (3:ℝ)^n)).trans
  rw [pow_mul, ← mul_assoc, ← mul_pow]
  norm_num

end
end P61.Base.Seed
