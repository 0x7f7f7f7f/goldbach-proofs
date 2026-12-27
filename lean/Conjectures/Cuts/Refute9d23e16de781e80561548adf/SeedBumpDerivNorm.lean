import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedBumpDerivBound

open Finset MeasureTheory
open scoped ContDiff

namespace P61.Base.Seed
noncomputable section

private theorem glue_product_term {n i : ℕ} (hi : i ≤ n) :
    (n.choose i : ℝ) * (12^i * (i.factorial : ℝ)^2) *
        (12^(n-i) * ((n-i).factorial : ℝ)^2) ≤
      12^n * (n.factorial : ℝ)^2 := by
  have he : (n.choose i : ℝ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have hc : (1:ℝ) ≤ n.choose i := by exact_mod_cast Nat.choose_pos hi
  have hf : (i.factorial : ℝ) * (n-i).factorial ≤ n.factorial := by
    rw [← he, mul_assoc]
    exact le_mul_of_one_le_left (by positivity) hc
  calc
    _ = (12^i * 12^(n-i)) * ((n.choose i : ℝ) * i.factorial * (n-i).factorial) *
          ((i.factorial : ℝ) * (n-i).factorial) := by ring
    _ ≤ 12^n * (n.factorial : ℝ)^2 := by
      rw [← pow_add, Nat.add_sub_of_le hi, he, sq, ← mul_assoc ((12:ℝ)^n) (n.factorial:ℝ) (n.factorial:ℝ)]
      exact mul_le_mul_of_nonneg_left hf (by positivity)

theorem raw_deriv_le (ε : ℝ) (n : ℕ) (x : ℝ) :
    |iteratedDeriv n (raw ε) x| ≤ ((n:ℝ)+1) * (12^n * (n.factorial : ℝ)^2) := by
  have hl : ContDiff ℝ ∞ (fun x => expNegInvGlue (ε+x)) :=
    expNegInvGlue.contDiff.comp (contDiff_const.add contDiff_id)
  have hr : ContDiff ℝ ∞ (fun x => expNegInvGlue (ε-x)) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  unfold raw
  rw [iteratedDeriv_fun_mul (hl.contDiffAt.of_le (by simp)) (hr.contDiffAt.of_le (by simp))]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ (12^n * (n.factorial : ℝ)^2) ?_).trans
  · simp [nsmul_eq_mul]
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [iteratedDeriv_comp_const_add, iteratedDeriv_comp_const_sub, smul_eq_mul,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
  apply le_trans _ (glue_product_term hi')
  exact mul_le_mul (mul_le_mul_of_nonneg_left (glue_deriv_le i _) (by positivity))
    (glue_deriv_le _ _) (abs_nonneg _) (by positivity)

theorem bump_deriv_le {ε : ℝ} (hp : 0 < ε) (n : ℕ) (x : ℝ) :
    |iteratedDeriv n (bump ε) x| ≤
      (((n:ℝ)+1) * (12^n * (n.factorial : ℝ)^2)) / ∫ t, raw ε t := by
  unfold bump
  rw [iteratedDeriv_div_const, abs_div, abs_of_pos (raw_integral hp)]
  exact div_le_div_of_nonneg_right (raw_deriv_le _ _ _) (raw_integral hp).le

private theorem weighted_half (N : ℕ) :
    (∑ n ∈ range N, ((n:ℝ)+1) * (1/2)^n) ≤ 4 := by
  suffices (∑ n ∈ range N, ((n:ℝ)+1) * (1/2)^n) +
      (2 * (N:ℝ) + 4) * (1/2)^N = 4 by
    exact le_trans (le_add_of_nonneg_right (by positivity)) this.le
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ, pow_succ]
    push_cast
    linarith

theorem factorial_sum_le {M : ℝ} (hM : 0 < M) (f : ℝ → ℝ)
    (h : ∀ n x, |iteratedDeriv n f x| ≤ (((n:ℝ)+1) * (12^n * (n.factorial : ℝ)^2)) / M)
    (x : ℝ) (N : ℕ) :
    (∑ n ∈ range (N+1), |iteratedDeriv n f x| / (24^n * (n.factorial : ℝ)^2)) ≤ 4 / M := by
  apply le_trans _ (div_le_div_of_nonneg_right (weighted_half (N+1)) hM.le)
  rw [sum_div]
  apply sum_le_sum
  intro n _
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  apply (div_le_div_of_nonneg_right (h n x) (by positivity : 0 ≤ 24^n * (n.factorial : ℝ)^2)).trans
  refine le_of_eq ?_
  rw [show (1/2:ℝ) = 12/24 by norm_num, div_pow]
  field_simp

theorem bump_sum_le {ε : ℝ} (hp : 0 < ε) (x : ℝ) (N : ℕ) :
    (∑ n ∈ range (N+1), |iteratedDeriv n (bump ε) x| /
      (24^n * (n.factorial : ℝ)^2)) ≤ 4 / ∫ t, raw ε t :=
  factorial_sum_le (raw_integral hp) _ (bump_deriv_le hp) x N

end
end P61.Base.Seed
