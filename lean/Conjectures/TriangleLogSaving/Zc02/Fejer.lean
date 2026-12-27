import Mathlib

open Finset

namespace ZDen

private theorem cos_grid_nonneg (N : ℕ) (x : ℝ) :
    0 ≤ ∑ i ∈ range N, ∑ j ∈ range N,
      Real.cos (x * (|(i:ℝ)-(j:ℝ)|/100)) := by
  have h (i j : ℕ) : Real.cos (x * (|(i:ℝ)-(j:ℝ)|/100)) =
      Real.cos (x * i / 100 - x * j / 100) := by
    rcases le_total (j : ℝ) (i : ℝ) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      congr 1
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr h), ← Real.cos_neg (x * i / 100 - x * j / 100)]
      congr 1
      ring
  simp only [h, Real.cos_sub, sum_add_distrib, ← mul_sum, ← sum_mul]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private theorem cos_grid_near {N i j : ℕ} {L x : ℝ} (hl : 1 ≤ L)
    (hn : (N : ℝ) ≤ 100*L) (hx : |x| ≤ 1/(100*L)) (hi : i ∈ range N) (hj : j ∈ range N) :
    (99/100 : ℝ) ≤ (16 / (16 + x^2)) * Real.cos (x * (|(i:ℝ)-(j:ℝ)|/100)) := by
  have hL : 0 < L := by linarith
  have hi' : (i : ℝ) ≤ N := by exact_mod_cast (mem_range.mp hi).le
  have hj' : (j : ℝ) ≤ N := by exact_mod_cast (mem_range.mp hj).le
  have hg : |(i:ℝ)-(j:ℝ)| / 100 ≤ L := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 100), abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
  have hxl := (le_div_iff₀ (by positivity : 0 < 100*L)).mp hx
  have hx' : |x| ≤ 1/100 := by nlinarith [abs_nonneg x]
  have ht : |x * (|(i:ℝ)-(j:ℝ)|/100)| ≤ 1/100 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ |(i:ℝ)-(j:ℝ)| / 100)]
    exact (mul_le_mul_of_nonneg_left hg (abs_nonneg x)).trans (by linarith)
  have hweight : (999/1000 : ℝ) ≤ 16 / (16 + x^2) := by
    rw [le_div_iff₀ (by positivity : 0 < 16 + x^2)]
    nlinarith [sq_abs x, pow_le_pow_left₀ (abs_nonneg x) hx' 2]
  have hc (u : ℝ) (hu : |u| ≤ 1/100) : (999/1000 : ℝ) ≤ Real.cos u := by
    apply le_trans _ (Real.one_sub_sq_div_two_le_cos (x := u))
    nlinarith [sq_abs u, pow_le_pow_left₀ (abs_nonneg u) hu 2]
  exact le_trans (by norm_num : (99/100 : ℝ) ≤ 999/1000 * (999/1000))
    (mul_le_mul hweight (hc _ ht) (by norm_num) (by positivity))

theorem fejer (S : Finset ℝ) (m : ℝ → ℕ) (N : ℕ) (L : ℝ)
    (hl : 1 ≤ L) (hn : (N : ℝ) ≤ 100*L) :
    (99/100 : ℝ) * (N:ℝ)^2 *
      (∑ y ∈ S, ∑ z ∈ S, if |y-z| ≤ 1/(100*L) then (m y:ℝ)*m z else 0) ≤
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      ∑ y ∈ S, ∑ z ∈ S, (m y:ℝ)*m z *
        ((16 / (16 + (y-z)^2)) * Real.cos ((y-z) * (|(i:ℝ)-(j:ℝ)|/100))) := by
  conv_rhs => rw [← sum_product' (range N) (range N), sum_comm]
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  conv_rhs => rw [sum_comm]
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [sum_product]
  by_cases h : |y-z| ≤ 1/(100*L)
  · rw [ite_eq_left h]
    calc
      _ = ∑ _i ∈ range N, ∑ _j ∈ range N, (m y:ℝ)*m z * (99/100) := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        ring
      _ ≤ _ := sum_le_sum fun _ hi => sum_le_sum fun _ hj =>
        mul_le_mul_of_nonneg_left (cos_grid_near hl hn h hi hj) (by positivity)
  · rw [ite_eq_right h, mul_zero]
    simp only [← mul_sum]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (cos_grid_nonneg N (y-z)))

end ZDen
