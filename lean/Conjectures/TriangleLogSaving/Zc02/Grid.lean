import Mathlib

open Finset

namespace ZDen

private theorem grid_step (f : ℝ → ℝ) (N : ℕ) :
    (∑ i ∈ range (N+1), ∑ j ∈ range (N+1), f |(i:ℝ)-(j:ℝ)|) =
    (∑ i ∈ range N, ∑ j ∈ range N, f |(i:ℝ)-(j:ℝ)|) +
      2 * (∑ k ∈ range N, f ((k:ℝ)+1)) + f 0 := by
  have he : (∑ j ∈ range N, f |(N:ℝ)-(j:ℝ)|) = ∑ k ∈ range N, f ((k:ℝ)+1) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun j hj => ?_
    have h := mem_range.mp hj
    rw [Nat.cast_sub (by omega : j ≤ N-1), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    congr 1
    rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])]
    ring
  have he' : (∑ i ∈ range N, f |(i:ℝ)-(N:ℝ)|) = ∑ k ∈ range N, f ((k:ℝ)+1) := by
    rw [← he]
    exact sum_congr rfl fun i _ => congrArg f (abs_sub_comm _ _)
  rw [sum_range_succ]
  simp only [sum_range_succ, sum_add_distrib, he', he, sub_self, abs_zero]
  ring

private theorem grid_dist (N : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range N, |(i:ℝ)-(j:ℝ)|) = ((N:ℝ)^3-N)/3 := by
  have hs (n : ℕ) : (∑ k ∈ range n, ((k:ℝ)+1)) = (n:ℝ)*(n+1)/2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring
  induction N with
  | zero => simp
  | succ n ih =>
    rw [grid_step (fun x => x), ih, hs, Nat.cast_succ]
    ring

private theorem grid_exp (a b : ℝ) (hb : 0 < b) (hab : b*a = 100) (N : ℕ) :
    (∑ i ∈ range N, ∑ j ∈ range N, Real.exp (-a * (|(i:ℝ)-(j:ℝ)|/100))) ≤
      (N:ℝ) * (2*b+1) := by
  have hs (n : ℕ) : (∑ k ∈ range n, Real.exp (-a * (((k:ℝ)+1)/100))) ≤
      b * (1 - Real.exp (-a * ((n:ℝ)/100))) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, Nat.cast_succ]
      have hx := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a/100))
        (show 0 ≤ b * Real.exp (-a * (((n:ℝ)+1)/100)) by positivity)
      rw [mul_assoc b _ (Real.exp _), ← Real.exp_add,
        show -a * (((n:ℝ)+1)/100) + a / 100 = -a * (n/100) by ring] at hx
      linarith [congrArg (fun t : ℝ => t * Real.exp (-a * (((n:ℝ)+1)/100))) hab]
  induction N with
  | zero => simp
  | succ n ih =>
    rw [grid_step (fun x => Real.exp (-a * (x/100))), Nat.cast_succ]
    simp only [zero_div, mul_zero, Real.exp_zero]
    linarith [hs n, mul_pos hb (Real.exp_pos (-a * ((n:ℝ)/100)))]

theorem grid (C L : ℝ) (N : ℕ) (hC : 0 < C) (hl : 1 ≤ L)
    (hn₁ : 98*L ≤ (N : ℝ)) (hn₂ : (N : ℝ) ≤ 99*L) (hc : 1000*C ≤ L) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
       let u := |(i:ℝ)-(j:ℝ)|/100
       (101/100*Real.exp (-4*u) + 1/100*Real.exp (-2*u))*L^2 + 55/100*u + C)
      ≤ (725/1000:ℝ) * N^2 * L := by
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hl
  have hN : 0 < (N:ℝ) := by linarith only [hC, hc, hn₁]
  have h4 := mul_le_mul_of_nonneg_right
    (grid_exp 4 25 (by norm_num) (by norm_num) N) (sq_nonneg L)
  have h2 := mul_le_mul_of_nonneg_right
    (grid_exp 2 50 (by norm_num) (by norm_num) N) (sq_nonneg L)
  have hlow := mul_le_mul_of_nonneg_right hn₁ (mul_pos hN hL).le
  have hupp := mul_le_mul_of_nonneg_right hn₂ (sq_nonneg (N:ℝ))
  have hcost := mul_le_mul_of_nonneg_right hc (sq_nonneg (N:ℝ))
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum, ← sum_div, sum_const, card_range,
    nsmul_eq_mul, grid_dist]
  linarith [mul_pos (sq_pos_of_pos hN) hL]

end ZDen
