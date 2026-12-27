import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedStartBounds

open Finset

namespace P61.Base.Seed
noncomputable section

variable {B : Base} {v w f : ℝ → ℝ} {A H : ℝ}

private theorem square_le (n : ℕ) : ((n : ℝ) + 1)^2 ≤ 4^n := by
  have he : (n : ℝ) + 1 ≤ 2^n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
  calc
    _ ≤ ((2:ℝ)^n)^2 := by gcongr
    _ = _ := by rw [← pow_mul, mul_comm n, pow_mul]; norm_num

private theorem half_sum (n : ℕ) : (∑ i ∈ range n, (1/2:ℝ)^i) ≤ 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ, ← sum_mul, pow_zero]
    linarith

theorem projected_sum_le (B : Base) (hA : 0 ≤ A) (hH : 0 < H)
    (hf : ∀ i x, |iteratedDeriv i f x| ≤
      16 * (A * H^(i+1) * ((i+1).factorial : ℝ)^2) * B.α⁻¹)
    (x : ℝ) (N : ℕ) :
    (∑ i ∈ range (N+1), |iteratedDeriv i f x| / ((8*H)^i * (i.factorial : ℝ)^2)) ≤
      32 * H * A * B.α⁻¹ := by
  have hr := B.r_pos
  have hc : 0 ≤ 16 * H * A * B.α⁻¹ := by positivity
  calc
    _ ≤ ∑ i ∈ range (N+1), (16 * H * A * B.α⁻¹) * (1/2)^i := by
      apply sum_le_sum
      intro i _
      have hfact : 0 < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
      apply (div_le_iff₀ (by positivity : 0 < (8*H)^i * (i.factorial : ℝ)^2)).mpr
      apply (hf i x).trans
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        mul_pow ((i:ℝ)+1), pow_succ, mul_pow (8:ℝ)]
      calc
        _ ≤ 16 * (A * (H^i * H) * (4^i * (i.factorial : ℝ)^2)) * B.α⁻¹ := by
          gcongr
          exact square_le i
        _ = _ := by
          have ht : (1/2:ℝ)^i * 8^i = 4^i := by rw [← mul_pow]; norm_num
          rw [← ht]
          ring
    _ ≤ 32 * H * A * B.α⁻¹ := by
      rw [← mul_sum]
      apply (mul_le_mul_of_nonneg_left (half_sum (N+1)) hc).trans
      exact le_of_eq (by ring)

theorem gStar_sum_le (B : Base) (hA : 0 ≤ A) (hH : 0 < H)
    (h : ∀ i y, |iteratedDeriv i (pair B (seed B (bump 0.04)) false true) y| ≤
      A * H^i * (i.factorial : ℝ)^2)
    (x : ℝ) (N : ℕ) :
    (∑ i ∈ range (N+1), |iteratedDeriv i (gStar B) x| / ((8*H)^i * (i.factorial : ℝ)^2)) ≤
      32 * H * A * B.α⁻¹ :=
  projected_sum_le B hA hH (fun i => gStar_deriv_le B (h (i+1))) x N

theorem Prepared.defect_sum_le (p : Prepared B v) (q : Prepared B w) (hA : 0 ≤ A) (hH : 0 < H)
    (h : ∀ i y, |iteratedDeriv i (pair B v false true - pair B w false true) y| ≤
      A * H^i * (i.factorial : ℝ)^2)
    (x : ℝ) (N : ℕ) :
    (∑ i ∈ range (N+1), |iteratedDeriv i (defect B v - defect B w) x| /
      ((8*H)^i * (i.factorial : ℝ)^2)) ≤ 32 * H * A * B.α⁻¹ :=
  projected_sum_le B hA hH (fun i => p.defect_deriv_le q (h (i+1))) x N

end
end P61.Base.Seed
