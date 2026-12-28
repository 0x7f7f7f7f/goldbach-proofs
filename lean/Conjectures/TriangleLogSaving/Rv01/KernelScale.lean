import Conjectures.TriangleLogSaving.Rv01.KernelTail

/-! The radial integral uses a compact annulus and its total variation is
    logarithmic. The rate at its outer endpoint uses a fractional power. -/
noncomputable section
namespace TriangleRv01.LogKernel

def tiny (H : ℝ) (n : ℕ) := (H^n)⁻¹

def cut (H : ℝ) := 50000 * Real.log H

variable {H : ℝ} {i j k : ℕ}

lemma tiny_nn (h : 1 ≤ H) (i : ℕ) : 0 ≤ tiny H i := by
  have hp : 0 < H := by linarith
  unfold tiny
  positivity

lemma tiny_le (h : 1 ≤ H) (hi : i ≤ j) : tiny H j ≤ tiny H i := by
  have hp : 0 < H := by linarith
  exact inv_anti₀ (pow_pos hp _) (pow_le_pow_right₀ h hi)

lemma pay (h : 1 ≤ H) (hi : i + k ≤ j) :
    H^i * tiny H j ≤ tiny H k := by
  have hp : 0 < H := by linarith
  unfold tiny
  rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (pow_pos hp _) (pow_pos hp _),
    one_mul,←pow_add]
  exact pow_le_pow_right₀ h hi

lemma tiny_sum (h : 2 ≤ H) (hi : 1 + k ≤ i) (hj : 1 + k ≤ j) :
    tiny H i + tiny H j ≤ tiny H k := by
  have h1 : 1 ≤ H := by linarith
  calc
    _ ≤ tiny H (1+k) + tiny H (1+k) := add_le_add (tiny_le h1 hi) (tiny_le h1 hj)
    _ ≤ H^1 * tiny H (1+k) := by
      rw [pow_one, ← two_mul]
      exact mul_le_mul_of_nonneg_right h (tiny_nn h1 _)
    _ ≤ _ := pay h1 le_rfl

lemma cut_nn (h : 1 ≤ H) : 0 ≤ cut H := mul_nonneg (by norm_num) (Real.log_nonneg h)

lemma cut_budget (h : 1000000 ≤ H) : 4 * cut H ≤ H^2 := by
  have hp : 0 < H := by linarith
  unfold cut
  nlinarith [Real.log_le_sub_one_of_pos hp]

lemma cut_freq (h : 1 ≤ H) : Real.exp (cut H) ≤ H^100000 := by
  have hp : 0 < H := by linarith
  have he : Real.exp (cut H) = H^50000 := by
    unfold cut
    rw [show (50000:ℝ) = ↑(50000 : ℕ) by norm_num, Real.exp_nat_mul,Real.exp_log hp]
  rw [he]
  exact pow_le_pow_right₀ h (by decide)

lemma cut_tail (h : 1 ≤ H) : Real.exp (-cut H/48) ≤ tiny H 1000 := by
  have hp : 0 < H := by linarith
  rw [neg_div,Real.exp_neg,tiny]
  have he : Real.exp ((1000:ℕ) * Real.log H) = H^1000 := by
    rw [Real.exp_nat_mul,Real.exp_log hp]
  rw [←he]
  refine inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr ?_)
  unfold cut
  norm_num
  linarith [Real.log_nonneg h]

lemma cut_factor (h : 1000000 ≤ H) :
    (6000 * (24 + 4 * cut H)) * Real.exp (-cut H/48) ≤ tiny H 996 := by
  have h1 : 1 ≤ H := by linarith
  have h2 : 12000 ≤ H^2 := by nlinarith
  have hb : 6000 * (24 + 4 * cut H) ≤ H^4 := by
    calc
      _ ≤ 12000 * H^2 := by linarith [cut_budget h]
      _ ≤ H^2 * H^2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = _ := by ring
  exact (mul_le_mul hb (cut_tail h1) (Real.exp_pos _).le (by positivity)).trans
    (pay h1 (by decide))

end TriangleRv01.LogKernel
end
