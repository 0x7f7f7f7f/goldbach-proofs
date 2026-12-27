import Conjectures.TriangleLogSaving.Ze02.Mobius.Series

noncomputable section
open MeasureTheory Set ZetaWindow HalfLog
open scoped ArithmeticFunction.Moebius
namespace GridStability.Mobius

theorem node_shift {n d : ℕ} (hn : 1 ≤ n) (hd : d ≠ 0) :
    node n + Real.log d = node (n * d^2) := by
  have h : (n : ℝ) ≠ 0 := by positivity
  have hd' : (d : ℝ) ≠ 0 := by positivity
  rw [node, node, Nat.cast_mul, Nat.cast_pow, Real.log_mul h (pow_ne_zero _ hd'),
    Real.log_pow]
  push_cast
  ring

/- Keep a quarter of the sampled smallness and three quarters of the decay. -/
theorem quarter {x δ y : ℝ} (hx : 0 ≤ x) (hδ : x ≤ δ) (hy : x ≤ Real.exp (-y)) :
    x ≤ δ ^ ((1:ℝ)/4) * Real.exp (-((3/4)*y)) := by
  calc
    x = x ^ ((1:ℝ)/4) * x ^ ((3:ℝ)/4) := by
      rw [← Real.rpow_add_of_nonneg hx (by norm_num : (0:ℝ) ≤ 1/4)
        (by norm_num : (0:ℝ) ≤ 3/4), show (1:ℝ)/4 + 3/4 = 1 by norm_num, Real.rpow_one]
    _ ≤ δ ^ ((1:ℝ)/4) * Real.exp (-y) ^ ((3:ℝ)/4) := by
      exact mul_le_mul (Real.rpow_le_rpow hx hδ (by norm_num))
        (Real.rpow_le_rpow hx hy (by norm_num)) (Real.rpow_nonneg hx _)
        (Real.rpow_nonneg (hx.trans hδ) _)
    _ = _ := by rw [← Real.exp_mul, show -y * (3/4) = -(3/4*y) by ring]

theorem sample_decay {f : ℝ → ℝ} (hb : bounded f) {δ : ℝ}
    (hs : samples f δ) {n : ℕ} (hn : 1 ≤ n) {d : ℕ} (hd : d ≠ 0) :
    |f (node n + Real.log d)| ≤ δ ^ ((1:ℝ)/4) * Real.exp (-((3/4)*Real.log d)) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ node n := div_nonneg (Real.log_nonneg hn') (by norm_num)
  apply quarter (abs_nonneg _)
  · rw [node_shift hn hd]
    exact hs _ (Nat.one_le_iff_ne_zero.mpr (by positivity))
  · exact (value_bound hb _).trans (Real.exp_monotone (neg_le_neg
      ((le_add_of_nonneg_left h0).trans (le_abs_self _))))

theorem series_samples {f : ℝ → ℝ} (hb : bounded f) {δ : ℝ} (hδ : 0 < δ)
    (hs : samples f δ) {n : ℕ} (hn : 1 ≤ n) :
    |W f (node n)| ≤ cost (5/4) * δ ^ ((1:ℝ)/4) := by
  refine abs_sum_bound (by norm_num : (1:ℝ) < 5/4) ?_
  intro d
  rw [Real.norm_eq_abs, piece, abs_mul]
  by_cases hd : d = 0
  · subst d
    rw [coeff, damp_zero (by norm_num : (0:ℝ) < 1/2), mul_zero, abs_zero, zero_mul]
    exact mul_nonneg (damp_nonneg _ _) (by positivity)
  refine (mul_le_mul (coeff_bound d) (sample_decay hb hs hn hd)
    (abs_nonneg _) (damp_nonneg _ _)).trans_eq ?_
  have he := damp_shift (by norm_num : (0:ℝ) < 3/4) 0 d
  rw [zero_add, mul_zero, neg_zero, Real.exp_zero, mul_one,
    show (3:ℝ)/4 + 1/2 = 5/4 by norm_num] at he
  rw [mul_left_comm, he, mul_comm]

end GridStability.Mobius

