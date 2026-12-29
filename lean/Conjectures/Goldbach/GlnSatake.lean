import Mathlib

theorem Conjectures.Goldbach.GlnSatake : (by
  classical
  exact ∀ (N d k : ℕ) (z : ℕ → Fin d → ℂ) (w : ℕ → ℝ),
    (∀ p ∈ (Finset.range (N + 1)), ∀ i, ‖z p i‖ = 1) →
    ‖∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), (w p : ℂ) * ((∑ i, z p i ^ k) * (∑ i, z (N-p) i ^ k))‖ ≤
    (d : ℝ)^2 * ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), |w p|) := by
  intro N d k z w h
  have bound (m : ℕ) (hm : m ≤ N) : ‖∑ i, z m i ^ k‖ ≤ (d : ℝ) := by
    apply (norm_sum_le _ _).trans
    simp [norm_pow, h m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hp' : p ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm ((d : ℝ)^2), sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (bound p hp') (bound (N-p) (Nat.sub_le _ _)) (norm_nonneg _) (Nat.cast_nonneg _))
    (abs_nonneg _)
