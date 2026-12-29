import Mathlib

theorem Conjectures.Goldbach.GlnStability : (by
  classical
  exact ∀ (N : ℕ) (a b : ℕ → ℝ),
    let R := fun f : ℕ → ℝ => ∑ n ∈ (Finset.range (N + 1)), f n * f (N-n)
    (R a - R b)^2 ≤ (∑ n ∈ (Finset.range (N + 1)), (a n - b n)^2) * ∑ n ∈ (Finset.range (N + 1)), (a n + b n)^2) := by
  classical
  intro N a b R
  have hrefl_ab : ∑ n ∈ Finset.range (N + 1), a n * b (N - n) =
      ∑ n ∈ Finset.range (N + 1), b n * a (N - n) := by
    have h := Finset.sum_range_reflect (fun n => b n * a (N - n)) (N + 1)
    rw [← h]
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hle : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hsub : N + 1 - 1 - n = N - n := by omega
    have hsub2 : N - (N - n) = n := by omega
    rw [hsub, hsub2, mul_comm]
  have hdiff : R a - R b = ∑ n ∈ Finset.range (N + 1), (a n - b n) * (a (N - n) + b (N - n)) := by
    have hexpand : ∀ n : ℕ, (a n - b n) * (a (N - n) + b (N - n)) =
        a n * a (N - n) - b n * b (N - n) + (a n * b (N - n) - b n * a (N - n)) := by
      intro n
      ring
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, hrefl_ab, sub_self, add_zero]
    rfl
  have hrefl_sum : ∑ n ∈ Finset.range (N + 1), (a (N - n) + b (N - n)) ^ 2 =
      ∑ n ∈ Finset.range (N + 1), (a n + b n) ^ 2 := by
    have h := Finset.sum_range_reflect (fun n => (a n + b n) ^ 2) (N + 1)
    rw [← h]
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hsub : N + 1 - 1 - n = N - n := by omega
    rw [hsub]
  rw [hdiff, ← hrefl_sum]
  exact Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (N + 1)) (fun n => a n - b n) (fun n => a (N - n) + b (N - n))
