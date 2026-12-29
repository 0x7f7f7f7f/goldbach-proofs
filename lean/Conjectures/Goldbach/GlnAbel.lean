import Mathlib

theorem Conjectures.Goldbach.GlnAbel : (by
  classical
  exact ∀ (N : ℕ) (a b : ℕ → ℝ) (E : ℝ), 0 ≤ E →
    (∀ m ≤ N, |∑ p ∈ ((Finset.range (m+1)).filter Nat.Prime), a p| ≤ E) →
    |∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), a p * b (N-p)| ≤ E * (|b 0| + ∑ i ∈ Finset.range N, |b (i+1) - b i|)) := by
  classical
  intro N a b E _ h
  let g := fun p => if Nat.Prime p then a p else 0
  have bound (m : ℕ) (hm : m ≤ N) : |∑ p ∈ Finset.range (m+1), g p| ≤ E := by
    simpa only [Finset.sum_filter, g] using h m hm
  have parts := Finset.sum_range_by_parts (fun j => b (N-j)) g (N+1)
  simp only [smul_eq_mul, Nat.add_sub_cancel, Nat.sub_self] at parts
  have expand : (∑ p ∈ (Finset.range (N+1)).filter Nat.Prime, a p * b (N-p)) =
      ∑ p ∈ Finset.range (N+1), b (N-p) * g p := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : Nat.Prime p <;> simp [g, hp, mul_comm]
  rw [expand, parts, mul_add, Finset.mul_sum _ _ E]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (bound N le_rfl) (abs_nonneg _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_range_reflect (fun i => E * |b (i + 1) - b i|)]
    apply Finset.sum_le_sum
    intro i hi
    have hlt := Finset.mem_range.mp hi
    rw [abs_mul, mul_comm, abs_sub_comm, show N - 1 - i + 1 = N - i by omega,
      show N - 1 - i = N - (i + 1) by omega]
    exact mul_le_mul_of_nonneg_right (bound i hlt.le) (abs_nonneg _)
