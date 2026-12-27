import Mathlib

theorem Conjectures.MolsTen.BordaCountScoreSumBound : ∀ (V n : ℕ), 2 * (∑ i ∈ Finset.range n, (i : ℝ)) = n * (n - 1) ∧ ∑ i ∈ Finset.range n, (V : ℝ) * i = V * (∑ i ∈ Finset.range n, (i : ℝ)) ∧ 2 * (∑ i ∈ Finset.range n, (V : ℝ) * i) = V * n * (n - 1) ∧ ∑ i ∈ Finset.range n, (i : ℝ) ≤ n ^ 2 := by
  intro V n
  have h2 : ∀ m : ℕ, 2 * (∑ i ∈ Finset.range m, (i : ℝ)) =
      m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      push_cast
      linarith
  have hmul : ∑ i ∈ Finset.range n, (V : ℝ) * i =
      V * (∑ i ∈ Finset.range n, (i : ℝ)) :=
    by rw [Finset.mul_sum]
  refine ⟨h2 n, hmul, ?_, ?_⟩
  · rw [hmul]
    have h3 := h2 n
    linear_combination (V : ℝ) * h3
  · have h3 := h2 n
    nlinarith [sq_nonneg (n : ℝ), (show (0 : ℝ) ≤ n by positivity)]
