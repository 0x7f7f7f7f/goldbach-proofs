import Mathlib

theorem Conjectures.MolsTen.TcpAimdWindowSumBound : ∀ (w0 : ℝ) (n : ℕ), 0 ≤ w0 → ∑ i ∈ Finset.range n, (w0 + i) = n * w0 + ∑ i ∈ Finset.range n, (i : ℝ) ∧ 2 * (∑ i ∈ Finset.range n, (i : ℝ)) = n * (n - 1) ∧ ∑ i ∈ Finset.range n, (w0 + i) ≤ n * w0 + n ^ 2 := by
  intro w0 n hw0
  have h2 : ∀ m : ℕ, 2 * (∑ i ∈ Finset.range m, (i : ℝ)) =
      m * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      push_cast
      linarith
  have hsplit : ∑ i ∈ Finset.range n, (w0 + i) =
      n * w0 + ∑ i ∈ Finset.range n, (i : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  refine ⟨hsplit, h2 n, ?_⟩
  rw [hsplit]
  have h3 := h2 n
  nlinarith [sq_nonneg (n : ℝ), (show (0 : ℝ) ≤ n by positivity)]
