import Mathlib

theorem Conjectures.MolsTen.ReservoirSamplingTelescopeProductBound : ∀ (n : ℕ), ∏ i ∈ Finset.range n, ((i : ℝ) + 1) / ((i : ℝ) + 2) = 1 / ((n : ℝ) + 1) ∧ 0 < ∏ i ∈ Finset.range n, ((i : ℝ) + 1) / ((i : ℝ) + 2) ∧ ∏ i ∈ Finset.range n, ((i : ℝ) + 1) / ((i : ℝ) + 2) ≤ 1 ∧ (∏ i ∈ Finset.range n, ((i : ℝ) + 1) / ((i : ℝ) + 2)) * ((n : ℝ) + 1) = 1 := by
  intro n
  have htele : ∀ m : ℕ, ∏ i ∈ Finset.range m, ((i : ℝ) + 1) / ((i : ℝ) + 2) =
      1 / ((m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, ih]
      push_cast
      field_simp
      ring
  have hn : (0 : ℝ) ≤ n := by positivity
  refine ⟨htele n, ?_, ?_, ?_⟩
  · rw [htele n]
    positivity
  · rw [htele n, div_le_one (by linarith)]
    linarith
  · rw [htele n]
    field_simp
