import Mathlib

theorem Conjectures.MolsTen.ShapleyValueEfficiencyIdentity : (∀ (v : ℕ → ℝ) (n : ℕ), ∑ i ∈ Finset.range n, (v (i + 1) - v i) = v n - v 0 ∧ ∑ i ∈ Finset.range n, (v i - v (i + 1)) = v 0 - v n ∧ (v 0 = 0 → ∑ i ∈ Finset.range n, (v (i + 1) - v i) = v n) ∧ ((∀ i, v i ≤ v (i + 1)) → 0 ≤ ∑ i ∈ Finset.range n, (v (i + 1) - v i))) := by
  intro v n
  have H := Finset.sum_range_sub v n
  refine ⟨H, ?_, fun h => by rw [H, h, sub_zero], ?_⟩
  · rw [Finset.sum_sub_distrib] at H ⊢
    linarith
  · intro h
    exact Finset.sum_nonneg fun i _ => sub_nonneg.mpr (h i)
