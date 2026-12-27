import Mathlib

theorem Conjectures.MolsTen.CarbonBudgetCumulativeCertificate : ∀ (n : ℕ) (e : ℕ → ℝ) (B : ℝ), (∀ i, 0 ≤ e i) → ∑ i ∈ Finset.range n, e i ≤ B → (∀ k, k ≤ n → ∑ i ∈ Finset.range k, e i ≤ B) ∧ 0 ≤ B - ∑ i ∈ Finset.range n, e i ∧ (∀ k m : ℕ, ∑ i ∈ Finset.range (k + m), e i = ∑ i ∈ Finset.range k, e i + ∑ i ∈ Finset.range m, e (k + i)) := by
  intro n e B he hB
  refine ⟨fun k hk => ?_, by linarith, fun k m => Finset.sum_range_add e k m⟩
  calc ∑ i ∈ Finset.range k, e i
      ≤ ∑ i ∈ Finset.range n, e i :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hk))
          (fun i _ _ => he i)
    _ ≤ B := hB
