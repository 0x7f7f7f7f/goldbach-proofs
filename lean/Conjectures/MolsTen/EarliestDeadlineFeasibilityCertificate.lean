import Mathlib

theorem Conjectures.MolsTen.EarliestDeadlineFeasibilityCertificate : ∀ (n : ℕ) (p : Fin n → ℝ) (D : ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i ≤ D → (∀ s : Finset (Fin n), ∑ i ∈ s, p i ≤ D) ∧ (∀ i, p i ≤ D) ∧ 0 ≤ D - ∑ i, p i := by
  intro n p D hp hD
  refine ⟨fun s => le_trans ?_ hD, fun i => le_trans ?_ hD, by linarith⟩
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      fun i _ _ => hp i
  · exact Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ i)
