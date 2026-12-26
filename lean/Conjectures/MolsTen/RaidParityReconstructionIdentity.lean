import Mathlib

theorem Conjectures.MolsTen.RaidParityReconstructionIdentity : ∀ (n : ℕ) (x : Fin n → ℝ) (j : Fin n), (∑ i, x i) - ∑ i ∈ Finset.univ.erase j, x i = x j ∧ x j + ∑ i ∈ Finset.univ.erase j, x i = ∑ i, x i ∧ (∑ i, x i) + (∑ i, x i) = 2 * ∑ i, x i := by
  intro n x j
  have h := Finset.sum_erase_add Finset.univ x (Finset.mem_univ j)
  refine ⟨by linarith [h], by linarith [h], by ring⟩
