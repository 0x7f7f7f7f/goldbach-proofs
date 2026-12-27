import Mathlib

theorem Conjectures.MolsTen.CrossValidationFoldPartitionIdentity : ∀ (n k : ℕ) (A : Fin n → Fin k → ℝ) (loss : Fin n → ℝ) (M : ℝ), (∀ i t, 0 ≤ A i t) → (∀ i, ∑ t, A i t = 1) → (∀ i, 0 ≤ loss i) → (∀ i, loss i ≤ M) → ∑ i, ∑ t, A i t = n ∧ ∑ t, ∑ i, A i t = n ∧ ∑ i, ∑ t, A i t * loss i = ∑ i, loss i ∧ ∑ t, ∑ i, A i t * loss i = ∑ i, loss i ∧ 0 ≤ ∑ t, ∑ i, A i t * loss i ∧ ∑ t, ∑ i, A i t * loss i ≤ n * M := by
  intro n k A loss M hA hrow hloss0 hlossM
  have htot : ∑ i, ∑ t, A i t = n := by
    calc ∑ i, ∑ t, A i t = ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_congr rfl (fun i _ => hrow i)
      _ = n := by simp
  have hloss : ∑ i, ∑ t, A i t * loss i = ∑ i, loss i :=
    Finset.sum_congr rfl (fun i _ => by rw [← Finset.sum_mul, hrow i, one_mul])
  have hlossT : ∑ t, ∑ i, A i t * loss i = ∑ i, loss i := by
    calc ∑ t, ∑ i, A i t * loss i = ∑ i, ∑ t, A i t * loss i :=
          Finset.sum_comm
      _ = ∑ i, loss i := hloss
  refine ⟨htot, ?_, hloss, hlossT, ?_, ?_⟩
  · calc ∑ t, ∑ i, A i t = ∑ i, ∑ t, A i t := Finset.sum_comm
      _ = n := htot
  · rw [hlossT]
    exact Finset.sum_nonneg (fun i _ => hloss0 i)
  · rw [hlossT]
    calc ∑ i, loss i ≤ ∑ _i : Fin n, M :=
          Finset.sum_le_sum (fun i _ => hlossM i)
      _ = n * M := by simp
