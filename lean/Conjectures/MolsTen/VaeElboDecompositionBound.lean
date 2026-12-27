import Mathlib

theorem Conjectures.MolsTen.VaeElboDecompositionBound : ∀ (n : ℕ) (recon kl : Fin n → ℝ) (M : ℝ), (∀ i, 0 ≤ kl i) → (∀ i, recon i ≤ M) → ∑ i, (recon i - kl i) = (∑ i, recon i) - ∑ i, kl i ∧ ∑ i, (recon i - kl i) ≤ ∑ i, recon i ∧ ∑ i, (recon i - kl i) ≤ n * M ∧ 0 ≤ ∑ i, kl i := by
  intro n recon kl M hkl hrecon
  have hklsum : 0 ≤ ∑ i, kl i :=
    Finset.sum_nonneg (fun i _ => hkl i)
  refine ⟨by rw [Finset.sum_sub_distrib], ?_, ?_, hklsum⟩
  · rw [Finset.sum_sub_distrib]
    linarith
  · calc ∑ i, (recon i - kl i) ≤ ∑ i, recon i := by
          apply Finset.sum_le_sum
          intro i _
          linarith [hkl i]
      _ ≤ ∑ _i : Fin n, M := Finset.sum_le_sum (fun i _ => hrecon i)
      _ = n * M := by simp
