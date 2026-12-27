import Mathlib

theorem Conjectures.MolsTen.HungarianAssignmentDualCertificate : ∀ (n : ℕ) (c : Fin n → Fin n → ℝ) (u v : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), (∀ i j, u i + v j ≤ c i j) → ∑ i, u i + ∑ i, v i ≤ ∑ i, c i (σ i) ∧ ((∀ i, c i (σ i) = u i + v (σ i)) → ∑ i, c i (σ i) = ∑ i, u i + ∑ i, v i) ∧ (∀ i, u i + v (σ i) ≤ c i (σ i)) := by
  intro n c u v σ hdual
  have hsumv : ∑ i, v (σ i) = ∑ i, v i := Equiv.sum_comp σ v
  refine ⟨?_, fun heq => ?_, fun i => hdual i (σ i)⟩
  · have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hdual i (σ i))
    rw [Finset.sum_add_distrib, hsumv] at h
    exact h
  · rw [Finset.sum_congr rfl (fun i _ => heq i), Finset.sum_add_distrib, hsumv]
