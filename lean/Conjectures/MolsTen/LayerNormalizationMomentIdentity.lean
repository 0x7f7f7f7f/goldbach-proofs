import Mathlib

theorem Conjectures.MolsTen.LayerNormalizationMomentIdentity : (∀ (n m : ℕ) (z : Fin n → Fin m → ℝ) (a b c : ℝ), (∀ i, ∑ j, z i j = 0) → (∀ i, ∑ j, z i j ^ 2 = m) → ∑ i, ∑ j, z i j = 0 ∧ ∑ j, ∑ i, z i j = 0 ∧ ∑ i, ∑ j, z i j ^ 2 = n * m ∧ ∑ i, ∑ j, (a * z i j + b) = n * m * b ∧ ∑ i, ∑ j, (z i j - c) ^ 2 = n * m + n * m * c ^ 2) := by
  intro n m z a b c hzero hsq
  have hsum : ∑ i, ∑ j, z i j = 0 := by simp [hzero]
  refine ⟨hsum, Finset.sum_comm.trans hsum, ?_, ?_, ?_⟩
  · simp [hsq]
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hzero, mul_assoc]
  · have e : ∀ i j, (z i j - c) ^ 2 = z i j ^ 2 - (2*c) * z i j + c ^ 2 := by
      intros
      ring
    simp [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hzero, hsq]
    ring
