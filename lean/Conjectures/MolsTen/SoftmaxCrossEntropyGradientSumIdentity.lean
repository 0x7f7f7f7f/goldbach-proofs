import Mathlib

theorem Conjectures.MolsTen.SoftmaxCrossEntropyGradientSumIdentity : (∀ (n m : ℕ) (p t : Fin n → Fin m → ℝ), (∀ i, ∑ j, p i j = 1) → (∀ i, ∑ j, t i j = 1) → (∀ i j, t i j ^ 2 = t i j) → (∀ i, ∑ j, (p i j - t i j) = 0) ∧ ∑ i, ∑ j, (p i j - t i j) = 0 ∧ ∑ j, ∑ i, (p i j - t i j) = 0 ∧ ∑ i, ∑ j, (p i j - t i j) ^ 2 = (∑ i, ∑ j, p i j ^ 2) - 2 * (∑ i, ∑ j, p i j * t i j) + n ∧ ∑ i, ∑ j, p i j = n) := by
  intro n m p t hp ht hs
  have row (i : Fin n) : ∑ j, (p i j - t i j) = 0 := by
    rw [Finset.sum_sub_distrib, hp, ht, sub_self]
  have total : ∑ i, ∑ j, (p i j - t i j) = 0 := by simp [row]
  refine ⟨row, total, ?_, ?_, ?_⟩
  · rw [Finset.sum_comm]
    exact total
  · simp only [sub_sq, hs, mul_assoc, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ht]
    simp
  · simp [hp]
