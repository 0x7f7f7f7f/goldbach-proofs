import Mathlib

theorem Conjectures.MolsTen.FftButterflyEnergyIdentity : (∀ (n : ℕ) (a b : Fin n → ℝ), ∑ i, ((a i + b i) ^ 2 + (a i - b i) ^ 2) = 2 * ((∑ i, a i ^ 2) + ∑ i, b i ^ 2) ∧ ∑ i, (a i + b i) * (a i - b i) = (∑ i, a i ^ 2) - ∑ i, b i ^ 2 ∧ ∑ i, (a i + b i) = (∑ i, a i) + ∑ i, b i ∧ ∑ i, ((a i + b i) ^ 2 - (a i - b i) ^ 2) = 4 * ∑ i, a i * b i ∧ ∑ i, ((a i + b i) - (a i - b i)) = 2 * ∑ i, b i) := by
  intro n a b
  refine ⟨?_, ?_, Finset.sum_add_distrib, ?_, ?_⟩
  · rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
