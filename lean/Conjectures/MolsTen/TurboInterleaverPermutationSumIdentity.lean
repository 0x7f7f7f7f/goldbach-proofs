import Mathlib

theorem Conjectures.MolsTen.TurboInterleaverPermutationSumIdentity : ∀ (n : ℕ) (a b : Fin n → ℝ) (sigma : Fin n → Fin n), Function.Bijective sigma → ∑ i, a (sigma i) = ∑ i, a i ∧ ∑ i, (a (sigma i)) ^ 2 = ∑ i, (a i) ^ 2 ∧ ∑ i, a (sigma i) * b (sigma i) = ∑ i, a i * b i ∧ ∑ i, (a (sigma i) - b (sigma i)) ^ 2 = ∑ i, (a i - b i) ^ 2 := by
  intro n a b sigma hsigma
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact Fintype.sum_bijective sigma hsigma _ _ (fun i => rfl)
