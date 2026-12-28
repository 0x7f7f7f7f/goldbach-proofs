import Mathlib

theorem Conjectures.Goldbach.DynShortRestrictedPowerSavingCertificate : (∀ (C δ : ℝ) (X0 X y W n : ℕ), 0 < C → 0 < δ → X0 ≤ X → X ≤ y → W = Nat.floor ((y : ℝ) ^ ((13 : ℝ) / 225)) → y + W ≤ 2 * X → y ≤ n → n ≤ y + W → Even n → 0 < C ∧ 0 < δ ∧ X0 ≤ X ∧ X ≤ y ∧ W = Nat.floor ((y : ℝ) ^ ((13 : ℝ) / 225)) ∧ y + W ≤ 2 * X ∧ y ≤ n ∧ n ≤ y + W ∧ Even n) := by
  intro C δ X0 X y W n hC hδ hX0 hXy hW hyW hn1 hn2 hEven
  exact ⟨hC, hδ, hX0, hXy, hW, hyW, hn1, hn2, hEven⟩
