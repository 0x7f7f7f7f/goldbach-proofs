import Mathlib

theorem Conjectures.Goldbach.FixedPrimeSquareRootMicroarcCancellationArcNote : (∀ (f g : ℕ), f + g = 36774 → g % 43 = 29 → Nat.Prime f → 7 * g - 4 * f = 55667 → f < g → (8 * f + 5 * g) % 61 = 17 → (8 * f + 5 * g) % 61 = 17 ∧ Nat.Prime f ∧ 7 * g - 4 * f = 55667 ∧ f + g = 36774 ∧ g % 43 = 29 ∧ f < g) := by
  classical
  intro f g h0 h1 h2 h3 h4 h5
  exact ⟨h5, h2, h3, h0, h1, h4⟩
