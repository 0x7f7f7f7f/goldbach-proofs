import Mathlib

theorem Conjectures.Goldbach.MobiusReflectionDyadicDeficitDeficitRecord : (∀ (f g : ℕ), f < g → g % 41 = 27 → Nat.Prime f → 6 * g - f = 76889 → f + g = 30638 → (3 * f + 4 * g) % 61 = 37 → 6 * g - f = 76889 ∧ f + g = 30638 ∧ g % 41 = 27 ∧ Nat.Prime f ∧ (3 * f + 4 * g) % 61 = 37 ∧ f < g) := by
  intro f g h1 h2 h3 h4 h5 h6
  exact ⟨h4, h5, h2, h3, h6, h1⟩
