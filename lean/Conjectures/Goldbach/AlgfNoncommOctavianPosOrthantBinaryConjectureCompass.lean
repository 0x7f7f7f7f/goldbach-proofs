import Mathlib

theorem Conjectures.Goldbach.AlgfNoncommOctavianPosOrthantBinaryConjectureCompass : (∀ (f g : ℕ), g % 83 = 60 → Nat.Prime g → f * 1 = f → Nat.Prime f → (14 * f + 9 * g) % 71 = 58 → 37 * f - 21 * g = 394480 → g - f = 96 → g - f = 96 ∧ f * 1 = f ∧ Nat.Prime g ∧ g % 83 = 60 ∧ Nat.Prime f ∧ (14 * f + 9 * g) % 71 = 58 ∧ 37 * f - 21 * g = 394480) := by
  intro f g h0 h1 h2 h3 h4 h5 h6
  exact ⟨h6, h2, h1, h0, h3, h4, h5⟩
