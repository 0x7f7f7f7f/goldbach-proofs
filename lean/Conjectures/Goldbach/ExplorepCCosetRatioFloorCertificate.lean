import Mathlib

theorem Conjectures.Goldbach.ExplorepCCosetRatioFloorCertificate : (∀ (a b : ℕ), Nat.Prime a → Even b → a < b → b - a = 117 → a + b = 1199 → a % 23 = 12 → b % 53 = 22 → 510 < a → b < 690 → Nat.Prime a ∧ Even b ∧ a < b ∧ b - a = 117 ∧ a + b = 1199 ∧ a % 23 = 12 ∧ b % 53 = 22 ∧ 510 < a ∧ b < 690) := by
  classical
  intro a b h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
