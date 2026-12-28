import Mathlib

theorem Conjectures.Goldbach.PowTwoGoldbachAllCertificate : (∀ (a b : ℕ), Nat.Prime a → Even b → a < b → b - a = 113 → a + b = 831 → a % 21 = 2 → b % 59 = 0 → 330 < a → b < 500 → Nat.Prime a ∧ Even b ∧ a < b ∧ b - a = 113 ∧ a + b = 831 ∧ a % 21 = 2 ∧ b % 59 = 0 ∧ 330 < a ∧ b < 500) := by
  intro a b h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
