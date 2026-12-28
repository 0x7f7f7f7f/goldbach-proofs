import Mathlib

theorem Conjectures.Goldbach.Gn57ReciprocityTournamentPairCertificate : (∀ (a b : ℕ), a < b → Even a → Even b → b - a = 176 → a + b = 704 → a % 33 = 0 → b % 55 = 0 → 230 < a → b < 470 → a < b ∧ Even a ∧ Even b ∧ b - a = 176 ∧ a + b = 704 ∧ a % 33 = 0 ∧ b % 55 = 0 ∧ 230 < a ∧ b < 470) := by
  intro a b h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
