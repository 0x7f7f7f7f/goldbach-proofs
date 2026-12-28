import Mathlib

theorem Conjectures.Goldbach.Gn57PellFundamentalTraceMeetingCertificate : (∀ (a b : ℕ), a < b → Even a → Even b → b - a = 128 → a + b = 520 → a % 28 = 0 → b % 36 = 0 → 150 < a → b < 380 → a < b ∧ Even a ∧ Even b ∧ b - a = 128 ∧ a + b = 520 ∧ a % 28 = 0 ∧ b % 36 = 0 ∧ 150 < a ∧ b < 380) := by
  intro a b h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
