import Mathlib

theorem Conjectures.Goldbach.Gn50PrimeGapDoubleLaneCertificate : (∀ (a b c d : ℕ), a < b → b < c → c < d → b - a = 45 → c - b = 45 → d - c = 45 → a + b + c + d = 990 → Even a → d % 35 = 0 → a < b ∧ b < c ∧ c < d ∧ b - a = 45 ∧ c - b = 45 ∧ d - c = 45 ∧ a + b + c + d = 990 ∧ Even a ∧ d % 35 = 0) := by
  intro a b c d h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
