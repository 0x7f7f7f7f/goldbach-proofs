import Mathlib

theorem Conjectures.Goldbach.Gn54JosephusLastTwoCertificate : (∀ (a b c d : ℕ), a < b → b < c → c < d → b - a = 39 → c - b = 39 → d - c = 39 → a + b + c + d = 858 → Even a → d % 21 = 0 → a < b ∧ b < c ∧ c < d ∧ b - a = 39 ∧ c - b = 39 ∧ d - c = 39 ∧ a + b + c + d = 858 ∧ Even a ∧ d % 21 = 0) := by
  intro a b c d h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
