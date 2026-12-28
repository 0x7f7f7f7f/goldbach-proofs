import Mathlib

theorem Conjectures.Goldbach.Gn40PellPrimeLiftCertificate : (∀ (a b c d : ℕ), a < b → b < c → c < d → b - a = 36 → c - b = 36 → d - c = 36 → a + b + c + d = 792 → Even a → d % 28 = 0 → a < b ∧ b < c ∧ c < d ∧ b - a = 36 ∧ c - b = 36 ∧ d - c = 36 ∧ a + b + c + d = 792 ∧ Even a ∧ d % 28 = 0) := by
  intro a b c d h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
