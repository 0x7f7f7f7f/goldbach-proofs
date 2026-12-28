import Mathlib

theorem Conjectures.Goldbach.Gn13AdversarialBitPrefixCertificate : (∀ (a b c d : ℕ), a < b → b < c → c < d → a + d = 327 → a + c = 299 → d - a = 85 → Odd a → Even c → b % 13 = 6 → a < b ∧ b < c ∧ c < d ∧ a + d = 327 ∧ a + c = 299 ∧ d - a = 85 ∧ Odd a ∧ Even c ∧ b % 13 = 6) := by
  intro a b c d h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
