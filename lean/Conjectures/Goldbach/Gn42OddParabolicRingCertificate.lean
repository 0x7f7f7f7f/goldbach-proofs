import Mathlib

theorem Conjectures.Goldbach.Gn42OddParabolicRingCertificate : (∀ (a b c d : ℕ), a < b → b < c → c < d → a + d = 327 → a + c = 302 → d - a = 75 → Even a → Odd b → d % 3 = 0 → a < b ∧ b < c ∧ c < d ∧ a + d = 327 ∧ a + c = 302 ∧ d - a = 75 ∧ Even a ∧ Odd b ∧ d % 3 = 0) := by
  intro a b c d h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
