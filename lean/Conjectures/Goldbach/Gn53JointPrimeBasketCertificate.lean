import Mathlib

theorem Conjectures.Goldbach.Gn53JointPrimeBasketCertificate : (∀ (a b c : ℕ), a < b → b < c → b - a = 54 → c - b = 54 → a + b + c = 648 → a % 18 = 0 → c % 27 = 0 → Even b → c < 280 → a < b ∧ b < c ∧ b - a = 54 ∧ c - b = 54 ∧ a + b + c = 648 ∧ a % 18 = 0 ∧ c % 27 = 0 ∧ Even b ∧ c < 280) := by
  intro a b c h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
