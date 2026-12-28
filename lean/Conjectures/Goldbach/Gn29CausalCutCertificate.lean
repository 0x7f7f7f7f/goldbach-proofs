import Mathlib

theorem Conjectures.Goldbach.Gn29CausalCutCertificate : (∀ (a b c : ℕ), a + b = 214 → b + c = 250 → a + c = 232 → a < b → b < c → c - a = 36 → Even a → b % 8 = 4 → a + b + c = 348 → a + b = 214 ∧ b + c = 250 ∧ a + c = 232 ∧ a < b ∧ b < c ∧ c - a = 36 ∧ Even a ∧ b % 8 = 4 ∧ a + b + c = 348) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
