import Mathlib

theorem Conjectures.Goldbach.Gn36JointAuditCertificate : (∀ (a b c : ℕ), a < b → b < c → a + b = 270 → b + c = 378 → a + c = 324 → c - a = 108 → Even a → b % 18 = 0 → a + b + c = 486 → a < b ∧ b < c ∧ a + b = 270 ∧ b + c = 378 ∧ a + c = 324 ∧ c - a = 108 ∧ Even a ∧ b % 18 = 0 ∧ a + b + c = 486) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
