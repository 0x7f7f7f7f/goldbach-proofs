import Mathlib

theorem Conjectures.Goldbach.Gn53RecursivePrimeSolderCertificate : (∀ (a b c : ℕ), a < b → b < c → Even b → c - a = 126 → a + b + c = 798 → a % 35 = 0 → c % 48 = 0 → 180 < a → c < 380 → a < b ∧ b < c ∧ Even b ∧ c - a = 126 ∧ a + b + c = 798 ∧ a % 35 = 0 ∧ c % 48 = 0 ∧ 180 < a ∧ c < 380) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
