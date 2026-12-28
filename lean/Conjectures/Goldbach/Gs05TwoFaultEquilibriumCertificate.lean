import Mathlib

theorem Conjectures.Goldbach.Gs05TwoFaultEquilibriumCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 132 → a + b + c = 957 → b % 13 = 12 → c % 31 = 17 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 132 ∧ a + b + c = 957 ∧ b % 13 = 12 ∧ c % 31 = 17) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
