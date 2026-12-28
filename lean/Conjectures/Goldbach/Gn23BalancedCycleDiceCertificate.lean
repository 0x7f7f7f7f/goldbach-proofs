import Mathlib

theorem Conjectures.Goldbach.Gn23BalancedCycleDiceCertificate : (∀ (a b c : ℕ), a + b = 196 → b + c = 232 → a + c = 214 → a < b → b < c → c - a = 36 → Odd a → b % 9 = 8 → a + b + c = 321 → a + b = 196 ∧ b + c = 232 ∧ a + c = 214 ∧ a < b ∧ b < c ∧ c - a = 36 ∧ Odd a ∧ b % 9 = 8 ∧ a + b + c = 321) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
