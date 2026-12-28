import Mathlib

theorem Conjectures.Goldbach.Gn07AntisymmetricIntegralCertificate : (∀ (a b c : ℕ), a < b → b < c → b - a = 14 → c - b = 10 → Nat.Prime a → Nat.Prime c → Odd b → a + b + c = 215 → a % 7 = 3 → a < b ∧ b < c ∧ b - a = 14 ∧ c - b = 10 ∧ Nat.Prime a ∧ Nat.Prime c ∧ Odd b ∧ a + b + c = 215 ∧ a % 7 = 3) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
