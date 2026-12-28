import Mathlib

theorem Conjectures.Goldbach.RoughSevenShortPrefixCertificate : (∀ (a b : ℕ), Nat.Prime a → Nat.Prime b → a < b → b - a = 96 → a + b = 1870 → a % 29 = 17 → b % 41 = 40 → 850 < a → b < 1020 → Nat.Prime a ∧ Nat.Prime b ∧ a < b ∧ b - a = 96 ∧ a + b = 1870 ∧ a % 29 = 17 ∧ b % 41 = 40 ∧ 850 < a ∧ b < 1020) := by
  intro a b h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
