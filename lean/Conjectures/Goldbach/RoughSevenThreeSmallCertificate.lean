import Mathlib

theorem Conjectures.Goldbach.RoughSevenThreeSmallCertificate : (∀ (a b : ℕ), Nat.Prime a → Nat.Prime b → a < b → b - a = 90 → a + b = 1972 → a % 29 = 13 → b % 41 = 6 → 910 < a → b < 1060 → Nat.Prime a ∧ Nat.Prime b ∧ a < b ∧ b - a = 90 ∧ a + b = 1972 ∧ a % 29 = 13 ∧ b % 41 = 6 ∧ 910 < a ∧ b < 1060) := by
  intro a b h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
