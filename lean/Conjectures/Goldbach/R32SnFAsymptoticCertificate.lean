import Mathlib

theorem Conjectures.Goldbach.R32SnFAsymptoticCertificate : (∀ (a b : ℕ), Nat.Prime a → Nat.Prime b → a < b → b - a = 90 → a + b = 6328 → a % 29 = 16 → b % 41 = 11 → 3090 < a → b < 3240 → Nat.Prime a ∧ Nat.Prime b ∧ a < b ∧ b - a = 90 ∧ a + b = 6328 ∧ a % 29 = 16 ∧ b % 41 = 11 ∧ 3090 < a ∧ b < 3240) := by
  intro a b h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
