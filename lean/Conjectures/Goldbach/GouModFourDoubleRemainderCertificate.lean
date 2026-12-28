import Mathlib

theorem Conjectures.Goldbach.GouModFourDoubleRemainderCertificate : (∀ (a b : ℕ), Nat.Prime a → Nat.Prime b → a < b → b - a = 60 → a + b = 482 → a % 18 = 13 → b % 28 = 19 → 190 < a → b < 290 → Nat.Prime a ∧ Nat.Prime b ∧ a < b ∧ b - a = 60 ∧ a + b = 482 ∧ a % 18 = 13 ∧ b % 28 = 19 ∧ 190 < a ∧ b < 290) := by
  intro a b h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
