import Mathlib

theorem Conjectures.Goldbach.GmcPrivateCoordinateCertificate : (∀ (a b : ℕ), Nat.Prime a → Nat.Prime b → a < b → b - a = 82 → a + b = 696 → a % 13 = 8 → b % 37 = 19 → 280 < a → b < 410 → Nat.Prime a ∧ Nat.Prime b ∧ a < b ∧ b - a = 82 ∧ a + b = 696 ∧ a % 13 = 8 ∧ b % 37 = 19 ∧ 280 < a ∧ b < 410) := by
  intro a b h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
