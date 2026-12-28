import Mathlib

theorem Conjectures.Goldbach.OaildTwinLossCertificate : (∀ (a b : ℕ), Nat.Prime a → Nat.Prime b → a < b → b - a = 60 → a + b = 506 → a % 20 = 3 → b % 30 = 13 → 200 < a → b < 310 → Nat.Prime a ∧ Nat.Prime b ∧ a < b ∧ b - a = 60 ∧ a + b = 506 ∧ a % 20 = 3 ∧ b % 30 = 13 ∧ 200 < a ∧ b < 310) := by
  intro a b h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
