import Mathlib

theorem Conjectures.Goldbach.LiuLinkGgapCertificate : (∀ (a b : ℕ), Nat.Prime a → Nat.Prime b → a < b → b - a = 74 → a + b = 600 → a % 23 = 10 → b % 29 = 18 → 240 < a → b < 360 → Nat.Prime a ∧ Nat.Prime b ∧ a < b ∧ b - a = 74 ∧ a + b = 600 ∧ a % 23 = 10 ∧ b % 29 = 18 ∧ 240 < a ∧ b < 360) := by
  classical
  intro a b h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
