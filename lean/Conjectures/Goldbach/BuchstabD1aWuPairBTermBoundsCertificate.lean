import Mathlib

theorem Conjectures.Goldbach.BuchstabD1aWuPairBTermBoundsCertificate : (∀ (a b : ℕ), Nat.Prime a → Nat.Prime b → a < b → b - a = 90 → a + b = 5096 → a % 29 = 9 → b % 41 = 10 → 2470 < a → b < 2630 → Nat.Prime a ∧ Nat.Prime b ∧ a < b ∧ b - a = 90 ∧ a + b = 5096 ∧ a % 29 = 9 ∧ b % 41 = 10 ∧ 2470 < a ∧ b < 2630) := by
  intro a b h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
