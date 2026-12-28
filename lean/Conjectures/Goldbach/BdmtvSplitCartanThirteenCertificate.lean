import Mathlib

theorem Conjectures.Goldbach.BdmtvSplitCartanThirteenCertificate : (∀ (a b : ℕ), Nat.Prime a → Nat.Prime b → a < b → b - a = 48 → a + b = 494 → a % 29 = 20 → b % 37 = 12 → 200 < a → b < 300 → Nat.Prime a ∧ Nat.Prime b ∧ a < b ∧ b - a = 48 ∧ a + b = 494 ∧ a % 29 = 20 ∧ b % 37 = 12 ∧ 200 < a ∧ b < 300) := by
  intro a b h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
