import Mathlib

theorem Conjectures.Goldbach.Hpc18aPrimitiveCellCertificate : (∀ (a b : ℕ), Nat.Prime a → Nat.Prime b → a < b → b - a = 90 → a + b = 7124 → a % 29 = 8 → b % 41 = 40 → 3490 < a → b < 3640 → Nat.Prime a ∧ Nat.Prime b ∧ a < b ∧ b - a = 90 ∧ a + b = 7124 ∧ a % 29 = 8 ∧ b % 41 = 40 ∧ 3490 < a ∧ b < 3640) := by
  intro a b h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
