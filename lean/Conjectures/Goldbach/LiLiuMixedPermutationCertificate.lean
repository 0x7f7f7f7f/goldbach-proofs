import Mathlib

theorem Conjectures.Goldbach.LiLiuMixedPermutationCertificate : (∀ (a b : ℕ), Nat.Prime a → Nat.Prime b → a < b → b - a = 96 → a + b = 1018 → a % 23 = 1 → b % 37 = 2 → 430 < a → b < 590 → Nat.Prime a ∧ Nat.Prime b ∧ a < b ∧ b - a = 96 ∧ a + b = 1018 ∧ a % 23 = 1 ∧ b % 37 = 2 ∧ 430 < a ∧ b < 590) := by
  intro a b h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
