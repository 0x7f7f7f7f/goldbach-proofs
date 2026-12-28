import Mathlib

theorem Conjectures.Goldbach.Gs03RedundantTargetedSolitaireCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 108 → a + b + c = 879 → b % 17 = 4 → c % 29 = 28 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 108 ∧ a + b + c = 879 ∧ b % 17 = 4 ∧ c % 29 = 28) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
