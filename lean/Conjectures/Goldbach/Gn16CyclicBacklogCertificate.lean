import Mathlib

theorem Conjectures.Goldbach.Gn16CyclicBacklogCertificate : (∀ (a b c : ℕ), a < b → b < c → c - a = 28 → Nat.Prime a → Nat.Prime c → Odd b → a + b + c = 351 → b % 9 = 0 → a % 8 = 7 → a < b ∧ b < c ∧ c - a = 28 ∧ Nat.Prime a ∧ Nat.Prime c ∧ Odd b ∧ a + b + c = 351 ∧ b % 9 = 0 ∧ a % 8 = 7) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
