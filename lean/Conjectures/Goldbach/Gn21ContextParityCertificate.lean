import Mathlib

theorem Conjectures.Goldbach.Gn21ContextParityCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 60 → a + b + c = 577 → b % 19 = 1 → c % 11 = 3 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 60 ∧ a + b + c = 577 ∧ b % 19 = 1 ∧ c % 11 = 3) := by
  intro a b c h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
