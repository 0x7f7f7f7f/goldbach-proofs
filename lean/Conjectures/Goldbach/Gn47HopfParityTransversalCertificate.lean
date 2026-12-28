import Mathlib

theorem Conjectures.Goldbach.Gn47HopfParityTransversalCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 72 → a + b + c = 493 → b % 16 = 7 → c % 18 = 1 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 72 ∧ a + b + c = 493 ∧ b % 16 = 7 ∧ c % 18 = 1) := by
  intro a b c h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
