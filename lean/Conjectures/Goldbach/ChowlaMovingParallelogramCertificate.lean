import Mathlib

theorem Conjectures.Goldbach.ChowlaMovingParallelogramCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 84 → a + b + c = 641 → b % 19 = 2 → c % 29 = 25 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 84 ∧ a + b + c = 641 ∧ b % 19 = 2 ∧ c % 29 = 25) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
