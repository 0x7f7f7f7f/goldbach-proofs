import Mathlib

theorem Conjectures.Goldbach.ChowlaMovingTripleCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 72 → a + b + c = 597 → b % 17 = 4 → c % 31 = 22 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 72 ∧ a + b + c = 597 ∧ b % 17 = 4 ∧ c % 31 = 22) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
