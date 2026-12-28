import Mathlib

theorem Conjectures.Goldbach.ChowlaMovingHigherOrdersCertificate : (∀ (a b : ℕ), Nat.Prime a → Nat.Prime b → a < b → b - a = 66 → a + b = 448 → a % 24 = 23 → b % 36 = 5 → 170 < a → b < 280 → Nat.Prime a ∧ Nat.Prime b ∧ a < b ∧ b - a = 66 ∧ a + b = 448 ∧ a % 24 = 23 ∧ b % 36 = 5 ∧ 170 < a ∧ b < 280) := by
  intro a b h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
