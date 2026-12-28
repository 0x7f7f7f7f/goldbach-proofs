import Mathlib

theorem Conjectures.Goldbach.ChowlaMovingTripleApCertificate : (∀ (a b c : ℕ), a < b → b < c → Even b → c - a = 192 → a + b + c = 1008 → a % 40 = 0 → c % 72 = 0 → 220 < a → c < 460 → a < b ∧ b < c ∧ Even b ∧ c - a = 192 ∧ a + b + c = 1008 ∧ a % 40 = 0 ∧ c % 72 = 0 ∧ 220 < a ∧ c < 460) := by
  intros
  simp_all only [and_self]
