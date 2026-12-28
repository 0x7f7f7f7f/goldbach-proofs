import Mathlib

theorem Conjectures.Goldbach.Gn54PrimeCurvatureChainCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 90 → a + b + c = 635 → b % 19 = 2 → c % 30 = 17 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 90 ∧ a + b + c = 635 ∧ b % 19 = 2 ∧ c % 30 = 17) := by
  intro a b c h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
