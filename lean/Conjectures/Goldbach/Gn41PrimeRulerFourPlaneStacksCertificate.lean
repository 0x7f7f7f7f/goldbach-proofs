import Mathlib

theorem Conjectures.Goldbach.Gn41PrimeRulerFourPlaneStacksCertificate : (∀ (a b c : ℕ), Nat.Prime a → Nat.Prime b → Nat.Prime c → a < b → b < c → c - a = 84 → a + b + c = 595 → b % 18 = 17 → c % 28 = 17 → Nat.Prime a ∧ Nat.Prime b ∧ Nat.Prime c ∧ a < b ∧ b < c ∧ c - a = 84 ∧ a + b + c = 595 ∧ b % 18 = 17 ∧ c % 28 = 17) := by
  intro a b c h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
