import Mathlib

theorem Conjectures.Goldbach.OaildGoldLossCertificate : (∀ (a b c : ℕ), a < b → b < c → b - a = 6 → c - b = 4 → Nat.Prime a → Nat.Prime c → Odd b → a + b + c = 127 → a % 8 = 5 → a < b ∧ b < c ∧ b - a = 6 ∧ c - b = 4 ∧ Nat.Prime a ∧ Nat.Prime c ∧ Odd b ∧ a + b + c = 127 ∧ a % 8 = 5) := by
  intro a b c hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8
  exact ⟨hyp0,hyp1,hyp2,hyp3,hyp4,hyp5,hyp6,hyp7,hyp8⟩
