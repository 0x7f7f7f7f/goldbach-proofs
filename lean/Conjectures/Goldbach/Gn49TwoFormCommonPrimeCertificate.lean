import Mathlib

theorem Conjectures.Goldbach.Gn49TwoFormCommonPrimeCertificate : (∀ (a b : ℕ), Nat.Prime a → Nat.Prime b → a < b → b - a = 60 → a + b = 454 → a % 18 = 17 → b % 28 = 5 → 170 < a → b < 290 → Nat.Prime a ∧ Nat.Prime b ∧ a < b ∧ b - a = 60 ∧ a + b = 454 ∧ a % 18 = 17 ∧ b % 28 = 5 ∧ 170 < a ∧ b < 290) := by
  intro a b hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8
  exact ⟨hyp0,hyp1,hyp2,hyp3,hyp4,hyp5,hyp6,hyp7,hyp8⟩
