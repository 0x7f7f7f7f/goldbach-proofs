import Mathlib

theorem Conjectures.Goldbach.RoughMixedLongLcmErrorCertificate : (∀ (a b : ℕ), Nat.Prime a → Even b → a < b → b - a = 111 → a + b = 745 → a % 19 = 13 → b % 61 = 1 → 290 < a → b < 460 → Nat.Prime a ∧ Even b ∧ a < b ∧ b - a = 111 ∧ a + b = 745 ∧ a % 19 = 13 ∧ b % 61 = 1 ∧ 290 < a ∧ b < 460) := by
  intro a b hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8
  exact ⟨hyp0,hyp1,hyp2,hyp3,hyp4,hyp5,hyp6,hyp7,hyp8⟩
