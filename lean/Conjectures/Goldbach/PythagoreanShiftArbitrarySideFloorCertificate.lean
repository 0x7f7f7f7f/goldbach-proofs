import Mathlib

theorem Conjectures.Goldbach.PythagoreanShiftArbitrarySideFloorCertificate : (∀ (a b c : ℕ), 3 ≤ a → a < b → b < c → a ^ 2 + b ^ 2 = c ^ 2 → Nat.Prime c → Odd a → Even b → c % 4 = 1 → b - a = 7 → 3 ≤ a ∧ a < b ∧ b < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ Nat.Prime c ∧ Odd a ∧ Even b ∧ c % 4 = 1 ∧ b - a = 7) := by
  intro a b c hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8
  exact ⟨hyp0,hyp1,hyp2,hyp3,hyp4,hyp5,hyp6,hyp7,hyp8⟩
