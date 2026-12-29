import Mathlib

theorem Conjectures.Goldbach.AlgfGringQuadraticIdealNonvanishingConjectureGlacier : (∀ (a b : ℕ), (b - a = 132 ∧ b % 199 = 80 ∧ 87 * a - 65 * b = 633842 ∧ Nat.Prime a ∧ (33 * a + 26 * b) % 127 = 107 ∧ [a].length = 1 ∧ Nat.Prime b) → ([a].length = 1 ∧ Nat.Prime b) ∧ (Nat.Prime a ∧ b - a = 132 ∧ (33 * a + 26 * b) % 127 = 107 ∧ 87 * a - 65 * b = 633842 ∧ b % 199 = 80)) := by
  intro a b
  tauto
