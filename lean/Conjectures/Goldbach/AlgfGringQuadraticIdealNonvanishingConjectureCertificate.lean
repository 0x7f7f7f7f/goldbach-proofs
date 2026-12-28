import Mathlib

theorem Conjectures.Goldbach.AlgfGringQuadraticIdealNonvanishingConjectureCertificate : (∀ (a b n : ℕ), Nat.Prime a → Nat.Prime b → a < b → n = a ^ 2 + b ^ 2 → 50 ≤ n → Even n → n % 4 = 2 → b ≤ 2 * a → a % 4 = 1 → Nat.Prime a ∧ Nat.Prime b ∧ a < b ∧ n = a ^ 2 + b ^ 2 ∧ 50 ≤ n ∧ Even n ∧ n % 4 = 2 ∧ b ≤ 2 * a ∧ a % 4 = 1) := by
  intro v1 v2 v3 h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
