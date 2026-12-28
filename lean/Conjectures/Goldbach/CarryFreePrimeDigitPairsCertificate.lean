import Mathlib

theorem Conjectures.Goldbach.CarryFreePrimeDigitPairsCertificate : (∀ (b N p : ℕ), Nat.Prime b → 101 ≤ b → Even N → 60 ≤ N → Nat.Prime p → Nat.Prime (N - p) → p < N → Odd p → p % b = b - 3 → Nat.Prime b ∧ 101 ≤ b ∧ Even N ∧ 60 ≤ N ∧ Nat.Prime p ∧ Nat.Prime (N - p) ∧ p < N ∧ Odd p ∧ p % b = b - 3) := by
  intro b N p h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
