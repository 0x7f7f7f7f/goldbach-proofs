import Mathlib

theorem Conjectures.Goldbach.GapSixPairPrimeMinorFourthCertificate : (∀ (X p : ℕ), 30 ≤ X → X < p → p ≤ 2 * X → 40 ≤ p → p < 50 → Nat.Prime p → Nat.Prime (p + 6) → Odd p → p % 4 = 1 → 30 ≤ X ∧ X < p ∧ p ≤ 2 * X ∧ 40 ≤ p ∧ p < 50 ∧ Nat.Prime p ∧ Nat.Prime (p + 6) ∧ Odd p ∧ p % 4 = 1) := by
  intro X p h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
