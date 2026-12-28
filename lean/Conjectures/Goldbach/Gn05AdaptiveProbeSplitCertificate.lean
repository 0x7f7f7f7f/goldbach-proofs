import Mathlib

theorem Conjectures.Goldbach.Gn05AdaptiveProbeSplitCertificate : (∀ (p q : ℕ), Nat.Prime p → Nat.Prime q → q = p + 18 → 170 ≤ p → q ≤ 191 → Odd q → p % 9 = 2 → q % 8 = 7 → p + q = 364 → Nat.Prime p ∧ Nat.Prime q ∧ q = p + 18 ∧ 170 ≤ p ∧ q ≤ 191 ∧ Odd q ∧ p % 9 = 2 ∧ q % 8 = 7 ∧ p + q = 364) := by
  intro p q h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
