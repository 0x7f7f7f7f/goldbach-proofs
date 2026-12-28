import Mathlib

theorem Conjectures.Goldbach.Gn08BinomialBalancedSplitCertificate : (∀ (p q : ℕ), Nat.Prime p → Nat.Prime q → q = p + 12 → 220 ≤ p → q ≤ 239 → Odd p → p % 8 = 3 → q % 9 = 5 → p + q = 466 → Nat.Prime p ∧ Nat.Prime q ∧ q = p + 12 ∧ 220 ≤ p ∧ q ≤ 239 ∧ Odd p ∧ p % 8 = 3 ∧ q % 9 = 5 ∧ p + q = 466) := by
  intro p q h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
