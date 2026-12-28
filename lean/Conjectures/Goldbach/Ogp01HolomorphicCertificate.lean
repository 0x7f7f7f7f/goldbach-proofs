import Mathlib

theorem Conjectures.Goldbach.Ogp01HolomorphicCertificate : (∀ (p q : ℕ), Nat.Prime p → Nat.Prime q → q = p + 14 → 110 ≤ p → q ≤ 127 → Odd q → p % 6 = 5 → q % 9 = 1 → p + q = 240 → Nat.Prime p ∧ Nat.Prime q ∧ q = p + 14 ∧ 110 ≤ p ∧ q ≤ 127 ∧ Odd q ∧ p % 6 = 5 ∧ q % 9 = 1 ∧ p + q = 240) := by
  intro p q h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
