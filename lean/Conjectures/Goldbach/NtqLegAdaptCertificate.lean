import Mathlib

theorem Conjectures.Goldbach.NtqLegAdaptCertificate : (∀ (p q : ℕ), Nat.Prime p → Nat.Prime q → q = p + 18 → 140 ≤ p → q ≤ 167 → Odd p → p % 8 = 5 → q % 9 = 5 → p + q = 316 → Nat.Prime p ∧ Nat.Prime q ∧ q = p + 18 ∧ 140 ≤ p ∧ q ≤ 167 ∧ Odd p ∧ p % 8 = 5 ∧ q % 9 = 5 ∧ p + q = 316) := by
  intro p q h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
