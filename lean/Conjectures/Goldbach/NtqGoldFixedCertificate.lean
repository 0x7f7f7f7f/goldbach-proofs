import Mathlib

theorem Conjectures.Goldbach.NtqGoldFixedCertificate : (∀ (p q : ℕ), Nat.Prime p → Nat.Prime q → q = p + 18 → 100 ≤ p → q ≤ 127 → Odd q → p % 7 = 4 → q % 9 = 1 → p + q = 236 → Nat.Prime p ∧ Nat.Prime q ∧ q = p + 18 ∧ 100 ≤ p ∧ q ≤ 127 ∧ Odd q ∧ p % 7 = 4 ∧ q % 9 = 1 ∧ p + q = 236) := by
  intro p q h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
