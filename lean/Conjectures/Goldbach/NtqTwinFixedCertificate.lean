import Mathlib

theorem Conjectures.Goldbach.NtqTwinFixedCertificate : (∀ (p q : ℕ), Nat.Prime p → Nat.Prime q → q = p + 2 → 130 ≤ p → q ≤ 139 → Odd p → p % 8 = 1 → q % 7 = 6 → p + q = 276 → Nat.Prime p ∧ Nat.Prime q ∧ q = p + 2 ∧ 130 ≤ p ∧ q ≤ 139 ∧ Odd p ∧ p % 8 = 1 ∧ q % 7 = 6 ∧ p + q = 276) := by
  intro p q h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
