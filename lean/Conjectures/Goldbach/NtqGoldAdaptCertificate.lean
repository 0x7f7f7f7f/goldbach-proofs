import Mathlib

theorem Conjectures.Goldbach.NtqGoldAdaptCertificate : (∀ (p q : ℕ), Nat.Prime p → Nat.Prime q → q = p + 10 → 50 ≤ p → q < 80 → Odd p → p % 7 = 5 → q % 8 = 7 → p + q = 132 → Nat.Prime p ∧ Nat.Prime q ∧ q = p + 10 ∧ 50 ≤ p ∧ q < 80 ∧ Odd p ∧ p % 7 = 5 ∧ q % 8 = 7 ∧ p + q = 132) := by
  intro p q h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
