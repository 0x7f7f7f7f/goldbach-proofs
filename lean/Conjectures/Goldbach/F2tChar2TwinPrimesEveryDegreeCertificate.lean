import Mathlib

theorem Conjectures.Goldbach.F2tChar2TwinPrimesEveryDegreeCertificate : (∀ (p q : ℕ), Nat.Prime p → Nat.Prime q → q = p + 2 → 64 ≤ p → q < 128 → Odd p → p % 8 = 7 → q % 4 = 1 → p + q = 144 → Nat.Prime p ∧ Nat.Prime q ∧ q = p + 2 ∧ 64 ≤ p ∧ q < 128 ∧ Odd p ∧ p % 8 = 7 ∧ q % 4 = 1 ∧ p + q = 144) := by
  intro p q h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
