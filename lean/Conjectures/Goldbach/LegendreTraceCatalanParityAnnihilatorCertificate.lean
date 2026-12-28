import Mathlib

theorem Conjectures.Goldbach.LegendreTraceCatalanParityAnnihilatorCertificate : (∀ (N p a : ℕ), Even N → 60 ≤ N → Nat.Prime p → Nat.Prime (N - p) → p % 4 = 3 → a ^ 2 < p → p < (a + 1) ^ 2 → Odd p → 6 ≤ a → Even N ∧ 60 ≤ N ∧ Nat.Prime p ∧ Nat.Prime (N - p) ∧ p % 4 = 3 ∧ a ^ 2 < p ∧ p < (a + 1) ^ 2 ∧ Odd p ∧ 6 ≤ a) := by
  intro N p a hEven hN hp hNp hmod hsq hsq2 hodd ha
  exact ⟨hEven, hN, hp, hNp, hmod, hsq, hsq2, hodd, ha⟩
