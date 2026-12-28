import Mathlib

theorem Conjectures.Goldbach.GmxNeighborPairMassCertificate : (∀ (p q : ℕ), p % 29 = 21 → Nat.Prime p → q < 5770 → p < q → q % 41 = 38 → Nat.Prime q → p + 90 = q → 5620 < p → p + q = 11384 → p + q = 11384 ∧ 5620 < p ∧ Nat.Prime q ∧ q < 5770 ∧ Nat.Prime p ∧ p + 90 = q ∧ q % 41 = 38 ∧ p < q ∧ p % 29 = 21) := by
  classical
  intro p q h0 h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h8, h7, h5, h2, h1, h6, h4, h3, h0⟩
