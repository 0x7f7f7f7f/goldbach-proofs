import Mathlib

theorem Conjectures.Goldbach.Gn20BiasedHitFloorCertificate : (∀ (p q : ℕ), Nat.Prime p → Nat.Prime q → q - p = 12 → p < q → 275 < p → q < 300 → p % 9 = 2 → q % 8 = 5 → p + q = 574 → Nat.Prime p ∧ Nat.Prime q ∧ q - p = 12 ∧ p < q ∧ 275 < p ∧ q < 300 ∧ p % 9 = 2 ∧ q % 8 = 5 ∧ p + q = 574) := by
  intro p q h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
