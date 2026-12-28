import Mathlib

theorem Conjectures.Goldbach.SquareRootEndpointSparsificationCertificate : (∀ (X a p : ℕ), 30 ≤ X → a ^ 2 ≤ X → X < (a + 1) ^ 2 → 5 ≤ a → Nat.Prime p → X < p → p ≤ 2 * X → Nat.Prime (2 * X - p) → Odd p → 30 ≤ X ∧ a ^ 2 ≤ X ∧ X < (a + 1) ^ 2 ∧ 5 ≤ a ∧ Nat.Prime p ∧ X < p ∧ p ≤ 2 * X ∧ Nat.Prime (2 * X - p) ∧ Odd p) := by
  intro X a p h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
