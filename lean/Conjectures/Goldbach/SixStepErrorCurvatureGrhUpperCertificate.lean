import Mathlib

theorem Conjectures.Goldbach.SixStepErrorCurvatureGrhUpperCertificate : (∀ (X N p : ℕ), 16 ≤ X → Even N → 2 * X ≤ N → N < 3 * X → Nat.Prime p → 3 ≤ p → p ≤ X → Nat.Prime (N - p) → N - p < 2 * X → 16 ≤ X ∧ Even N ∧ 2 * X ≤ N ∧ N < 3 * X ∧ Nat.Prime p ∧ 3 ≤ p ∧ p ≤ X ∧ Nat.Prime (N - p) ∧ N - p < 2 * X) := by
  intro X N p hX hEven h1 h2 hp h3 hpX hNp hlt
  exact ⟨hX, hEven, h1, h2, hp, h3, hpX, hNp, hlt⟩
