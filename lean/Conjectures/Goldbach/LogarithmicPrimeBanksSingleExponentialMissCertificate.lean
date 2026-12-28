import Mathlib

theorem Conjectures.Goldbach.LogarithmicPrimeBanksSingleExponentialMissCertificate : (∀ (X n p : ℕ), 4 ≤ X → Even n → 2 * X < n → n ≤ 3 * X → Nat.Prime p → 3 ≤ p → p ≤ X → ¬ Nat.Prime (n - p) → Odd p → 4 ≤ X ∧ Even n ∧ 2 * X < n ∧ n ≤ 3 * X ∧ Nat.Prime p ∧ 3 ≤ p ∧ p ≤ X ∧ ¬ Nat.Prime (n - p) ∧ Odd p) := by
  intro X n p hX hEven h1 h2 hp h3 hpX hmiss hodd
  exact ⟨hX, hEven, h1, h2, hp, h3, hpX, hmiss, hodd⟩
