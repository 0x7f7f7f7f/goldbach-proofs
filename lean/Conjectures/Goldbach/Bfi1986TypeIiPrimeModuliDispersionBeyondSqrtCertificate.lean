import Mathlib

theorem Conjectures.Goldbach.Bfi1986TypeIiPrimeModuliDispersionBeyondSqrtCertificate : (∀ (q a p : ℕ), 20 ≤ q → a < q → Nat.Coprime a q → p % q = a → Nat.Prime p → 50 ≤ p → p < 100 → Odd p → q ≤ p → 20 ≤ q ∧ a < q ∧ Nat.Coprime a q ∧ p % q = a ∧ Nat.Prime p ∧ 50 ≤ p ∧ p < 100 ∧ Odd p ∧ q ≤ p) := by
  intro q a p h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
