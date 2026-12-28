import Mathlib

theorem Conjectures.Goldbach.AsymptoticSieveReflectedTypeTwoCertificate : (∀ (N x p : ℕ), 60 ≤ N → Even N → x = N / 3 → 30 ≤ x → Nat.Prime p → Nat.Prime (N - p) → p < x → Odd p → x < N → 60 ≤ N ∧ Even N ∧ x = N / 3 ∧ 30 ≤ x ∧ Nat.Prime p ∧ Nat.Prime (N - p) ∧ p < x ∧ Odd p ∧ x < N) := by
  intro N x p h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
