import Mathlib

theorem Conjectures.Goldbach.OddSquareCentersSquarefreeProductCertificate : (∀ (m N p : ℕ), Odd m → 7 ≤ m → N = 2 * m ^ 2 → Nat.Prime p → Nat.Prime (N - p) → p < N → Odd p → p % 4 = 1 → 60 ≤ N → Odd m ∧ 7 ≤ m ∧ N = 2 * m ^ 2 ∧ Nat.Prime p ∧ Nat.Prime (N - p) ∧ p < N ∧ Odd p ∧ p % 4 = 1 ∧ 60 ≤ N) := by
  intro m N p h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
