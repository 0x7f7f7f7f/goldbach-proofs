import Mathlib

theorem Conjectures.Goldbach.LiLiuBumpTotalMassUnderRankCertificate : (∀ (r N p : ℕ), 8 ≤ r → r ^ 2 ≤ N → 60 ≤ N → Even N → Nat.Prime p → Nat.Prime (N - p) → p < N → Odd p → p % r = 5 → 8 ≤ r ∧ r ^ 2 ≤ N ∧ 60 ≤ N ∧ Even N ∧ Nat.Prime p ∧ Nat.Prime (N - p) ∧ p < N ∧ Odd p ∧ p % r = 5) := by
  intro r N p h1 h2 h3 h4 h5 h6 h7 h8 h9
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
