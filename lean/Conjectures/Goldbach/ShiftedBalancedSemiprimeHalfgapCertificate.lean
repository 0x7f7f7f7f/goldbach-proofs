import Mathlib

theorem Conjectures.Goldbach.ShiftedBalancedSemiprimeHalfgapCertificate : (∀ (m u v d : ℕ), 256 ≤ m → Even m → Nat.Prime u → Nat.Prime v → d = u * v + 2 → d < m → Nat.Prime (m - d) → Nat.Prime (m + d) → u < v → 256 ≤ m ∧ Even m ∧ Nat.Prime u ∧ Nat.Prime v ∧ d = u * v + 2 ∧ d < m ∧ Nat.Prime (m - d) ∧ Nat.Prime (m + d) ∧ u < v) := by
  intro m u v d hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8
  exact ⟨hyp0,hyp1,hyp2,hyp3,hyp4,hyp5,hyp6,hyp7,hyp8⟩
