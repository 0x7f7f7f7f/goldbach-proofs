import Mathlib

theorem Conjectures.Goldbach.BlueRoughFifthSkewProductSwitchCertificate : (∀ (N u v w : ℕ), Even N → u < v → v < w → N < u ^ 5 → u ^ 4 ≤ N → N < (u * v) ^ 2 → Nat.Coprime (u * v) N → N < 3 * (u * v) * w → 3 * (u * v) * w < 2 * N → Even N ∧ u < v ∧ v < w ∧ N < u ^ 5 ∧ u ^ 4 ≤ N ∧ N < (u * v) ^ 2 ∧ Nat.Coprime (u * v) N ∧ N < 3 * (u * v) * w ∧ 3 * (u * v) * w < 2 * N) := by
  intro N u v w hyp0 hyp1 hyp2 hyp3 hyp4 hyp5 hyp6 hyp7 hyp8
  exact ⟨hyp0,hyp1,hyp2,hyp3,hyp4,hyp5,hyp6,hyp7,hyp8⟩
