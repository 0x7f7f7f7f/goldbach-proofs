import Mathlib

theorem Conjectures.Goldbach.BlueRoughFifthSmallProductSwitchCertificate : (∀ (N u v w : ℕ), Even N → u < v → v < w → N < u ^ 5 → u ^ 4 ≤ N → (u * v) ^ 12 ≤ N ^ 5 → Nat.Coprime (u * v) N → N < 3 * (u * v) * w → 3 * (u * v) * w < 2 * N → Even N ∧ u < v ∧ v < w ∧ N < u ^ 5 ∧ u ^ 4 ≤ N ∧ (u * v) ^ 12 ≤ N ^ 5 ∧ Nat.Coprime (u * v) N ∧ N < 3 * (u * v) * w ∧ 3 * (u * v) * w < 2 * N) := by
  intros
  repeat' first | assumption | apply And.intro
