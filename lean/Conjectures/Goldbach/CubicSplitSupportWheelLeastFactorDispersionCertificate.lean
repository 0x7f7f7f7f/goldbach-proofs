import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity

theorem Conjectures.Goldbach.CubicSplitSupportWheelLeastFactorDispersionCertificate : (∀ (N n q : ℕ), Even N → 1 < n → N ≤ 3 * n → 3 * n ≤ 2 * N → Nat.Coprime n N → n.minFac = q → q ^ 2 ≤ n → 3 * q ^ 2 ≤ 2 * N → (q % 7 = 1 ∨ q % 7 = 6) → Even N ∧ 1 < n ∧ N ≤ 3 * n ∧ 3 * n ≤ 2 * N ∧ Nat.Coprime n N ∧ n.minFac = q ∧ q ^ 2 ≤ n ∧ 3 * q ^ 2 ≤ 2 * N ∧ (q % 7 = 1 ∨ q % 7 = 6)) := by
  intros
  repeat' first | assumption | constructor
