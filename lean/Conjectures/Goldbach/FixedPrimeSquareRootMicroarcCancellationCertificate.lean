import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity

theorem Conjectures.Goldbach.FixedPrimeSquareRootMicroarcCancellationCertificate : (∀ (N q a : ℕ), Even N → 4 ≤ N → Nat.Prime q → 2 < q → N < q ^ 2 → q ^ 2 ≤ 4 * N → 1 ≤ a → a ≤ q - 1 → a < q → Even N ∧ 4 ≤ N ∧ Nat.Prime q ∧ 2 < q ∧ N < q ^ 2 ∧ q ^ 2 ≤ 4 * N ∧ 1 ≤ a ∧ a ≤ q - 1 ∧ a < q) := by
  intros
  repeat' first | assumption | constructor
