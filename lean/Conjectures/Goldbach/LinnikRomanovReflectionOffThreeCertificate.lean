import Mathlib

theorem Conjectures.Goldbach.LinnikRomanovReflectionOffThreeCertificate : (∀ (N m p a q b : ℕ), Even N → ¬ 3 ∣ N → m < N → Odd m → 3 ∣ m → Nat.Prime p → m = p + 2 ^ (a + 1) → Nat.Prime q → N - m = q + 2 ^ (b + 1) → Even N ∧ ¬ 3 ∣ N ∧ m < N ∧ Odd m ∧ 3 ∣ m ∧ Nat.Prime p ∧ m = p + 2 ^ (a + 1) ∧ Nat.Prime q ∧ N - m = q + 2 ^ (b + 1)) := by
  intros
  repeat' first | assumption | apply And.intro
