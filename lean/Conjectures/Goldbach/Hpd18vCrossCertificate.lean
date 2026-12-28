import Mathlib

theorem Conjectures.Goldbach.Hpd18vCrossCertificate : (∀ (m n : ℕ), (n % 13 = 11 ∧ 18186 = m + n ∧ Nat.Prime m ∧ 9020 < m ∧ m < n ∧ n < 9160 ∧ m % 29 = 1 ∧ Nat.Prime n ∧ n - m = 88 ∧ n % 41 = 35) → (Nat.Prime n ∧ m % 29 = 1 ∧ n % 13 = 11) ∧ (Nat.Prime m ∧ n % 41 = 35 ∧ n - m = 88) ∧ (n < 9160 ∧ m < n ∧ 9020 < m ∧ 18186 = m + n)) := by
  intros; tauto
