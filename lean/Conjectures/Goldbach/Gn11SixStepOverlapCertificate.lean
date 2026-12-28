import Mathlib

set_option maxHeartbeats 20000 in
theorem Conjectures.Goldbach.Gn11SixStepOverlapCertificate : (∀ (j k : ℕ), (k > j ∧ j % 29 = 26 ∧ Nat.Prime j ∧ j + k = 23826 ∧ 11962 > k ∧ Nat.Prime k ∧ k % 37 = 25 ∧ k - j = 52) → (k % 37 = 25 ∧ Nat.Prime j) ∧ (k - j = 52 ∧ 11962 > k ∧ Nat.Prime k) ∧ (j + k = 23826 ∧ k > j ∧ j % 29 = 26)) := by
  intros
  simp_all
