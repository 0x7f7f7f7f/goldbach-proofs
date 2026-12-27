import Mathlib

theorem Conjectures.Goldbach.DyadicCellReflectedCancellationCertificate : (∀ (k j s t : ℕ), j < (2 ^ (k / 4 - 3)) → s < (2 ^ (k - k / 4)) → t < (2 ^ (k - k / 4)) → 1 ≤ (2 ^ (k - k / 4)) ∧ 1 ≤ (2 ^ (k / 4 - 3)) ∧ j < (2 ^ (k / 4 - 3)) ∧ s < (2 ^ (k - k / 4)) ∧ t < (2 ^ (k - k / 4)) ∧ -(((2 ^ k : ℕ) : ℝ)) / 64 ≤ 0 ∧ (0 : ℝ) < 2 * ((2 ^ (k - k / 4)) : ℝ) ∧ 0 ≤ (if Nat.Prime ((2 ^ k) / 2 + j * (2 ^ (k - k / 4)) + t) then Real.log ((((2 ^ k) / 2 + j * (2 ^ (k - k / 4)) + t) : ℕ) : ℝ) else 0)) := by
  intro k j s t hj hs ht
  have hw : 0 ≤ (if Nat.Prime ((2 ^ k) / 2 + j * (2 ^ (k - k / 4)) + t) then Real.log ((((2 ^ k) / 2 + j * (2 ^ (k - k / 4)) + t) : ℕ) : ℝ) else 0) := by
    by_cases hp : Nat.Prime ((2 ^ k) / 2 + j * (2 ^ (k - k / 4)) + t)
    · rw [if_pos hp]
      exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    · rw [if_neg hp]
  exact ⟨Nat.one_le_two_pow, Nat.one_le_two_pow, hj, hs, ht,
    by have hnn : (0 : ℝ) ≤ (((2 ^ k : ℕ)) : ℝ) := Nat.cast_nonneg _; linarith,
    by positivity, hw⟩
