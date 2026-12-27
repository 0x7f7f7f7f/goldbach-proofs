import Mathlib

theorem Conjectures.Goldbach.FixedEvenMovingCutSignedDispersionCertificate : (∀ (N q n : ℕ), Even N → 4 ≤ N → 1 ≤ q → q < N → 1 ≤ n → n < N → Nat.Coprime q N → N ^ 49 * q ^ 100 < (N - n) ^ 100 → q < N ∧ n < N ∧ 0 < N - n ∧ Nat.Coprime N q ∧ N ^ 49 * q ^ 100 < (N - n) ^ 100 ∧ (0 : ℝ) < 49 / 100 ∧ (49 / 100 : ℝ) < 1 / 2 ∧ 0 < q ∧ Even N) := by
  intro N q n hEven hN hq hqN hn hnN hcop hcut
  exact ⟨hqN, hnN, by omega, hcop.symm, hcut,
    by norm_num, by norm_num, by omega, hEven⟩
