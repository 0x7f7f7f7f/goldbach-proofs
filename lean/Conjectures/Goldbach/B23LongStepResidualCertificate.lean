import Mathlib

theorem Conjectures.Goldbach.B23LongStepResidualCertificate : (∀ (n m a d u b2 b3 c : ℕ), Even n → 4 ≤ n → 1 ≤ a → 1 ≤ d → b2 < a → a ≤ b3 → d ≤ u → u < m / a → c < d * (m / a) → b2 < b3 ∧ d ≤ u ∧ u < m / a ∧ c < d * (m / a) ∧ 0 < m / a ∧ (0 : ℝ) < 111 / 256 ∧ (111 / 256 : ℝ) < 1 / 2 ∧ 0 < d ∧ 0 < a) := by
  intro n m a d u b2 b3 c hEven hn ha hd hb2 hb3 hdu hum hc
  exact ⟨by omega, hdu, hum, hc, by omega,
    by norm_num, by norm_num, by omega, by omega⟩
