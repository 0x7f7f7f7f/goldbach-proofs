import Mathlib

theorem Conjectures.Goldbach.B33LargeMarkerSignedResidualCertificate : (∀ (n u b2 b3 a m x y : ℕ), Even n → 4 ≤ n → u ≤ b2 → b2 ≤ b3 → b2 < a → a ≤ b3 → u < m / a → x ≤ y → b2 < a ∧ a ≤ b3 ∧ u < m / a ∧ min x y = x ∧ max x y = y ∧ (0 : ℝ) < 7 / 16 ∧ (7 / 16 : ℝ) < 1 / 2 ∧ (1 : ℝ) / 3 < 59 / 128 ∧ (59 / 128 : ℝ) < 1 / 2) := by
  intro n u b2 b3 a m x y hEven hn hu hb hba hab hum hxy
  exact ⟨hba, hab, hum, min_eq_left hxy, max_eq_right hxy,
    by norm_num, by norm_num, by norm_num, by norm_num⟩
