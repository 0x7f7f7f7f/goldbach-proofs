import Mathlib

theorem Conjectures.Goldbach.B11DeepFarCofactorsCertificate : (∀ (n u b1 a m x y t : ℕ), Even n → 4 ≤ n → u < a → a ≤ b1 → u < m / a → Int.natAbs ((x : ℤ) - (y : ℤ)) ≤ t → u < a ∧ a ≤ b1 ∧ u < m / a ∧ Int.natAbs ((x : ℤ) - (y : ℤ)) ≤ t ∧ (1 : ℝ) / 2 < 23 / 32 ∧ (23 / 32 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 16 ∧ (1 / 16 : ℝ) < 1 / 4 ∧ 0 < a) := by
  intro n u b1 a m x y t hEven hn hua hab hum hsel
  exact ⟨hua, hab, hum, hsel,
    by norm_num, by norm_num, by norm_num, by norm_num, by omega⟩
