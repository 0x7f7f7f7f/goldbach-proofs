import Mathlib

theorem Conjectures.Goldbach.B22SeparatedShortFactorResidualCertificate : (∀ (n a b : ℕ), Even n → 4 ≤ n → 1 ≤ a → a ≤ b → b ≤ 2 * a → a ≤ b ∧ max a b = b ∧ min a b = a ∧ 0 < a ∧ (1 : ℝ) / 2 ≤ (a : ℝ) / (b : ℝ) ∧ (a : ℝ) / (b : ℝ) ≤ 1 ∧ 0 < Real.exp ((1 + Real.log (n : ℝ)) ^ (3 / 50 : ℝ)) ∧ (0 : ℝ) < 3 / 50 ∧ (3 / 50 : ℝ) < 1) := by
  intro n a b hEven hn ha hab hb2
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have haR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hbR : (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hb2
  exact ⟨hab, max_eq_right hab, min_eq_left hab, by omega,
    (le_div_iff₀ hbpos).mpr (by linarith),
    (div_le_iff₀ hbpos).mpr (by linarith),
    Real.exp_pos _, by norm_num, by norm_num⟩
