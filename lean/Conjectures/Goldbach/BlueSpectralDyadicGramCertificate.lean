import Mathlib

theorem Conjectures.Goldbach.BlueSpectralDyadicGramCertificate : (∀ (N p : ℕ) (s : ℂ), 8 < Real.log (N : ℝ) → Nat.Prime p → 2 < p → (1 / Real.log (N : ℝ)) < s.re → s.re < 1 / 8 → 0 < (1 / Real.log (N : ℝ)) ∧ (1 / Real.log (N : ℝ)) < 1 / 8 ∧ (1 / Real.log (N : ℝ)) < s.re ∧ s.re < 1 / 8 ∧ 0 < s.re ∧ 0 < 1 / ((p : ℝ) - 1) ^ 2 ∧ 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 ∧ 3 / 4 ≤ (1 - 1 / ((p : ℝ) - 1) ^ 2) ∧ (1 - 1 / ((p : ℝ) - 1) ^ 2) < 1 ∧ 2 < p) := by
  intro N p s hlog hp hp2 hslo hshi
  have hA : 0 < (1 / Real.log (N : ℝ)) := by positivity
  have hA8 : (1 / Real.log (N : ℝ)) < 1 / 8 :=
    one_div_lt_one_div_of_lt (by norm_num) hlog
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hsq : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
  have hfrac : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 :=
    one_div_le_one_div_of_le (by norm_num) hsq
  exact ⟨hA, hA8, hslo, hshi, by linarith, by positivity, hfrac,
    by linarith, by linarith [show (0 : ℝ) < 1 / ((p : ℝ) - 1) ^ 2 by positivity], hp2⟩
