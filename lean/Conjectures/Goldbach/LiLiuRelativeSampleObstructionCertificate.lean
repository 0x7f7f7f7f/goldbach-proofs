import Mathlib

theorem Conjectures.Goldbach.LiLiuRelativeSampleObstructionCertificate : (∀ (N j : ℕ) (ε σ g k : ℝ), Even N → Real.exp 10 < (N : ℝ) → 0 < ε → 1 ≤ σ → 0 < g → ε * σ * g < k → 10 < Real.log (N : ℝ) ∧ 0 < 1 / Real.log (N : ℝ) ∧ 1 / Real.log (N : ℝ) < 1 / 9 ∧ (1 : ℝ) / 9 < 1 / 8 ∧ 0 < 1 / ((j : ℝ) + 1) ∧ 1 / ((j : ℝ) + 1) ≤ 1 ∧ 0 < ε * σ * g ∧ g ≤ σ * g ∧ ε * σ * g < k ∧ 0 < k) := by
  intro N j ε σ g k hEven hN hε hσ hg hk
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_trans (Real.exp_pos 10) hN
  have hlog : 10 < Real.log (N : ℝ) :=
    (Real.lt_log_iff_exp_lt hNpos).mpr hN
  have hα : 1 / Real.log (N : ℝ) < 1 / 9 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := by positivity
  exact ⟨hlog, div_pos one_pos (by linarith), hα, by norm_num, by positivity,
    (div_le_one hj).mpr (by linarith),
    by positivity, by nlinarith, hk, lt_trans (by positivity) hk⟩
