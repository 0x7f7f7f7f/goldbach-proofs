import Mathlib

theorem Conjectures.Goldbach.SurplusAffineMarkedWeightRange : (by
  classical
  exact ∀ (δ : ℝ) (N r : ℕ), 0 < δ → δ < 1 / 20 → 1 < N → r.Prime →
    N < r ^ 3 → (r : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2 - δ) →
    let L := Real.log (N : ℝ)
    let h : ℕ → ℝ := fun r => 1 / (1 - Real.log r / L)
    3 / 2 < h r ∧ h r ≤ 1 / ((1 : ℝ) / 2 + δ)) := by
  intro δ N r hδ _ hN hr hNr hrN
  dsimp only
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN.trans' (by norm_num : (0 : ℕ) < 1)
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr.pos
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hlow : Real.log (N : ℝ) < 3 * Real.log (r : ℝ) := by
    have h1 : Real.log (N : ℝ) < Real.log ((r : ℝ) ^ 3) := by
      apply Real.log_lt_log hNpos
      exact_mod_cast hNr
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith
  have hhigh : Real.log (r : ℝ) ≤ ((1 : ℝ) / 2 - δ) * Real.log (N : ℝ) := by
    have h1 : Real.log (r : ℝ) ≤ Real.log ((N : ℝ) ^ ((1 : ℝ) / 2 - δ)) :=
      Real.log_le_log hrpos hrN
    rwa [Real.log_rpow hNpos] at h1
  have hratio_low : (1 : ℝ) / 3 < Real.log (r : ℝ) / Real.log (N : ℝ) := by
    rw [lt_div_iff₀ hL]
    linarith
  have hratio_high : Real.log (r : ℝ) / Real.log (N : ℝ) ≤ (1 : ℝ) / 2 - δ := by
    rw [div_le_iff₀ hL]
    linarith [hhigh]
  have hden_pos : 0 < 1 - Real.log (r : ℝ) / Real.log (N : ℝ) := by linarith
  have hden_lt : 1 - Real.log (r : ℝ) / Real.log (N : ℝ) < 2 / 3 := by linarith
  have hden_ge : (1 : ℝ) / 2 + δ ≤ 1 - Real.log (r : ℝ) / Real.log (N : ℝ) := by
    linarith
  constructor
  · have h1 : (1 : ℝ) / (2 / 3) < 1 / (1 - Real.log (r : ℝ) / Real.log (N : ℝ)) :=
      one_div_lt_one_div_of_lt hden_pos hden_lt
    norm_num at h1
    rwa [one_div]
  · exact one_div_le_one_div_of_le (by linarith) hden_ge
