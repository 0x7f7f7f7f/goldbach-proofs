import Mathlib

theorem Conjectures.Goldbach.LiLiuMissSignedTailCertificate : (∀ (N l : ℕ) (σ z u : ℝ), 1 ≤ l → 0 < σ → z ≤ σ / 8 → 0 < u → u < 1 → 1 ≤ max 1 ⌊(Real.log (N : ℝ)) ^ 2⌋₊ ∧ 0 < (1 / (16 * (l : ℝ))) ∧ (1 / (16 * (l : ℝ))) ≤ 1 / 16 ∧ 0 < σ ∧ 0 < σ / 8 ∧ z ≤ σ / 8 ∧ σ / 8 < σ ∧ 0 < Real.exp (-1 / (u * (1 - u))) ∧ Real.exp (-1 / (u * (1 - u))) ≤ 1 ∧ 0 < Real.exp 2 / (2 * Real.pi)) := by
  intro N l σ z u hl hσ hz hu0 hu1
  have hlR : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hW : (1 / (16 * (l : ℝ))) ≤ 1 / 16 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have hden : (0 : ℝ) ≤ u * (1 - u) :=
    mul_nonneg hu0.le (sub_nonneg.mpr hu1.le)
  have hrho : Real.exp (-1 / (u * (1 - u))) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hden)
  exact ⟨le_max_left _ _, by positivity, hW, hσ, by linarith, hz,
    by linarith, Real.exp_pos _, hrho, by positivity⟩
