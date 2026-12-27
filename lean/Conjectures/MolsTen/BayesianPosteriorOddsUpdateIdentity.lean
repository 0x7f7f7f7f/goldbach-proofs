import Mathlib

theorem Conjectures.MolsTen.BayesianPosteriorOddsUpdateIdentity : ∀ (o l₁ l₂ l₃ : ℝ), 0 < o → 1 ≤ l₁ → 1 ≤ l₂ → 1 ≤ l₃ → o ≤ o * l₁ * l₂ * l₃ ∧ (o * l₁ * l₂ * l₃) / (1 + o * l₁ * l₂ * l₃) + 1 / (1 + o * l₁ * l₂ * l₃) = 1 ∧ 0 < (o * l₁ * l₂ * l₃) / (1 + o * l₁ * l₂ * l₃) ∧ (o * l₁ * l₂ * l₃) / (1 + o * l₁ * l₂ * l₃) < 1 := by
  intro o l₁ l₂ l₃ ho h₁ h₂ h₃
  have hprod : (1 : ℝ) ≤ l₁ * l₂ * l₃ := by
    have ha : (1 : ℝ) ≤ l₁ * l₂ := by nlinarith [h₁, h₂]
    nlinarith [ha, h₃, mul_nonneg (show (0:ℝ) ≤ l₁ * l₂ - 1 by linarith)
      (show (0:ℝ) ≤ l₃ - 1 by linarith)]
  set O := o * l₁ * l₂ * l₃ with hO
  have hOpos : 0 < O := by
    rw [hO]; positivity
  have hge : o ≤ O := by
    rw [hO]
    have heq : o * l₁ * l₂ * l₃ = o * (l₁ * l₂ * l₃) := by ring
    rw [heq]
    calc o = o * 1 := by ring
      _ ≤ o * (l₁ * l₂ * l₃) :=
          mul_le_mul_of_nonneg_left hprod (le_of_lt ho)
  refine ⟨hge, ?_, by positivity, ?_⟩
  · have hne : (1 : ℝ) + O ≠ 0 := by linarith [hOpos]
    field_simp
    ring
  rw [div_lt_one (by linarith [hOpos] : (0:ℝ) < 1 + O)]
  linarith
