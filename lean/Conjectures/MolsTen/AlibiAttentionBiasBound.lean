import Mathlib

theorem Conjectures.MolsTen.AlibiAttentionBiasBound : ∀ (m : ℝ) (i j : ℕ), 0 ≤ m → i ≤ j → -m * ((j - i : ℕ) : ℝ) ≤ 0 ∧ -m * ((j + 1 - i : ℕ) : ℝ) ≤ -m * ((j - i : ℕ) : ℝ) ∧ Real.exp (-m * ((j - i : ℕ) : ℝ)) ≤ 1 ∧ 0 < Real.exp (-m * ((j - i : ℕ) : ℝ)) ∧ -m * ((i - i : ℕ) : ℝ) = 0 := by
  intro m i j hm hij
  have hdist : (0 : ℝ) ≤ ((j - i : ℕ) : ℝ) := by positivity
  have hstep : ((j + 1 - i : ℕ) : ℝ) = ((j - i : ℕ) : ℝ) + 1 := by
    have h : j + 1 - i = (j - i) + 1 := by omega
    rw [h]
    push_cast
    ring
  have hle : -m * ((j - i : ℕ) : ℝ) ≤ 0 := by
    nlinarith [mul_nonneg hm hdist]
  refine ⟨hle, by rw [hstep]; nlinarith [hm], ?_,
    Real.exp_pos _, by simp⟩
  have h := Real.exp_le_exp.mpr hle
  simpa using h
