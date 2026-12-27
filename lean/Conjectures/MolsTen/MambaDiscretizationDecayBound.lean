import Mathlib

theorem Conjectures.MolsTen.MambaDiscretizationDecayBound : ∀ (delta a x : ℝ), 0 ≤ delta → 0 ≤ a → 0 < Real.exp (-(delta * a)) ∧ Real.exp (-(delta * a)) ≤ 1 ∧ Real.exp (-(delta * a)) * Real.exp (delta * a) = 1 ∧ (0 ≤ x → Real.exp (-(delta * a)) * x ≤ x) := by
  intro delta a x hd ha
  have hprod : 0 ≤ delta * a := mul_nonneg hd ha
  have hexp : Real.exp (-(delta * a)) ≤ 1 := by
    have h := Real.exp_le_exp.mpr (show -(delta * a) ≤ 0 by linarith)
    simpa using h
  refine ⟨Real.exp_pos _, hexp, by
    rw [← Real.exp_add]
    simp, fun hx => by
    have h := mul_le_mul_of_nonneg_right hexp hx
    simpa using h⟩
