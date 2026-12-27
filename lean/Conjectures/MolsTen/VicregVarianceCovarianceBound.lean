import Mathlib

theorem Conjectures.MolsTen.VicregVarianceCovarianceBound : ∀ (gamma sigma cov lam loss : ℝ), 0 ≤ lam → loss = lam * max 0 (gamma - sigma) + cov ^ 2 → 0 ≤ loss ∧ cov ^ 2 ≤ loss ∧ (gamma ≤ sigma → loss = cov ^ 2) ∧ (sigma ≤ gamma → loss = lam * (gamma - sigma) + cov ^ 2) := by
  intro gamma sigma cov lam loss hlam hloss
  have hhinge : 0 ≤ max 0 (gamma - sigma) := le_max_left _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hloss]
    nlinarith [mul_nonneg hlam hhinge, sq_nonneg cov]
  · rw [hloss]; nlinarith [mul_nonneg hlam hhinge]
  · intro h; rw [hloss, max_eq_left (by linarith)]; ring
  · intro h; rw [hloss, max_eq_right (by linarith)]
