import Mathlib

theorem Conjectures.MolsTen.SharpnessAwarePerturbationBound : ∀ (eps gnorm rho : ℝ), 0 < eps → 0 < gnorm → rho = eps / gnorm → 0 < rho ∧ rho * gnorm = eps ∧ rho * gnorm ^ 2 = eps * gnorm ∧ (gnorm = eps → rho = 1) := by
  intro eps gnorm rho he hg hrho
  refine ⟨by rw [hrho]; positivity, by rw [hrho]; field_simp,
    by rw [hrho]; field_simp,
    fun h => by rw [hrho, h]; field_simp⟩
