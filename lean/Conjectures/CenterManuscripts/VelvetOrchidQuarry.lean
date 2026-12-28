import Mathlib

theorem Conjectures.CenterManuscripts.VelvetOrchidQuarry : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ (a : ℚ × ℚ × ℚ × ℚ × ℚ) (x y1 y2 : ℚ), (W a).toAffine.Equation x y1 → (W a).toAffine.Equation x y2 → (y2 = y1 ∨ y2 = - y1 - a.1 * x - a.2.2.1) ∧ (2 * y1 + a.1 * x + a.2.2.1) ^ 2 = 4 * x ^ 3 + (a.1 ^ 2 + 4 * a.2.1) * x ^ 2 + 2 * (2 * a.2.2.2.1 + a.1 * a.2.2.1) * x + (a.2.2.1 ^ 2 + 4 * a.2.2.2.2) ∧ (2 * y2 + a.1 * x + a.2.2.1) ^ 2 = 4 * x ^ 3 + (a.1 ^ 2 + 4 * a.2.1) * x ^ 2 + 2 * (2 * a.2.2.2.1 + a.1 * a.2.2.1) * x + (a.2.2.1 ^ 2 + 4 * a.2.2.2.2)) := by
  intro W a x y1 y2 h1 h2
  rw [WeierstrassCurve.Affine.equation_iff] at h1 h2
  have h1e : y1 ^ 2 + a.1 * x * y1 + a.2.2.1 * y1 = x ^ 3 + a.2.1 * x ^ 2 + a.2.2.2.1 * x + a.2.2.2.2 := h1
  have h2e : y2 ^ 2 + a.1 * x * y2 + a.2.2.1 * y2 = x ^ 3 + a.2.1 * x ^ 2 + a.2.2.2.1 * x + a.2.2.2.2 := h2
  have hfac : (y1 - y2) * (y1 + y2 + a.1 * x + a.2.2.1) = 0 := by linear_combination h1e - h2e
  refine ⟨?_, by linear_combination 4 * h1e, by linear_combination 4 * h2e⟩
  rcases mul_eq_zero.mp hfac with h | h
  · exact Or.inl (sub_eq_zero.mp h).symm
  · exact Or.inr (by linear_combination h)
