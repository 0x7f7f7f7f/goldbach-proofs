import Mathlib

theorem Conjectures.MolsTen.MatmulBilinearSubstitutionCertificate : (∀ (m r : ℕ) (u v : Fin r → (Fin m → ℝ) → ℝ) (B : (Fin m → ℝ) → (Fin m → ℝ) → ℝ), (∀ x y, B x y = ∑ i, u i x * v i y) → (∀ i x y, u i (x + y) = u i x + u i y) → (∀ i (c : ℝ) x, u i (c • x) = c * u i x) → (∀ i x y, v i (x + y) = v i x + v i y) → (∀ i (c : ℝ) x, v i (c • x) = c * v i x) → (∀ x1 x2 y, B (x1 + x2) y = B x1 y + B x2 y) ∧ (∀ x y1 y2, B x (y1 + y2) = B x y1 + B x y2) ∧ (∀ (c : ℝ) x y, B (c • x) y = c * B x y) ∧ (∀ (c : ℝ) x y, B x (c • y) = c * B x y) ∧ (Finset.univ : Finset (Fin r)).card = r) := by
  intro m r u v B h hu hu' hv hv'
  refine ⟨?_, ?_, ?_, ?_, by simp⟩
  · intro x z y
    simp only [h, hu, add_mul, Finset.sum_add_distrib]
  · intro x y z
    simp only [h, hv, mul_add, Finset.sum_add_distrib]
  · intro c x y
    simp only [h, hu', mul_assoc, Finset.mul_sum]
  · intro c x y
    simp only [h, hv', Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
