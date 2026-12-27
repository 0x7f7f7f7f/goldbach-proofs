import Mathlib

theorem Conjectures.MolsTen.GradientAccumulationDoubleSumIdentity : (∀ (k n : ℕ) (g : Fin k → Fin n → ℝ) (w : Fin k → ℝ), (∀ t, 0 ≤ w t) → ∑ t, w t = 1 → ∑ t, ∑ i, w t * g t i = ∑ i, ∑ t, w t * g t i ∧ (∀ i, ∑ t, w t * (g t i + 1) = (∑ t, w t * g t i) + 1) ∧ ∑ t, ∑ i, w t * (g t i) ^ 2 = ∑ i, ∑ t, w t * (g t i) ^ 2 ∧ ((∀ t i, |g t i| ≤ 1) → ∀ i, |∑ t, w t * g t i| ≤ 1)) := by
  intro k n g w hw h
  refine ⟨Finset.sum_comm, ?_, Finset.sum_comm, ?_⟩
  · intro i
    simp only [mul_add, mul_one, Finset.sum_add_distrib, h]
  · intro hg i
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ t, w t := Finset.sum_le_sum fun t _ => by
        rw [abs_mul, abs_of_nonneg (hw t)]
        exact mul_le_of_le_one_right (hw t) (hg t i)
      _ = 1 := h
