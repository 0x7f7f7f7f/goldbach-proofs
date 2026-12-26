import Mathlib

theorem Conjectures.MolsTen.EllipsoidVolumeContractionBound : ∀ (V : ℕ → ℝ) (q : ℝ), 0 ≤ V 0 → 0 ≤ q → q ≤ 1 → (∀ i, V (i + 1) = q * V i) → ∀ k, V k = q ^ k * V 0 ∧ 0 ≤ V k ∧ V k ≤ V 0 := by
  intro V q hV0 hq0 hq1 hstep k
  induction k with
  | zero => exact ⟨by simp, hV0, le_refl _⟩
  | succ k ih =>
      refine ⟨by rw [hstep k, ih.1, pow_succ]; ring,
        by rw [hstep k]; exact mul_nonneg hq0 ih.2.1, ?_⟩
      rw [hstep k]
      calc q * V k ≤ q * V 0 :=
            mul_le_mul_of_nonneg_left ih.2.2 hq0
        _ ≤ V 0 := by
            nlinarith [(mul_nonneg (sub_nonneg.mpr hq1) hV0)]
