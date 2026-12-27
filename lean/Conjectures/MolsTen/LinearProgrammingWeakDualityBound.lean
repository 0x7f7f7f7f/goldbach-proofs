import Mathlib

theorem Conjectures.MolsTen.LinearProgrammingWeakDualityBound : ∀ (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (c x : Fin n → ℝ) (y : Fin m → ℝ), (∀ i, 0 ≤ x i) → (∀ j, 0 ≤ y j) → (∀ j, ∑ i, A j i * x i ≤ b j) → (∀ i, c i ≤ ∑ j, y j * A j i) → ∑ i, c i * x i ≤ ∑ i, (∑ j, y j * A j i) * x i ∧ ∑ i, (∑ j, y j * A j i) * x i = ∑ j, ∑ i, y j * A j i * x i ∧ ∑ i, c i * x i ≤ ∑ j, y j * b j := by
  intro m n A b c x y hx hy hprimal hdual
  have hstep1 : ∑ i, c i * x i ≤
      ∑ i, (∑ j, y j * A j i) * x i :=
    Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (hdual i) (hx i))
  have hstep2 : ∑ i, (∑ j, y j * A j i) * x i =
      ∑ j, ∑ i, y j * A j i * x i := by
    calc ∑ i, (∑ j, y j * A j i) * x i
        = ∑ i, ∑ j, y j * A j i * x i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_mul]
      _ = ∑ j, ∑ i, y j * A j i * x i := Finset.sum_comm
  have hstep3 : ∑ j, ∑ i, y j * A j i * x i ≤ ∑ j, y j * b j := by
    apply Finset.sum_le_sum
    intro j _
    have heq : ∑ i, y j * A j i * x i =
        y j * ∑ i, A j i * x i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (hprimal j) (hy j)
  refine ⟨hstep1, hstep2, ?_⟩
  calc ∑ i, c i * x i ≤ ∑ i, (∑ j, y j * A j i) * x i := hstep1
    _ = ∑ j, ∑ i, y j * A j i * x i := hstep2
    _ ≤ ∑ j, y j * b j := hstep3
