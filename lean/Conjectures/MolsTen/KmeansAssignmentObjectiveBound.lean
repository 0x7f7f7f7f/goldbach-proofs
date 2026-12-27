import Mathlib

theorem Conjectures.MolsTen.KmeansAssignmentObjectiveBound : ∀ (n k : ℕ) (w d : Fin n → Fin k → ℝ) (M : ℝ), (∀ i t, 0 ≤ w i t) → (∀ i, ∑ t, w i t = 1) → (∀ i t, 0 ≤ d i t) → (∀ i t, d i t ≤ M) → 0 ≤ ∑ i, ∑ t, w i t * d i t ∧ ∑ i, ∑ t, w i t * d i t ≤ n * M ∧ ∑ i, ∑ t, w i t * d i t = ∑ t, ∑ i, w i t * d i t ∧ ∑ t, ∑ i, w i t = n := by
  intro n k w d M hw0 hrow hd0 hdM
  have hrowbound : ∀ i, ∑ t, w i t * d i t ≤ M := by
    intro i
    calc ∑ t, w i t * d i t ≤ ∑ t, w i t * M :=
          Finset.sum_le_sum (fun t _ =>
            mul_le_mul_of_nonneg_left (hdM i t) (hw0 i t))
      _ = M := by rw [← Finset.sum_mul, hrow i, one_mul]
  refine ⟨Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun t _ =>
      mul_nonneg (hw0 i t) (hd0 i t))), ?_, Finset.sum_comm, ?_⟩
  · calc ∑ i, ∑ t, w i t * d i t ≤ ∑ _i : Fin n, M :=
          Finset.sum_le_sum (fun i _ => hrowbound i)
      _ = n * M := by simp
  · calc ∑ t, ∑ i, w i t = ∑ i, ∑ t, w i t := Finset.sum_comm
      _ = n := by
          calc ∑ i, ∑ t, w i t = ∑ _i : Fin n, (1 : ℝ) :=
                Finset.sum_congr rfl (fun i _ => hrow i)
            _ = n := by simp
