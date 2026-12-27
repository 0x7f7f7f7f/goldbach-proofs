import Mathlib

theorem Conjectures.MolsTen.FacilityLocationAssignmentCostBound : ∀ (n m : ℕ) (x d : Fin n → Fin m → ℝ) (M : ℝ), (∀ i j, 0 ≤ x i j) → (∀ i, ∑ j, x i j = 1) → (∀ i j, 0 ≤ d i j) → (∀ i j, d i j ≤ M) → ∑ i, ∑ j, x i j = n ∧ ∑ j, ∑ i, x i j = n ∧ 0 ≤ ∑ i, ∑ j, x i j * d i j ∧ ∑ i, ∑ j, x i j * d i j ≤ n * M ∧ ∑ i, ∑ j, x i j * (M - d i j) = n * M - ∑ i, ∑ j, x i j * d i j := by
  intro n m x d M hx0 hrow hd0 hdM
  have htot : ∑ i, ∑ j, x i j = n := by
    calc ∑ i, ∑ j, x i j = ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_congr rfl (fun i _ => hrow i)
      _ = n := by simp
  have hrowbound : ∀ i, ∑ j, x i j * d i j ≤ M := by
    intro i
    calc ∑ j, x i j * d i j ≤ ∑ j, x i j * M :=
          Finset.sum_le_sum (fun j _ =>
            mul_le_mul_of_nonneg_left (hdM i j) (hx0 i j))
      _ = M := by rw [← Finset.sum_mul, hrow i, one_mul]
  refine ⟨htot, ?_, Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
      (fun j _ => mul_nonneg (hx0 i j) (hd0 i j))), ?_, ?_⟩
  · calc ∑ j, ∑ i, x i j = ∑ i, ∑ j, x i j := Finset.sum_comm
      _ = n := htot
  · calc ∑ i, ∑ j, x i j * d i j ≤ ∑ _i : Fin n, M :=
          Finset.sum_le_sum (fun i _ => hrowbound i)
      _ = n * M := by simp
  · have h1 : ∑ i, ∑ j, x i j * (M - d i j)
        = ∑ i, ∑ j, (x i j * M - x i j * d i j) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [h1]
    simp only [Finset.sum_sub_distrib]
    congr 1
    calc ∑ i, ∑ j, x i j * M = ∑ i, M :=
          Finset.sum_congr rfl (fun i _ => by rw [← Finset.sum_mul, hrow i, one_mul])
      _ = n * M := by simp
