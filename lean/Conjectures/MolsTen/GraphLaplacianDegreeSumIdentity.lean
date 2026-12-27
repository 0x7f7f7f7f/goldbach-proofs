import Mathlib

theorem Conjectures.MolsTen.GraphLaplacianDegreeSumIdentity : ∀ (n : ℕ) (A : Fin n → Fin n → ℝ) (M : ℝ), (∀ i j, 0 ≤ A i j) → (∀ i j, A i j ≤ M) → ∑ i, ∑ j, A i j = ∑ j, ∑ i, A i j ∧ (∀ i, ∑ j, A i j ≤ n * M) ∧ ∑ i, ∑ j, A i j ≤ n ^ 2 * M ∧ 0 ≤ ∑ i, ∑ j, A i j := by
  intro n A M hA0 hAM
  have hrow : ∀ i, ∑ j, A i j ≤ n * M := by
    intro i
    calc ∑ j, A i j ≤ ∑ _j : Fin n, M :=
          Finset.sum_le_sum (fun j _ => hAM i j)
      _ = n * M := by simp
  refine ⟨Finset.sum_comm, hrow, ?_,
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hA0 i j))⟩
  calc ∑ i, ∑ j, A i j ≤ ∑ _i : Fin n, n * M :=
        Finset.sum_le_sum (fun i _ => hrow i)
    _ = n ^ 2 * M := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
