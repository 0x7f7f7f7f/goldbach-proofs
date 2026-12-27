import Mathlib

theorem Conjectures.MolsTen.OptimalTransportCouplingMarginalBound : ∀ (n m : ℕ) (P C : Fin n → Fin m → ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ) (M : ℝ), (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j, P i j = a i) → (∀ j, ∑ i, P i j = b j) → ∑ i, a i = 1 → (∀ i j, 0 ≤ C i j) → (∀ i j, C i j ≤ M) → ∑ i, ∑ j, P i j = 1 ∧ ∑ j, b j = 1 ∧ 0 ≤ ∑ i, ∑ j, P i j * C i j ∧ ∑ i, ∑ j, P i j * C i j ≤ M ∧ ∑ i, ∑ j, P i j * (u i + v j) = (∑ i, a i * u i) + ∑ j, b j * v j := by
  intro n m P C a b u v M hP hrow hcol ha hC0 hCM
  have htot : ∑ i, ∑ j, P i j = 1 := by
    calc ∑ i, ∑ j, P i j = ∑ i, a i :=
          Finset.sum_congr rfl (fun i _ => hrow i)
      _ = 1 := ha
  refine ⟨htot, ?_, Finset.sum_nonneg (fun i _ => Finset.sum_nonneg
      (fun j _ => mul_nonneg (hP i j) (hC0 i j))), ?_, ?_⟩
  · calc ∑ j, b j = ∑ j, ∑ i, P i j :=
          Finset.sum_congr rfl (fun j _ => (hcol j).symm)
      _ = ∑ i, ∑ j, P i j := Finset.sum_comm
      _ = 1 := htot
  · calc ∑ i, ∑ j, P i j * C i j ≤ ∑ i, ∑ j, P i j * M :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
            mul_le_mul_of_nonneg_left (hCM i j) (hP i j)))
      _ = ∑ i, (∑ j, P i j) * M :=
          Finset.sum_congr rfl (fun i _ => (Finset.sum_mul _ _ _).symm)
      _ = (∑ i, ∑ j, P i j) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [htot, one_mul]
  · have h1 : ∑ i, ∑ j, P i j * (u i + v j)
        = ∑ i, ∑ j, (P i j * u i + P i j * v j) :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    rw [h1]
    simp only [Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => by
        rw [← Finset.sum_mul, hrow i])
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => by
        rw [← Finset.sum_mul, hcol j])
