import Mathlib

theorem Conjectures.MolsTen.TransportationSupplyDemandIdentity : ∀ (n m : ℕ) (x : Fin n → Fin m → ℝ) (supply : Fin n → ℝ) (demand : Fin m → ℝ) (S : ℝ), (∀ i, ∑ j, x i j = supply i) → (∀ j, ∑ i, x i j = demand j) → (∀ i j, 0 ≤ x i j) → (∀ i, supply i ≤ S) → ∑ i, supply i = ∑ j, demand j ∧ 0 ≤ ∑ i, supply i ∧ ∑ i, supply i ≤ n * S := by
  intro n m x supply demand S hrow hcol hx hS
  have htotal : ∑ i, supply i = ∑ j, demand j := by
    calc ∑ i, supply i = ∑ i, ∑ j, x i j :=
          Finset.sum_congr rfl (fun i _ => (hrow i).symm)
      _ = ∑ j, ∑ i, x i j := Finset.sum_comm
      _ = ∑ j, demand j :=
          Finset.sum_congr rfl (fun j _ => hcol j)
  refine ⟨htotal, ?_, ?_⟩
  · apply Finset.sum_nonneg
    intro i _
    rw [← hrow i]
    exact Finset.sum_nonneg (fun j _ => hx i j)
  · calc ∑ i, supply i ≤ ∑ _i : Fin n, S :=
        Finset.sum_le_sum (fun i _ => hS i)
      _ = n * S := by simp
