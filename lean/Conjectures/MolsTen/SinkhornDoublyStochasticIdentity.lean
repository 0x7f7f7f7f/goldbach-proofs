import Mathlib

theorem Conjectures.MolsTen.SinkhornDoublyStochasticIdentity : ∀ (n : ℕ) (A : Fin n → Fin n → ℝ), (∀ i, ∑ j, A i j = 1) → (∀ j, ∑ i, A i j = 1) → (∀ i j, 0 ≤ A i j) → ∑ i, ∑ j, A i j = n ∧ ∑ j, ∑ i, A i j = n ∧ ∀ i j, A i j ≤ 1 := by
  intro n A hrow hcol hA
  refine ⟨?_, ?_, ?_⟩
  · calc ∑ i, ∑ j, A i j = ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_congr rfl (fun i _ => hrow i)
      _ = n := by simp
  · calc ∑ j, ∑ i, A i j = ∑ _j : Fin n, (1 : ℝ) :=
        Finset.sum_congr rfl (fun j _ => hcol j)
      _ = n := by simp
  · intro i j
    have hle : A i j ≤ ∑ j, A i j :=
      Finset.single_le_sum (fun j _ => hA i j) (Finset.mem_univ j)
    rw [hrow i] at hle
    exact hle
