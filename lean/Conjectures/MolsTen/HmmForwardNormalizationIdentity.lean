import Mathlib

theorem Conjectures.MolsTen.HmmForwardNormalizationIdentity : ∀ (n : ℕ) (alpha : Fin n → ℝ) (A : Fin n → Fin n → ℝ) (emit : Fin n → ℝ), (∀ i, 0 ≤ alpha i) → (∀ i j, 0 ≤ A i j) → (∀ i, ∑ j, A i j = 1) → (∀ j, 0 ≤ emit j) → (∀ j, emit j ≤ 1) → ∑ j, (∑ i, alpha i * A i j) * emit j ≤ ∑ i, alpha i ∧ 0 ≤ ∑ j, (∑ i, alpha i * A i j) * emit j ∧ ((∀ j, emit j = 1) → ∑ j, (∑ i, alpha i * A i j) * emit j = ∑ i, alpha i) := by
  intro n alpha A emit halpha hA hrow hemit0 hemit1
  have hswap : ∑ j, ∑ i, alpha i * A i j = ∑ i, alpha i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, hrow i, mul_one]
  have hinner : ∀ j, 0 ≤ ∑ i, alpha i * A i j := fun j =>
    Finset.sum_nonneg (fun i _ => mul_nonneg (halpha i) (hA i j))
  refine ⟨?_, Finset.sum_nonneg (fun j _ => mul_nonneg (hinner j) (hemit0 j)), ?_⟩
  · calc ∑ j, (∑ i, alpha i * A i j) * emit j
        ≤ ∑ j, (∑ i, alpha i * A i j) * 1 :=
          Finset.sum_le_sum (fun j _ =>
            mul_le_mul_of_nonneg_left (hemit1 j) (hinner j))
      _ = ∑ i, alpha i := by simpa using hswap
  · intro he
    calc ∑ j, (∑ i, alpha i * A i j) * emit j
        = ∑ j, ∑ i, alpha i * A i j :=
          Finset.sum_congr rfl (fun j _ => by rw [he j, mul_one])
      _ = ∑ i, alpha i := hswap
