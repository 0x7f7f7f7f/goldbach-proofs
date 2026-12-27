import Mathlib

theorem Conjectures.MolsTen.HmmForwardAlgorithmDoubleSumIdentity : (∀ (n : ℕ) (alpha : Fin n → ℝ) (P : Fin n → Fin n → ℝ) (e : Fin n → ℝ), (∀ i, 0 ≤ alpha i) → ∑ i, alpha i = 1 → (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j, P i j = 1) → (∀ j, 0 ≤ e j) → (∀ j, e j ≤ 1) → ∑ j, ∑ i, alpha i * P i j = 1 ∧ ∑ j, (∑ i, alpha i * P i j) * e j ≤ 1 ∧ 0 ≤ ∑ j, (∑ i, alpha i * P i j) * e j ∧ (∀ j, (∑ i, alpha i * P i j) * e j ≤ ∑ i, alpha i * P i j) ∧ ∑ j, (∑ i, alpha i * P i j) * (1 - e j) = 1 - ∑ j, (∑ i, alpha i * P i j) * e j) := by
  intro n a P e ha h hp hP he hu
  have mass : ∑ j, ∑ i, a i * P i j = 1 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hP, mul_one, h]
  have pos (j) : 0 ≤ ∑ i, a i * P i j :=
    Finset.sum_nonneg fun i _ => mul_nonneg (ha i) (hp i j)
  have le (j) := mul_le_of_le_one_right (pos j) (hu j)
  refine ⟨mass, (Finset.sum_le_sum fun j _ => le j).trans_eq mass,
    Finset.sum_nonneg fun j _ => mul_nonneg (pos j) (he j), le, ?_⟩
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, mass]
