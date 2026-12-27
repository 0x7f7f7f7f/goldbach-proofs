import Mathlib

theorem Conjectures.MolsTen.RandomWalkStationaryDoubleSumIdentity : ∀ (n : ℕ) (pi : Fin n → ℝ) (P : Fin n → Fin n → ℝ), (∀ i, 0 ≤ pi i) → ∑ i, pi i = 1 → (∀ i j, 0 ≤ P i j) → (∀ i, ∑ j, P i j = 1) → ∑ j, ∑ i, pi i * P i j = 1 ∧ (∀ j, 0 ≤ ∑ i, pi i * P i j) ∧ (∀ j, ∑ i, pi i * P i j ≤ 1) ∧ ∑ j, (1 - ∑ i, pi i * P i j) = n - 1 := by
  intro n pi P hpi0 hpi hP0 hrow
  have htotal : ∑ j, ∑ i, pi i * P i j = 1 := by
    calc ∑ j, ∑ i, pi i * P i j = ∑ i, ∑ j, pi i * P i j :=
          Finset.sum_comm
      _ = ∑ i, pi i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.mul_sum, hrow i, mul_one]
      _ = 1 := hpi
  have hcol0 : ∀ j, 0 ≤ ∑ i, pi i * P i j := fun j =>
    Finset.sum_nonneg (fun i _ => mul_nonneg (hpi0 i) (hP0 i j))
  refine ⟨htotal, hcol0, ?_, ?_⟩
  · intro j
    have hle : ∑ i, pi i * P i j ≤ ∑ j, ∑ i, pi i * P i j :=
      Finset.single_le_sum (fun j _ => hcol0 j) (Finset.mem_univ j)
    rw [htotal] at hle
    exact hle
  · rw [Finset.sum_sub_distrib, htotal]
    simp
