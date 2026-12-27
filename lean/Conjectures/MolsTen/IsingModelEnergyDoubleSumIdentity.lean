import Mathlib

theorem Conjectures.MolsTen.IsingModelEnergyDoubleSumIdentity : ∀ (n : ℕ) (s : Fin n → ℝ), (∀ i, (s i) ^ 2 = 1) → ∑ i, ∑ j, s i * s j = (∑ i, s i) ^ 2 ∧ ∑ i, (s i) ^ 2 = n ∧ ∑ i, ∑ j, (s i * s j) ^ 2 = n ^ 2 ∧ (∑ i, s i) ^ 2 ≤ n ^ 2 := by
  intro n s hs
  have hpm : ∀ i, s i = 1 ∨ s i = -1 := fun i =>
    sq_eq_one_iff.mp (hs i)
  have hbound : -n ≤ ∑ i, s i ∧ ∑ i, s i ≤ n := by
    constructor
    · calc (-n : ℝ) = ∑ _i : Fin n, (-1 : ℝ) := by simp
        _ ≤ ∑ i, s i := Finset.sum_le_sum (fun i _ => by
            rcases hpm i with h | h <;> rw [h] <;> norm_num)
    · calc ∑ i, s i ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => by
            rcases hpm i with h | h <;> rw [h] <;> norm_num)
        _ = n := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sq, Finset.sum_mul_sum]
  · calc ∑ i, (s i) ^ 2 = ∑ _i : Fin n, (1 : ℝ) :=
        Finset.sum_congr rfl (fun i _ => hs i)
      _ = n := by simp
  · calc ∑ i, ∑ j, (s i * s j) ^ 2
        = ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [mul_pow, hs i, hs j, mul_one]
      _ = n ^ 2 := by simp [sq]
  · have hn : (0 : ℝ) ≤ n := by positivity
    nlinarith [hbound.1, hbound.2, hn]
