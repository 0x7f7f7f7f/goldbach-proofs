import Mathlib

theorem Conjectures.MolsTen.BTreeOccupancyCountingBound : ∀ (k : ℕ) (a : Fin k → ℕ) (m : ℕ), (∀ i, m ≤ a i) → (∀ i, a i ≤ 2 * m) → k * m ≤ ∑ i, a i ∧ ∑ i, a i ≤ k * (2 * m) := by
  intro k a m hlow hhigh
  constructor
  · calc k * m = ∑ _i : Fin k, m := by
          simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => hlow i
  · calc ∑ i, a i ≤ ∑ _i : Fin k, 2 * m :=
          Finset.sum_le_sum fun i _ => hhigh i
      _ = k * (2 * m) := by
          simp [Finset.sum_const, smul_eq_mul]
