import Mathlib

theorem Conjectures.MolsTen.TensorParallelShardCountingBound : ∀ (p s d : ℕ), 0 < p → d = p * s → s ≤ d ∧ p * (s * d) = d * d ∧ (p * (s * d)) / p = s * d ∧ s * d ≤ d * d := by
  intro p s d hp hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hd]; exact Nat.le_mul_of_pos_left s hp
  · rw [hd]; ring
  · exact Nat.mul_div_cancel_left _ hp
  · have h1 : s ≤ d := by rw [hd]; exact Nat.le_mul_of_pos_left s hp
    exact Nat.mul_le_mul_right d h1
