import Mathlib

theorem Conjectures.MolsTen.VerifiableDelayRepeatedSquaringBound : ∀ (g : ℝ) (a b : ℕ), 0 < g → (g ^ (2 ^ a)) ^ (2 ^ b) = g ^ (2 ^ (a + b)) ∧ g ^ (2 ^ a) * g ^ (2 ^ b) = g ^ (2 ^ a + 2 ^ b) ∧ 2 ^ a ≤ 2 ^ (a + b) ∧ (g = 1 → g ^ (2 ^ a) = 1) := by
  intro g a b hg
  refine ⟨?_, (pow_add g _ _).symm,
    Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right a b), ?_⟩
  · rw [← pow_mul, ← pow_add]
  · intro h
    rw [h, one_pow]
