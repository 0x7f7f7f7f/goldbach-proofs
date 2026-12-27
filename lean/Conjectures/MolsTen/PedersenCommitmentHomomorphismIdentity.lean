import Mathlib

theorem Conjectures.MolsTen.PedersenCommitmentHomomorphismIdentity : ∀ (g h : ℝ) (m r m' r' : ℕ), g ≠ 0 → (g ^ m * h ^ r) * (g ^ m' * h ^ r') = g ^ (m + m') * h ^ (r + r') ∧ (g ^ m * h ^ r) / g ^ m = h ^ r ∧ g ^ 0 * h ^ 0 = 1 ∧ (g ^ m * h ^ r) ^ 2 = g ^ (2 * m) * h ^ (2 * r) := by
  intro g h m r m' r' hg
  refine ⟨?_, ?_, by simp, ?_⟩
  · rw [pow_add, pow_add]; ring
  · field_simp
  · rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m 2, mul_comm r 2]
