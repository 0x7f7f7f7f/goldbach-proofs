import Mathlib

theorem Conjectures.MolsTen.RsaExponentIdentity : ∀ (m e d phi k : ℕ), m ^ (e * d) = (m ^ e) ^ d ∧ m ^ (e * d) = m ^ (d * e) ∧ (e * d = 1 + k * phi → m ^ (e * d) = m * (m ^ phi) ^ k) := by
  intro m e d phi k
  refine ⟨by rw [pow_mul], by rw [mul_comm e d], fun h => ?_⟩
  rw [h, pow_add, pow_one, mul_comm k phi, pow_mul]
