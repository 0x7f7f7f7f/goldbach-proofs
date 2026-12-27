import Mathlib

theorem Conjectures.MolsTen.SchnorrSignatureVerificationIdentity : ∀ (g : ℝ) (x r c : ℕ), g ≠ 0 → g ^ (r + c * x) = g ^ r * (g ^ x) ^ c ∧ g ^ (r + c * x) / g ^ r = (g ^ x) ^ c ∧ (c = 0 → g ^ (r + c * x) = g ^ r) ∧ g ^ (r + 1 * x) = g ^ r * g ^ x := by
  intro g x r c hg
  have hid : g ^ (r + c * x) = g ^ r * (g ^ x) ^ c := by
    rw [pow_add, ← pow_mul, mul_comm x c]
  refine ⟨hid, ?_, fun h => by simp [h], by simp [pow_add]⟩
  rw [hid]
  field_simp
