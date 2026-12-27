import Mathlib

theorem Conjectures.MolsTen.ErasureCodingParityCountingBound : ∀ (k m e : ℕ), 0 < k → e ≤ m → k ≤ k + m - e ∧ (k : ℝ) / (k + m) ≤ 1 ∧ (k + m : ℝ) / k = 1 + m / k ∧ e ≤ k + m := by
  intro k m e hk he
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨by omega, by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ m := by positivity
    push_cast
    linarith, by field_simp, by omega⟩
