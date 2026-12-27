import Mathlib

theorem Conjectures.MolsTen.CountMinSketchCounterCountingBound : ∀ (w d : ℕ), 1 ≤ w → 1 ≤ d → 3 ≤ w → w * d = d * w ∧ d ≤ w * d ∧ w ≤ w * d ∧ (Real.exp 1 / w) * w = Real.exp 1 ∧ Real.exp 1 / w < 1 ∧ 0 < Real.exp 1 / w := by
  intro w d hw hd hw3
  have hwR : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  refine ⟨by ring, by
    calc d = 1 * d := by ring
      _ ≤ w * d := Nat.mul_le_mul_right d hw, by
    calc w = w * 1 := by ring
      _ ≤ w * d := Nat.mul_le_mul_left w hd,
    div_mul_cancel₀ _ (ne_of_gt hwR), ?_, by positivity⟩
  rw [div_lt_one hwR]
  have h := Real.exp_one_lt_d9
  have hw3R : (3 : ℝ) ≤ w := by exact_mod_cast hw3
  linarith
