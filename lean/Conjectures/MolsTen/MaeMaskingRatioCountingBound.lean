import Mathlib

theorem Conjectures.MolsTen.MaeMaskingRatioCountingBound : (∀ (a b m : ℕ), m ≤ a * b → 0 < a → 0 < b → a * b - m + m = a * b ∧ (m : ℝ) / (a * b) ≤ 1 ∧ a * b - m ≤ a * b ∧ (4 * m = 3 * (a * b) → 4 * (a * b - m) = a * b)) := by
  intro a b m hm ha hb
  refine ⟨Nat.sub_add_cancel hm, ?_, Nat.sub_le _ _, ?_⟩
  · apply (div_le_one (by positivity : 0 < (a : ℝ) * b)).mpr
    exact_mod_cast hm
  · intro h
    omega
