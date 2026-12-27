import Mathlib

theorem Conjectures.MolsTen.LearningRateWarmupScheduleBound : ∀ (peak t T lr : ℝ), 0 < peak → 0 ≤ t → t ≤ T → 0 < T → lr = peak * t / T → 0 ≤ lr ∧ lr ≤ peak ∧ lr * T = peak * t ∧ (t = T → lr = peak) ∧ (t = 0 → lr = 0) := by
  intro peak t T lr hp ht htT hT hlr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hlr]; positivity
  · rw [hlr, div_le_iff₀ hT]; nlinarith
  · rw [hlr]; field_simp
  · intro h; rw [hlr, h]; field_simp
  · intro h; rw [hlr, h]; simp
