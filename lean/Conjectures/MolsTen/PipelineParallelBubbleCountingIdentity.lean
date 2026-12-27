import Mathlib

theorem Conjectures.MolsTen.PipelineParallelBubbleCountingIdentity : ∀ (p m : ℝ), 1 ≤ p → 1 ≤ m → m / (m + p - 1) + (p - 1) / (m + p - 1) = 1 ∧ (p - 1 ≤ m → (1 : ℝ) / 2 ≤ m / (m + p - 1)) ∧ 0 < m / (m + p - 1) ∧ m / (m + p - 1) ≤ 1 := by
  intro p m hp hm
  have hden : 0 < m + p - 1 := by linarith
  refine ⟨by field_simp <;> ring, fun hle => ?_, by positivity, ?_⟩
  · rw [le_div_iff₀ hden]
    linarith [hle]
  · rw [div_le_one hden]
    linarith
