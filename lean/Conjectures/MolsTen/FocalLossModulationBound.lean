import Mathlib

theorem Conjectures.MolsTen.FocalLossModulationBound : ∀ (p : ℝ) (γ δ : ℕ), 0 < p → p ≤ 1 → γ ≤ δ → 0 ≤ (1 - p) ^ γ ∧ (1 - p) ^ γ ≤ 1 ∧ (1 - p) ^ γ * (-Real.log p) ≤ -Real.log p ∧ (1 - p) ^ δ ≤ (1 - p) ^ γ ∧ (p = 1 → (1 - p) ^ γ * (-Real.log p) = 0 ∨ γ = 0) := by
  intro p γ δ hp hp1 hγδ
  have hbase0 : (0 : ℝ) ≤ 1 - p := by linarith
  have hbase1 : (1 : ℝ) - p ≤ 1 := by linarith
  have hpow1 : (1 - p) ^ γ ≤ 1 := pow_le_one₀ hbase0 hbase1
  have hce : 0 ≤ -Real.log p := by
    have h := Real.log_nonpos hp.le hp1
    linarith
  refine ⟨pow_nonneg hbase0 γ, hpow1,
    mul_le_of_le_one_left hce hpow1,
    pow_le_pow_of_le_one hbase0 hbase1 hγδ, fun hp1' => ?_⟩
  left
  rw [hp1']
  simp
