import Mathlib

theorem Conjectures.MolsTen.CarnotEfficiencyBound : ∀ (Th Tc Qh : ℝ), 0 < Tc → Tc < Th → 0 < Qh → 0 < 1 - Tc / Th ∧ 1 - Tc / Th < 1 ∧ Qh - Qh * Tc / Th = (1 - Tc / Th) * Qh ∧ (Qh * Tc / Th) / Qh + (1 - Tc / Th) = 1 := by
  intro Th Tc Qh hTc hlt hQ
  have hTh : 0 < Th := lt_trans hTc hlt
  have hfrac : Tc / Th < 1 := by
    rw [div_lt_one hTh]; exact hlt
  have hfrac0 : 0 < Tc / Th := by positivity
  refine ⟨by linarith, by linarith, by field_simp <;> ring, by field_simp <;> ring⟩
