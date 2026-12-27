import Mathlib

theorem Conjectures.MolsTen.GradientCheckpointingMemoryBound : ∀ (L s : ℝ), 0 < L → 0 < s → s * (L / s) = L ∧ 2 * Real.sqrt L ≤ s + L / s ∧ (s = Real.sqrt L → s + L / s = 2 * Real.sqrt L) ∧ 0 < L / s := by
  intro L s hL hs
  have hprod : s * (L / s) = L := mul_div_cancel₀ L (ne_of_gt hs)
  have hamgm : 2 * Real.sqrt L ≤ s + L / s := by
    have h := sq_nonneg (Real.sqrt s - Real.sqrt (L / s))
    rw [sub_sq, Real.sq_sqrt hs.le,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ L / s)] at h
    have hcross : Real.sqrt s * Real.sqrt (L / s) = Real.sqrt L := by
      rw [← Real.sqrt_mul hs.le, hprod]
    nlinarith [h, hcross]
  refine ⟨hprod, hamgm, fun hsL => ?_, by positivity⟩
  rw [hsL]
  have hsqrt : (0 : ℝ) < Real.sqrt L := Real.sqrt_pos.mpr hL
  field_simp
  rw [Real.sq_sqrt hL.le]
  ring
