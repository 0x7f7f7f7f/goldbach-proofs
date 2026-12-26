import Mathlib

theorem Conjectures.MolsTen.WolfeLineSearchCertificate : ∀ (f0 f c1 c2 α g gnew : ℝ), 0 < c1 → c1 < c2 → c2 < 1 → 0 < α → g < 0 → f ≤ f0 + c1 * α * g → c2 * g ≤ gnew → f < f0 ∧ -c1 * α * g ≤ f0 - f ∧ (1 - c2) * (-g) ≤ gnew - g := by
  intro f0 f c1 c2 α g gnew hc1 hc12 hc2 hα hg hdec hcurv
  have hprod : c1 * α * g < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hc1 hα) hg
  refine ⟨by linarith, by linarith, by linarith⟩
