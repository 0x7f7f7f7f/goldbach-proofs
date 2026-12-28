import Mathlib

theorem Conjectures.CenterManuscripts.JuniperValeLantern : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ (a : ℚ × ℚ × ℚ × ℚ × ℚ) (x y m : ℚ), (W a).toAffine.Equation x y → (2 * y + a.1 * x + a.2.2.1) ≠ 0 → (2 * y + a.1 * x + a.2.2.1) * m = (3 * x ^ 2 + 2 * a.2.1 * x + a.2.2.2.1 - a.1 * y) → (W a).toAffine.Equation (m ^ 2 + a.1 * m - a.2.1 - 2 * x) (y + m * ((m ^ 2 + a.1 * m - a.2.1 - 2 * x) - x)) ∧ (W a).toAffine.Equation (m ^ 2 + a.1 * m - a.2.1 - 2 * x) (- (y + m * ((m ^ 2 + a.1 * m - a.2.1 - 2 * x) - x)) - a.1 * (m ^ 2 + a.1 * m - a.2.1 - 2 * x) - a.2.2.1) ∧ ∀ m2 : ℚ, (2 * y + a.1 * x + a.2.2.1) * m2 = (3 * x ^ 2 + 2 * a.2.1 * x + a.2.2.2.1 - a.1 * y) → m2 = m) := by
  intro W a x y m h1 hne hm
  rw [WeierstrassCurve.Affine.equation_iff] at h1
  have h1e : y ^ 2 + a.1 * x * y + a.2.2.1 * y = x ^ 3 + a.2.1 * x ^ 2 + a.2.2.2.1 * x + a.2.2.2.2 := h1
  have hphi : ∀ t : ℚ, ((y + m * (t - x)) ^ 2 + a.1 * t * (y + m * (t - x)) + a.2.2.1 * (y + m * (t - x)) - t ^ 3 - a.2.1 * t ^ 2 - a.2.2.2.1 * t - a.2.2.2.2) = - (t - x) ^ 2 * (t - (m ^ 2 + a.1 * m - a.2.1 - 2 * x)) + (a.1 * m * x + a.1 * y - 2 * a.2.1 * x + a.2.2.1 * m - a.2.2.2.1 + 2 * m * y - 3 * x ^ 2) * (t - x) + (y ^ 2 + a.1 * x * y + a.2.2.1 * y - x ^ 3 - a.2.1 * x ^ 2 - a.2.2.2.1 * x - a.2.2.2.2) := by
    intro t
    ring
  have halpha0 : (a.1 * m * x + a.1 * y - 2 * a.2.1 * x + a.2.2.1 * m - a.2.2.2.1 + 2 * m * y - 3 * x ^ 2) = 0 := by linear_combination hm
  have hphiX := hphi (m ^ 2 + a.1 * m - a.2.1 - 2 * x)
  rw [halpha0] at hphiX
  have hline : (W a).toAffine.Equation (m ^ 2 + a.1 * m - a.2.1 - 2 * x) (y + m * ((m ^ 2 + a.1 * m - a.2.1 - 2 * x) - x)) := by
    rw [WeierstrassCurve.Affine.equation_iff]
    show (y + m * ((m ^ 2 + a.1 * m - a.2.1 - 2 * x) - x)) ^ 2 + a.1 * (m ^ 2 + a.1 * m - a.2.1 - 2 * x) * (y + m * ((m ^ 2 + a.1 * m - a.2.1 - 2 * x) - x)) + a.2.2.1 * (y + m * ((m ^ 2 + a.1 * m - a.2.1 - 2 * x) - x)) = (m ^ 2 + a.1 * m - a.2.1 - 2 * x) ^ 3 + a.2.1 * (m ^ 2 + a.1 * m - a.2.1 - 2 * x) ^ 2 + a.2.2.2.1 * (m ^ 2 + a.1 * m - a.2.1 - 2 * x) + a.2.2.2.2
    linear_combination hphiX + h1e
  have hline2 := hline
  rw [WeierstrassCurve.Affine.equation_iff] at hline2
  have hlinee : (y + m * ((m ^ 2 + a.1 * m - a.2.1 - 2 * x) - x)) ^ 2 + a.1 * (m ^ 2 + a.1 * m - a.2.1 - 2 * x) * (y + m * ((m ^ 2 + a.1 * m - a.2.1 - 2 * x) - x)) + a.2.2.1 * (y + m * ((m ^ 2 + a.1 * m - a.2.1 - 2 * x) - x)) = (m ^ 2 + a.1 * m - a.2.1 - 2 * x) ^ 3 + a.2.1 * (m ^ 2 + a.1 * m - a.2.1 - 2 * x) ^ 2 + a.2.2.2.1 * (m ^ 2 + a.1 * m - a.2.1 - 2 * x) + a.2.2.2.2 := hline2
  refine ⟨hline, ?_, ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff]
    show (- (y + m * ((m ^ 2 + a.1 * m - a.2.1 - 2 * x) - x)) - a.1 * (m ^ 2 + a.1 * m - a.2.1 - 2 * x) - a.2.2.1) ^ 2 + a.1 * (m ^ 2 + a.1 * m - a.2.1 - 2 * x) * (- (y + m * ((m ^ 2 + a.1 * m - a.2.1 - 2 * x) - x)) - a.1 * (m ^ 2 + a.1 * m - a.2.1 - 2 * x) - a.2.2.1) + a.2.2.1 * (- (y + m * ((m ^ 2 + a.1 * m - a.2.1 - 2 * x) - x)) - a.1 * (m ^ 2 + a.1 * m - a.2.1 - 2 * x) - a.2.2.1) = (m ^ 2 + a.1 * m - a.2.1 - 2 * x) ^ 3 + a.2.1 * (m ^ 2 + a.1 * m - a.2.1 - 2 * x) ^ 2 + a.2.2.2.1 * (m ^ 2 + a.1 * m - a.2.1 - 2 * x) + a.2.2.2.2
    linear_combination hlinee
  · intro m2 hm2
    exact mul_left_cancel₀ hne (hm2.trans hm.symm)
