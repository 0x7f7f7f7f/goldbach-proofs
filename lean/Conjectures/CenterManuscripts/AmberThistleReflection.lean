import Mathlib

theorem Conjectures.CenterManuscripts.AmberThistleReflection : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a : ℚ × ℚ × ℚ × ℚ × ℚ, ∀ x y : ℚ, (W a).toAffine.negY x y = -y - a.1 * x - a.2.2.1 ∧ (W a).toAffine.negY x ((W a).toAffine.negY x y) = y ∧ ((W a).toAffine.Equation x y → (W a).toAffine.Equation x (-y - a.1 * x - a.2.2.1))) := by
  intro W a x y
  refine ⟨rfl, ?_, ?_⟩
  · show -(-y - a.1 * x - a.2.2.1) - a.1 * x - a.2.2.1 = y
    ring
  · intro h
    have h2 := ((W a).toAffine.equation_iff x y).mp h
    apply ((W a).toAffine.equation_iff x (-y - a.1 * x - a.2.2.1)).mpr
    have hid : (-y - a.1 * x - a.2.2.1) ^ 2 + a.1 * x * (-y - a.1 * x - a.2.2.1) + a.2.2.1 * (-y - a.1 * x - a.2.2.1) = y ^ 2 + a.1 * x * y + a.2.2.1 * y := by ring
    rw [hid]
    exact h2
