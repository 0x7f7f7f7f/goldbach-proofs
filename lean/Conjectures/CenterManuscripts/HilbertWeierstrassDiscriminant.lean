import Mathlib

theorem Conjectures.CenterManuscripts.HilbertWeierstrassDiscriminant : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a : ℚ × ℚ × ℚ × ℚ × ℚ, (W a).Δ = - (a.1 ^ 2 + 4 * a.2.1) ^ 2 * (a.1 ^ 2 * a.2.2.2.2 + 4 * a.2.1 * a.2.2.2.2 - a.1 * a.2.2.1 * a.2.2.2.1 + a.2.1 * a.2.2.1 ^ 2 - a.2.2.2.1 ^ 2) - 8 * (2 * a.2.2.2.1 + a.1 * a.2.2.1) ^ 3 - 27 * (a.2.2.1 ^ 2 + 4 * a.2.2.2.2) ^ 2 + 9 * (a.1 ^ 2 + 4 * a.2.1) * (2 * a.2.2.2.1 + a.1 * a.2.2.1) * (a.2.2.1 ^ 2 + 4 * a.2.2.2.2)) := by
  intro W a
  rfl
