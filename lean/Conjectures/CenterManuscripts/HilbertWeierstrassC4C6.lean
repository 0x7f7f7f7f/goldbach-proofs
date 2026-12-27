import Mathlib

theorem Conjectures.CenterManuscripts.HilbertWeierstrassC4C6 : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a : ℚ × ℚ × ℚ × ℚ × ℚ, (W a).c₄ = (a.1 ^ 2 + 4 * a.2.1) ^ 2 - 24 * (2 * a.2.2.2.1 + a.1 * a.2.2.1) ∧ (W a).c₆ = - (a.1 ^ 2 + 4 * a.2.1) ^ 3 + 36 * (a.1 ^ 2 + 4 * a.2.1) * (2 * a.2.2.2.1 + a.1 * a.2.2.1) - 216 * (a.2.2.1 ^ 2 + 4 * a.2.2.2.2)) := by
  intro W a
  exact ⟨rfl, rfl⟩
