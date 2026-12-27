import Mathlib

theorem Conjectures.CenterManuscripts.HilbertWeierstrassCoeff : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a : ℚ × ℚ × ℚ × ℚ × ℚ, (W a).b₂ = a.1 ^ 2 + 4 * a.2.1 ∧ (W a).b₄ = 2 * a.2.2.2.1 + a.1 * a.2.2.1 ∧ (W a).b₆ = a.2.2.1 ^ 2 + 4 * a.2.2.2.2 ∧ (W a).b₈ = a.1 ^ 2 * a.2.2.2.2 + 4 * a.2.1 * a.2.2.2.2 - a.1 * a.2.2.1 * a.2.2.2.1 + a.2.1 * a.2.2.1 ^ 2 - a.2.2.2.1 ^ 2) := by
  intro W a
  exact ⟨rfl, rfl, rfl, rfl⟩
