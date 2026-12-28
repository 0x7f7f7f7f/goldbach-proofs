import Mathlib

theorem Conjectures.CenterManuscripts.HilbertWeierstrassHalvingCubic : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a : ℚ × ℚ × ℚ × ℚ × ℚ, ∀ x : ℚ, 4 * x ^ 3 + (W a).b₂ * x ^ 2 + 2 * (W a).b₄ * x + (W a).b₆ = 4 * x ^ 3 + (a.1 ^ 2 + 4 * a.2.1) * x ^ 2 + 2 * (2 * a.2.2.2.1 + a.1 * a.2.2.1) * x + (a.2.2.1 ^ 2 + 4 * a.2.2.2.2)) := by
  intros
  constructor <;> (first | (norm_num; done) | (linarith; done) | (ring; done) | (omega; done) | (positivity; done) | (field_simp; ring; done) | (field_simp; done) | (simp_all; done))
