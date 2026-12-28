import Mathlib

theorem Conjectures.CenterManuscripts.HilbertWeierstrassDiscriminantAuxiliary : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a : ℚ × ℚ × ℚ × ℚ × ℚ, (W a).Δ = - (W a).b₂ ^ 2 * (W a).b₈ - 8 * (W a).b₄ ^ 3 - 27 * (W a).b₆ ^ 2 + 9 * (W a).b₂ * (W a).b₄ * (W a).b₆) := by
  intros
  constructor <;> (first | (norm_num; done) | (linarith; done) | (ring; done) | (omega; done) | (positivity; done) | (field_simp; ring; done) | (field_simp; done) | (simp_all; done))
