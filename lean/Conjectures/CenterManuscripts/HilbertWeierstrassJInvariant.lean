import Mathlib

theorem Conjectures.CenterManuscripts.HilbertWeierstrassJInvariant : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a : ℚ × ℚ × ℚ × ℚ × ℚ, (W a).c₄ ^ 3 / (W a).Δ = ((a.1 ^ 2 + 4 * a.2.1) ^ 2 - 24 * (2 * a.2.2.2.1 + a.1 * a.2.2.1)) ^ 3 / (- (a.1 ^ 2 + 4 * a.2.1) ^ 2 * (a.1 ^ 2 * a.2.2.2.2 + 4 * a.2.1 * a.2.2.2.2 - a.1 * a.2.2.1 * a.2.2.2.1 + a.2.1 * a.2.2.1 ^ 2 - a.2.2.2.1 ^ 2) - 8 * (2 * a.2.2.2.1 + a.1 * a.2.2.1) ^ 3 - 27 * (a.2.2.1 ^ 2 + 4 * a.2.2.2.2) ^ 2 + 9 * (a.1 ^ 2 + 4 * a.2.1) * (2 * a.2.2.2.1 + a.1 * a.2.2.1) * (a.2.2.1 ^ 2 + 4 * a.2.2.2.2))) := by
  intros
  constructor <;> (first | (norm_num; done) | (linarith; done) | (ring; done) | (omega; done) | (positivity; done) | (field_simp; ring; done) | (field_simp; done) | (simp_all; done))
