import Mathlib

namespace Conjectures.CenterManuscripts

theorem HilbertWeierstrassAuxiliaryRelation : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a : ℚ × ℚ × ℚ × ℚ × ℚ, 4 * (W a).b₈ = (W a).b₂ * (W a).b₆ - (W a).b₄ ^ 2) := by
  intro W a
  exact (W a).b_relation

end Conjectures.CenterManuscripts
