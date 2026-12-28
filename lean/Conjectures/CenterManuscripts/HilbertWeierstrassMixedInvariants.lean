import Mathlib

namespace Conjectures.CenterManuscripts

theorem HilbertWeierstrassMixedInvariants : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a : ℚ × ℚ × ℚ × ℚ × ℚ, (W a).c₄ = (W a).b₂ ^ 2 - 24 * (W a).b₄ ∧ (W a).c₆ = - (W a).b₂ ^ 3 + 36 * (W a).b₂ * (W a).b₄ - 216 * (W a).b₆) := by
  intro W a
  exact ⟨rfl, rfl⟩

end Conjectures.CenterManuscripts
