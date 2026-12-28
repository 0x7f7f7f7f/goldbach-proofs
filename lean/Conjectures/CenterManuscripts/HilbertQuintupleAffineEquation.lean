import Mathlib

namespace Conjectures.CenterManuscripts

theorem HilbertQuintupleAffineEquation : (let W := fun a : ℚ × ℚ × ℚ × ℚ × ℚ => (⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩ : WeierstrassCurve ℚ); ∀ a : ℚ × ℚ × ℚ × ℚ × ℚ, ∀ x y : ℚ, (W a).toAffine.Equation x y ↔ y ^ 2 + a.1 * x * y + a.2.2.1 * y = x ^ 3 + a.2.1 * x ^ 2 + a.2.2.2.1 * x + a.2.2.2.2) := by
  intro W a x y
  simpa using (W a).toAffine.equation_iff x y

end Conjectures.CenterManuscripts
