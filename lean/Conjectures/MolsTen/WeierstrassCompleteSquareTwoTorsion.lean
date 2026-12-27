import Mathlib
open scoped Classical

theorem Conjectures.MolsTen.WeierstrassCompleteSquareTwoTorsion : ∀ (R : Type) [CommRing R] (W : WeierstrassCurve R) (x y : R), W.toAffine.polynomialY.evalEval x y = 2 * y + W.a₁ * x + W.a₃ ∧ 4 * W.toAffine.polynomial.evalEval x y = (2 * y + W.a₁ * x + W.a₃) ^ 2 - W.twoTorsionPolynomial.toPoly.eval x ∧ (IsRegular (4 : R) → (W.toAffine.Equation x y ↔ (2 * y + W.a₁ * x + W.a₃) ^ 2 = W.twoTorsionPolynomial.toPoly.eval x)) := by
  intro R _ W x y
  have hy : W.toAffine.polynomialY.evalEval x y = 2 * y + W.a₁ * x + W.a₃ := by
    simp [WeierstrassCurve.Affine.evalEval_polynomialY, WeierstrassCurve.toAffine]
  have hfour : 4 * W.toAffine.polynomial.evalEval x y =
      (2 * y + W.a₁ * x + W.a₃) ^ 2 - W.twoTorsionPolynomial.toPoly.eval x := by
    simp only [WeierstrassCurve.Affine.evalEval_polynomial,
      WeierstrassCurve.eval_toPoly_twoTorsionPolynomial, WeierstrassCurve.toAffine,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
    ring
  refine ⟨hy, hfour, ?_⟩
  intro h
  rw [WeierstrassCurve.Affine.Equation, ← h.left.mul_left_eq_zero_iff, hfour, sub_eq_zero]
