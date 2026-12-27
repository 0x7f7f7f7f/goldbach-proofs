import Mathlib
open scoped Classical

theorem Conjectures.MolsTen.WeierstrassChordPolynomialProdIff : ∀ (R : Type) [CommRing R] (W : WeierstrassCurve.Affine R) (x y l u z : R), (W.addPolynomial x y l = -((Polynomial.X - Polynomial.C x) * (Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C z)) ↔ W.Equation x y ∧ W.addX x u l = z ∧ Polynomial.evalEval x y W.polynomialX + l * Polynomial.evalEval x y W.polynomialY = -((x - u) * (x - z))) ∧ (W.addPolynomial x y l = -((Polynomial.X - Polynomial.C x) * (Polynomial.X - Polynomial.C u) * (Polynomial.X - Polynomial.C z)) → ∀ r : R, Polynomial.evalEval r (l * (r - x) + y) W.polynomialX + l * Polynomial.evalEval r (l * (r - x) + y) W.polynomialY = -((r - x) * (r - u) + (r - x) * (r - z) + (r - u) * (r - z))) := by
  intro R _ W x y l u z
  have hderiv : ∀ (a b m t : R),
      (Polynomial.derivative (W.addPolynomial a b m)).eval t =
        Polynomial.evalEval t (m * (t - a) + b) W.polynomialX +
          m * Polynomial.evalEval t (m * (t - a) + b) W.polynomialY := by
    intro a b m t
    rw [WeierstrassCurve.Affine.addPolynomial_eq, Cubic.toPoly]
    simp [WeierstrassCurve.Affine.evalEval_polynomialX,
      WeierstrassCurve.Affine.evalEval_polynomialY, Polynomial.derivative_pow]
    ring
  constructor
  · rw [WeierstrassCurve.Affine.addPolynomial_eq, neg_inj,
      Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective,
      Cubic.mk.injEq, WeierstrassCurve.Affine.equation_iff,
      WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.evalEval_polynomialX,
      WeierstrassCurve.Affine.evalEval_polynomialY]
    constructor
    · rintro ⟨-, hb, hc, hd⟩
      refine ⟨?_, ?_, ?_⟩
      · linear_combination -x ^ 2 * hb - x * hc - hd
      · linear_combination -hb
      · linear_combination -2 * x * hb - hc
    · rintro ⟨he, hsum, hd⟩
      refine ⟨rfl, ?_, ?_, ?_⟩
      · linear_combination -hsum
      · linear_combination 2 * x * hsum - hd
      · linear_combination -he + x * hd - x ^ 2 * hsum
  · intro h r
    rw [← hderiv x y l r, h]
    simp only [map_neg, Polynomial.derivative_mul, map_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, mul_one, Polynomial.eval_neg,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    ring
