import Mathlib
open scoped Classical

theorem Conjectures.MolsTen.WeierstrassExistsChordDirectional : ∀ (K : Type) [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K) (x y u v : K), (h : W.Nonsingular x y) → (h' : W.Nonsingular u v) → WeierstrassCurve.Affine.Point.some x y h + WeierstrassCurve.Affine.Point.some u v h' ≠ 0 → ∃ l z t : K, ∃ hz : W.Nonsingular z t, -(WeierstrassCurve.Affine.Point.some x y h + WeierstrassCurve.Affine.Point.some u v h') = WeierstrassCurve.Affine.Point.some z t hz ∧ l ^ 2 = ((z + u) + x + W.a₂) - W.a₁ * l ∧ Polynomial.evalEval z t W.polynomialX + l * Polynomial.evalEval z t W.polynomialY = -((z - x) * (z - u)) ∧ Polynomial.evalEval x y W.polynomialX + l * Polynomial.evalEval x y W.polynomialY = -((x - u) * (x - z)) ∧ y - v = l * (x - u) := by
  intro K _ _ W x y u v h h' hne
  have hderiv : ∀ (a b m t : K),
      (Polynomial.derivative (W.addPolynomial a b m)).eval t =
        Polynomial.evalEval t (m * (t - a) + b) W.polynomialX +
          m * Polynomial.evalEval t (m * (t - a) + b) W.polynomialY := by
    intro a b m t
    rw [WeierstrassCurve.Affine.addPolynomial_eq, Cubic.toPoly]
    simp [WeierstrassCurve.Affine.evalEval_polynomialX,
      WeierstrassCurve.Affine.evalEval_polynomialY, Polynomial.derivative_pow]
    ring
  have hdir : ∀ {a b m s t : K},
      W.addPolynomial a b m =
        -((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C s) *
          (Polynomial.X - Polynomial.C t)) → ∀ r : K,
        Polynomial.evalEval r (m * (r - a) + b) W.polynomialX +
          m * Polynomial.evalEval r (m * (r - a) + b) W.polynomialY =
          -((r - a) * (r - s) + (r - a) * (r - t) + (r - s) * (r - t)) := by
    intro a b m s t hprod r
    rw [← hderiv a b m r, hprod]
    simp only [map_neg, Polynomial.derivative_mul, map_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, mul_one, Polynomial.eval_neg,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    ring
  have hv : ¬(x = u ∧ y = W.negY u v) :=
    fun ⟨hx, hy⟩ => hne (WeierstrassCurve.Affine.Point.add_of_Y_eq hx hy)
  let l := W.slope x u y v
  let z := W.addX x u l
  let t := W.negAddY x u y l
  have d := hdir (a := x) (b := y) (m := l) (s := u) (t := z)
    (WeierstrassCurve.Affine.addPolynomial_slope h.1 h'.1 hv)
  refine ⟨l, z, t, WeierstrassCurve.Affine.nonsingular_negAdd h h' hv, ?_, ?_, ?_, ?_, ?_⟩
  · rw [WeierstrassCurve.Affine.Point.add_some hv,
      WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨rfl, by rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY_negY]⟩
  · simp only [z, WeierstrassCurve.Affine.addX]
    ring
  · have h0 := d z
    simp only [sub_self, mul_zero, add_zero] at h0
    have ht : t = l * (z - x) + y := by
      simp only [t, WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addY,
        WeierstrassCurve.Affine.negY]
      ring
    rw [ht]
    exact h0
  · simpa only [sub_self, mul_zero, zero_mul, zero_add] using d x
  · by_cases hx : x = u
    · have hy := WeierstrassCurve.Affine.Y_eq_of_Y_ne h.1 h'.1 hx (fun hh => hv ⟨hx, hh⟩)
      rw [hy, hx, sub_self, sub_self, mul_zero]
    · dsimp [l]
      rw [WeierstrassCurve.Affine.slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
