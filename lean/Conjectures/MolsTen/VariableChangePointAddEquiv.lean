import Mathlib
open scoped Classical

theorem Conjectures.MolsTen.VariableChangePointAddEquiv : ∀ (K : Type) [Field K] [DecidableEq K] (W : WeierstrassCurve K) (c : WeierstrassCurve.VariableChange K), ∃ e : (c • W).toAffine.Point ≃+ W.toAffine.Point, e 0 = 0 ∧ ∀ (x y : K) (h : (c • W).toAffine.Nonsingular x y), ∃ h' : W.toAffine.Nonsingular ((c.u : K) ^ 2 * x + c.r) ((c.u : K) ^ 3 * y + c.s * (c.u : K) ^ 2 * x + c.t), e (WeierstrassCurve.Affine.Point.some x y h) = WeierstrassCurve.Affine.Point.some ((c.u : K) ^ 2 * x + c.r) ((c.u : K) ^ 3 * y + c.s * (c.u : K) ^ 2 * x + c.t) h' := by
  intro K _ _ W c
  have hinv : ∀ {v : Kˣ} {a b : K}, a = (v⁻¹ : Kˣ) * b → (v : K) * a = b :=
    fun {v} {a b} h => (v.inv_mul_eq_iff_eq_mul.mp h.symm).symm
  have hinvpow : ∀ {v : Kˣ} {n : ℕ} {a b : K}, a = (↑(v⁻¹) : K) ^ n * b → (v : K) ^ n * a = b :=
    fun {v} {n} {a b} h => ((v ^ n).inv_mul_eq_iff_eq_mul.mp h.symm).symm
  have hX : Function.Bijective (fun x : K => (c.u : K) ^ 2 * x + c.r) :=
    (Equiv.addRight c.r).bijective.comp (c.u ^ 2).mulLeft_bijective
  have hY : ∀ x : K, Function.Bijective
      (fun y : K => (c.u : K) ^ 3 * y + c.s * (c.u : K) ^ 2 * x + c.t) := fun x =>
    (Equiv.addRight c.t).bijective.comp
      ((Equiv.addRight _).bijective.comp (c.u ^ 3).mulLeft_bijective)
  have hneg : ∀ x y : K, W.toAffine.negY ((c.u : K) ^ 2 * x + c.r)
        ((c.u : K) ^ 3 * y + c.s * (c.u : K) ^ 2 * x + c.t) =
      (c.u : K) ^ 3 * (c • W).toAffine.negY x y + c.s * (c.u : K) ^ 2 * x + c.t := by
    intro x y
    simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine]
    linear_combination
      (c.u : K) ^ 2 * x * hinv (WeierstrassCurve.variableChange_a₁ W c)
      + hinvpow (WeierstrassCurve.variableChange_a₃ W c)
  have hpoly : ∀ x y : K, W.toAffine.polynomial.evalEval ((c.u : K) ^ 2 * x + c.r)
        ((c.u : K) ^ 3 * y + c.s * (c.u : K) ^ 2 * x + c.t) =
      (c.u : K) ^ 6 * (c • W).toAffine.polynomial.evalEval x y := by
    intro x y
    simp only [WeierstrassCurve.Affine.evalEval_polynomial, WeierstrassCurve.toAffine]
    linear_combination
      -(c.u : K) ^ 5 * x * y * hinv (WeierstrassCurve.variableChange_a₁ W c)
      + (c.u : K) ^ 4 * x ^ 2 * hinvpow (WeierstrassCurve.variableChange_a₂ W c)
      - (c.u : K) ^ 3 * y * hinvpow (WeierstrassCurve.variableChange_a₃ W c)
      + (c.u : K) ^ 2 * x * hinvpow (WeierstrassCurve.variableChange_a₄ W c)
      + hinvpow (WeierstrassCurve.variableChange_a₆ W c)
  have hpolyY : ∀ x y : K, W.toAffine.polynomialY.evalEval ((c.u : K) ^ 2 * x + c.r)
        ((c.u : K) ^ 3 * y + c.s * (c.u : K) ^ 2 * x + c.t) =
      (c.u : K) ^ 3 * (c • W).toAffine.polynomialY.evalEval x y := by
    intro x y
    have h := hneg x y
    simp only [WeierstrassCurve.Affine.evalEval_polynomialY,
      WeierstrassCurve.Affine.negY] at h ⊢
    linear_combination -h
  have hpolyX : ∀ x y : K, W.toAffine.polynomialX.evalEval ((c.u : K) ^ 2 * x + c.r)
        ((c.u : K) ^ 3 * y + c.s * (c.u : K) ^ 2 * x + c.t) =
      (c.u : K) ^ 3 * ((c.u : K) * (c • W).toAffine.polynomialX.evalEval x y -
        c.s * (c • W).toAffine.polynomialY.evalEval x y) := by
    intro x y
    simp only [WeierstrassCurve.Affine.evalEval_polynomialX,
      WeierstrassCurve.Affine.evalEval_polynomialY, WeierstrassCurve.toAffine]
    linear_combination
      2 * (c.u : K) ^ 2 * x * hinvpow (WeierstrassCurve.variableChange_a₂ W c)
      + hinvpow (WeierstrassCurve.variableChange_a₄ W c)
      - (c.u : K) ^ 2 * ((c.u : K) * y - c.s * x) *
        hinv (WeierstrassCurve.variableChange_a₁ W c)
      + c.s * hinvpow (WeierstrassCurve.variableChange_a₃ W c)
  have hns : ∀ x y : K, W.toAffine.Nonsingular ((c.u : K) ^ 2 * x + c.r)
        ((c.u : K) ^ 3 * y + c.s * (c.u : K) ^ 2 * x + c.t) ↔
      (c • W).toAffine.Nonsingular x y := by
    intro x y
    have heq : W.toAffine.Equation ((c.u : K) ^ 2 * x + c.r)
          ((c.u : K) ^ 3 * y + c.s * (c.u : K) ^ 2 * x + c.t) ↔
        (c • W).toAffine.Equation x y := by
      rw [WeierstrassCurve.Affine.Equation, hpoly x y,
        (c.u.isUnit.pow 6).mul_right_eq_zero]
      rfl
    rw [WeierstrassCurve.Affine.Nonsingular, heq, hpolyX x y, hpolyY x y,
      WeierstrassCurve.Affine.Nonsingular]
    simp only [ne_eq, (c.u.isUnit.pow 3).mul_right_eq_zero]
    by_cases h : (c • W).toAffine.polynomialY.evalEval x y = 0 <;> simp [h]
  have haddX : ∀ x x' l : K, W.toAffine.addX ((c.u : K) ^ 2 * x + c.r)
        ((c.u : K) ^ 2 * x' + c.r) ((c.u : K) * l + c.s) =
      (c.u : K) ^ 2 * (c • W).toAffine.addX x x' l + c.r := by
    intro x x' l
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine]
    linear_combination
      -(c.u : K) * l * hinv (WeierstrassCurve.variableChange_a₁ W c)
      + hinvpow (WeierstrassCurve.variableChange_a₂ W c)
  have haddY : ∀ x x' y l : K, W.toAffine.addY ((c.u : K) ^ 2 * x + c.r)
        ((c.u : K) ^ 2 * x' + c.r)
        ((c.u : K) ^ 3 * y + c.s * (c.u : K) ^ 2 * x + c.t) ((c.u : K) * l + c.s) =
      (c.u : K) ^ 3 * (c • W).toAffine.addY x x' y l +
        c.s * (c.u : K) ^ 2 * (c • W).toAffine.addX x x' l + c.t := by
    intro x x' y l
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negAddY,
      haddX x x' l, ← hneg]
    congr 1
    ring
  let f : (c • W).toAffine.Point → W.toAffine.Point := fun P => match P with
    | .zero => .zero
    | .some x y h => .some _ _ ((hns x y).mpr h)
  have hfzero : f 0 = 0 := rfl
  have hfsome : ∀ (x y : K) {h : (c • W).toAffine.Nonsingular x y},
      f (.some x y h) = .some ((c.u : K) ^ 2 * x + c.r)
        ((c.u : K) ^ 3 * y + c.s * (c.u : K) ^ 2 * x + c.t) ((hns x y).mpr h) :=
    fun x y => rfl
  have hbij : Function.Bijective f := by
    let eX : K ≃ K := Equiv.ofBijective _ hX
    let e : (K × K) ≃ (K × K) := eX.prodShear (fun x => Equiv.ofBijective _ (hY x))
    let e' : (c • W).toAffine.Point ≃ W.toAffine.Point :=
      (WeierstrassCurve.Affine.nonsingularPointEquiv _).trans
        ((e.subtypeEquiv (fun xy => (hns xy.1 xy.2).symm)).optionCongr.trans
          (WeierstrassCurve.Affine.nonsingularPointEquiv _).symm)
    have h : (e' : _ → _) = f := by
      funext P
      cases P <;> rfl
    rw [← h]
    exact e'.bijective
  have hslope : ∀ {x y x' y' : K}, (c • W).toAffine.Equation x y →
      (c • W).toAffine.Equation x' y' →
      ¬(x = x' ∧ y = (c • W).toAffine.negY x' y') →
      W.toAffine.slope ((c.u : K) ^ 2 * x + c.r) ((c.u : K) ^ 2 * x' + c.r)
          ((c.u : K) ^ 3 * y + c.s * (c.u : K) ^ 2 * x + c.t)
          ((c.u : K) ^ 3 * y' + c.s * (c.u : K) ^ 2 * x' + c.t) =
        (c.u : K) * (c • W).toAffine.slope x x' y y' + c.s := by
    intro x y x' y' h h' hne
    by_cases hx : x = x'
    · subst x'
      have hy : y ≠ (c • W).toAffine.negY x y' := fun e => hne ⟨rfl, e⟩
      obtain rfl := WeierstrassCurve.Affine.Y_eq_of_Y_ne h h' rfl hy
      have hd : (c • W).toAffine.polynomialY.evalEval x y ≠ 0 := by
        rw [show (c • W).toAffine.polynomialY.evalEval x y =
          y - (c • W).toAffine.negY x y by
            rw [WeierstrassCurve.Affine.evalEval_polynomialY,
              WeierstrassCurve.Affine.negY]; ring]
        exact sub_ne_zero.mpr hy
      rw [WeierstrassCurve.Affine.slope_of_Y_ne_eq_evalEval rfl (by
          rw [hneg]
          exact (hY x).1.ne hy),
        WeierstrassCurve.Affine.slope_of_Y_ne_eq_evalEval rfl hy,
        hpolyX, hpolyY]
      field_simp
      ring
    · rw [WeierstrassCurve.Affine.slope_of_X_ne (hX.1.ne hx),
        WeierstrassCurve.Affine.slope_of_X_ne hx,
        show ((c.u : K) ^ 2 * x + c.r) - ((c.u : K) ^ 2 * x' + c.r) =
          (c.u : K) ^ 2 * (x - x') by ring]
      have hne' := sub_ne_zero.mpr hx
      field_simp
      ring
  have hfadd : ∀ P Q : (c • W).toAffine.Point, f (P + Q) = f P + f Q := by
    intro P Q
    rcases P with _ | ⟨x, y, h⟩
    · rw [← WeierstrassCurve.Affine.Point.zero_def, hfzero, zero_add, zero_add]
    rcases Q with _ | ⟨x', y', h'⟩
    · rw [← WeierstrassCurve.Affine.Point.zero_def, hfzero, add_zero, add_zero]
    by_cases he : x = x' ∧ y = (c • W).toAffine.negY x' y'
    · obtain ⟨rfl, he⟩ := he
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl he, hfzero]
      simp only [hfsome]
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by rw [hneg, he])]
    have hne2 : ¬(((c.u : K) ^ 2 * x + c.r) = ((c.u : K) ^ 2 * x' + c.r) ∧
        ((c.u : K) ^ 3 * y + c.s * (c.u : K) ^ 2 * x + c.t) =
          W.toAffine.negY ((c.u : K) ^ 2 * x' + c.r)
            ((c.u : K) ^ 3 * y' + c.s * (c.u : K) ^ 2 * x' + c.t)) := by
      rw [hneg]
      rintro ⟨hx, hy⟩
      obtain rfl := hX.1 hx
      exact he ⟨rfl, (hY x).1 hy⟩
    rw [WeierstrassCurve.Affine.Point.add_some he]
    simp only [hfsome]
    rw [WeierstrassCurve.Affine.Point.add_some hne2,
      WeierstrassCurve.Affine.Point.some.injEq,
      hslope h.1 h'.1 he, haddX, haddY]
    exact ⟨rfl, rfl⟩
  let e : (c • W).toAffine.Point ≃+ W.toAffine.Point :=
    { Equiv.ofBijective f hbij with map_add' := hfadd }
  exact ⟨e, hfzero, fun x y h => ⟨(hns x y).mpr h, hfsome (h := h) x y⟩⟩
