import Mathlib

/- Adapted and modified for the p-adic minimal model index theorem.
OpenAI math, Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
https://github.com/openai/math/tree/5fb5af031f96140e0879663415a68e2969072960/lean/OAI
AlgebraicGeometry/EllipticCurve/VariableChange/{Affine,Additive}
ArithmeticGeometry/WeierstrassCurve/IntegralEquation/{Minimal,LocalFactors,ReductionIndex}
-/
open WeierstrassCurve

namespace TamAffine

section

section Coordinates

variable {R : Type*} [CommRing R] (c : WeierstrassCurve.VariableChange R)



def applyX (x : R) : R := (c.u : R) ^ 2 * x + c.r

def applyY (x y : R) : R := (c.u : R) ^ 3 * y + c.s * (c.u : R) ^ 2 * x + c.t

def applySlope (l : R) : R := (c.u : R) * l + c.s

end Coordinates

section Mapping

variable {R S : Type*} [CommRing R] [CommRing S] (c : WeierstrassCurve.VariableChange R)
  (f : R →+* S)

theorem map_applyX (x : R) : f (applyX c x) = applyX (c.map f) (f x) := by
  simp [applyX]

theorem map_applyY (x y : R) : f (applyY c x y) = applyY (c.map f) (f x) (f y) := by
  simp [applyY]

theorem map_applySlope (l : R) : f (applySlope c l) = applySlope (c.map f) (f l) := by
  simp [applySlope]

end Mapping

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R) (c : WeierstrassCurve.VariableChange R)



theorem bijective_applyX : Function.Bijective (applyX c) :=
  (Equiv.addRight c.r).bijective.comp (c.u ^ 2).mulLeft_bijective

theorem bijective_applyY (x : R) : Function.Bijective (applyY c x) :=
  (Equiv.addRight c.t).bijective.comp
    ((Equiv.addRight _).bijective.comp (c.u ^ 3).mulLeft_bijective)

private theorem mul_of_eq_inv_mul {v : Rˣ} {a b : R}
    (h : a = (v⁻¹ : Rˣ) * b) : (v : R) * a = b := by
  exact (v.inv_mul_eq_iff_eq_mul.mp h.symm).symm

theorem neg_applySlope (l : R) :
    -applySlope c l - W.a₁ = applySlope c (-l - (c • W).a₁) := by
  unfold applySlope
  linear_combination mul_of_eq_inv_mul (variableChange_a₁ W c)

private theorem mul_of_eq_inv_pow_mul {v : Rˣ} {n : ℕ} {a b : R}
    (h : a = (↑(v⁻¹) : R) ^ n * b) : (v : R) ^ n * a = b := by
  exact ((v ^ n).inv_mul_eq_iff_eq_mul.mp h.symm).symm

theorem evalEval_polynomial (x y : R) :
    W.toAffine.polynomial.evalEval (applyX c x) (applyY c x y) =
      (c.u : R) ^ 6 * (c • W).toAffine.polynomial.evalEval x y := by
  simp only [Affine.evalEval_polynomial, applyX, applyY, toAffine]
  linear_combination
    -(c.u : R) ^ 5 * x * y * mul_of_eq_inv_mul (variableChange_a₁ W c)
    + (c.u : R) ^ 4 * x ^ 2 * mul_of_eq_inv_pow_mul (variableChange_a₂ W c)
    - (c.u : R) ^ 3 * y * mul_of_eq_inv_pow_mul (variableChange_a₃ W c)
    + (c.u : R) ^ 2 * x * mul_of_eq_inv_pow_mul (variableChange_a₄ W c)
    + mul_of_eq_inv_pow_mul (variableChange_a₆ W c)

theorem equation_iff (x y : R) :
    W.toAffine.Equation (applyX c x) (applyY c x y) ↔ (c • W).toAffine.Equation x y := by
  rw [Affine.Equation, evalEval_polynomial, (c.u.isUnit.pow 6).mul_right_eq_zero]
  rfl

theorem negY_applyY (x y : R) :
    W.toAffine.negY (applyX c x) (applyY c x y) =
      applyY c x ((c • W).toAffine.negY x y) := by
  simp only [Affine.negY, applyX, applyY, toAffine]
  linear_combination
    (c.u : R) ^ 2 * x * mul_of_eq_inv_mul (variableChange_a₁ W c)
    + mul_of_eq_inv_pow_mul (variableChange_a₃ W c)

theorem evalEval_polynomialY (x y : R) :
    W.toAffine.polynomialY.evalEval (applyX c x) (applyY c x y) =
      (c.u : R) ^ 3 * (c • W).toAffine.polynomialY.evalEval x y := by
  have h := negY_applyY W c x y
  simp only [Affine.evalEval_polynomialY, Affine.negY, applyX, applyY] at h ⊢
  linear_combination -h

theorem evalEval_polynomialX (x y : R) :
    W.toAffine.polynomialX.evalEval (applyX c x) (applyY c x y) =
      (c.u : R) ^ 3 * ((c.u : R) * (c • W).toAffine.polynomialX.evalEval x y -
        c.s * (c • W).toAffine.polynomialY.evalEval x y) := by
  simp only [Affine.evalEval_polynomialX, Affine.evalEval_polynomialY, applyX, applyY, toAffine]
  linear_combination
    2 * (c.u : R) ^ 2 * x * mul_of_eq_inv_pow_mul (variableChange_a₂ W c)
    + mul_of_eq_inv_pow_mul (variableChange_a₄ W c)
    - (c.u : R) ^ 2 * ((c.u : R) * y - c.s * x) * mul_of_eq_inv_mul (variableChange_a₁ W c)
    + c.s * mul_of_eq_inv_pow_mul (variableChange_a₃ W c)

theorem nonsingular_iff (x y : R) :
    W.toAffine.Nonsingular (applyX c x) (applyY c x y) ↔
      (c • W).toAffine.Nonsingular x y := by
  rw [Affine.Nonsingular, equation_iff, evalEval_polynomialX, evalEval_polynomialY,
    Affine.Nonsingular]
  simp only [ne_eq, (c.u.isUnit.pow 3).mul_right_eq_zero]
  by_cases h : (c • W).toAffine.polynomialY.evalEval x y = 0 <;> simp [h]

theorem addX_applyX (x x' ℓ : R) :
    W.toAffine.addX (applyX c x) (applyX c x') ((c.u : R) * ℓ + c.s) =
      applyX c ((c • W).toAffine.addX x x' ℓ) := by
  simp only [Affine.addX, applyX, toAffine]
  linear_combination
    -(c.u : R) * ℓ * mul_of_eq_inv_mul (variableChange_a₁ W c)
    + mul_of_eq_inv_pow_mul (variableChange_a₂ W c)

theorem addY_applyY (x x' y ℓ : R) :
    W.toAffine.addY (applyX c x) (applyX c x') (applyY c x y) ((c.u : R) * ℓ + c.s) =
      applyY c ((c • W).toAffine.addX x x' ℓ) ((c • W).toAffine.addY x x' y ℓ) := by
  rw [Affine.addY, Affine.addY, Affine.negAddY, Affine.negAddY, addX_applyX, ← negY_applyY]
  congr 1
  unfold applyX applyY
  ring

noncomputable def affineEquiv : (R × R) ≃ (R × R) :=
  (Equiv.ofBijective _ (bijective_applyX c)).prodShear
    (fun x => Equiv.ofBijective _ (bijective_applyY c x))

def mapPoint : (c • W).toAffine.Point → W.toAffine.Point
  | .zero => .zero
  | .some x y h => .some _ _ ((nonsingular_iff W c x y).mpr h)

theorem bijective_mapPoint : Function.Bijective (mapPoint W c) := by
  let e : (c • W).toAffine.Point ≃ W.toAffine.Point :=
    (Affine.nonsingularPointEquiv _).trans <|
      ((affineEquiv c).subtypeEquiv
        (fun xy => (nonsingular_iff W c xy.1 xy.2).symm)).optionCongr.trans
          (Affine.nonsingularPointEquiv _).symm
  have h : (e : _ → _) = mapPoint W c := by funext P; cases P <;> rfl
  rw [← h]
  exact e.bijective

noncomputable def pointEquiv : (c • W).toAffine.Point ≃ W.toAffine.Point :=
  Equiv.ofBijective _ (bijective_mapPoint W c)

@[simp] theorem pointEquiv_zero : pointEquiv W c .zero = .zero := rfl

@[simp] theorem pointEquiv_some {x y : R} (h : (c • W).toAffine.Nonsingular x y) :
    pointEquiv W c (.some x y h) =
      .some (applyX c x) (applyY c x y) ((nonsingular_iff W c x y).mpr h) :=
  rfl

@[simp] theorem card_point_smul :
    Nat.card (c • W).toAffine.Point = Nat.card W.toAffine.Point :=
  Nat.card_congr (pointEquiv W c)

end

end TamAffine

namespace TamAffine

noncomputable section

open WeierstrassCurve

section GroupLaw

variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K)
  (c : WeierstrassCurve.VariableChange K)

theorem slope_applyY {x y x' y' : K}
    (h : (c • W).toAffine.Equation x y) (h' : (c • W).toAffine.Equation x' y')
    (hne : ¬(x = x' ∧ y = (c • W).toAffine.negY x' y')) :
    W.toAffine.slope (applyX c x) (applyX c x') (applyY c x y) (applyY c x' y') =
      (c.u : K) * (c • W).toAffine.slope x x' y y' + c.s := by
  by_cases hx : x = x'
  · subst x'
    have hy : y ≠ (c • W).toAffine.negY x y' := fun e => hne ⟨rfl, e⟩
    obtain rfl := Affine.Y_eq_of_Y_ne h h' rfl hy
    have hd : (c • W).toAffine.polynomialY.evalEval x y ≠ 0 := by
      rw [show (c • W).toAffine.polynomialY.evalEval x y =
        y - (c • W).toAffine.negY x y by rw [Affine.evalEval_polynomialY, Affine.negY]; ring]
      exact sub_ne_zero.mpr hy
    rw [Affine.slope_of_Y_ne_eq_evalEval rfl (by
        rw [negY_applyY]
        exact (bijective_applyY c _).1.ne hy),
      Affine.slope_of_Y_ne_eq_evalEval rfl hy, evalEval_polynomialX, evalEval_polynomialY]
    field_simp
    ring
  · rw [Affine.slope_of_X_ne ((bijective_applyX c).1.ne hx), Affine.slope_of_X_ne hx,
      show applyX c x - applyX c x' = (c.u : K) ^ 2 * (x - x') by unfold applyX; ring]
    have := sub_ne_zero.mpr hx
    unfold applyY
    field_simp
    ring

theorem pointEquiv_add (P Q : (c • W).toAffine.Point) :
    pointEquiv W c (P + Q) = pointEquiv W c P + pointEquiv W c Q := by
  have hz : pointEquiv W c 0 = 0 := rfl
  rcases P with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, hz, zero_add, zero_add]
  rcases Q with _ | ⟨x', y', h'⟩
  · rw [← Affine.Point.zero_def, hz, add_zero, add_zero]
  by_cases he : x = x' ∧ y = (c • W).toAffine.negY x' y'
  · obtain ⟨rfl, he⟩ := he
    rw [Affine.Point.add_of_Y_eq rfl he, hz, pointEquiv_some, pointEquiv_some,
      Affine.Point.add_of_Y_eq rfl (by rw [negY_applyY, he])]
  rw [Affine.Point.add_some he, pointEquiv_some, pointEquiv_some, pointEquiv_some,
    Affine.Point.add_some, Affine.Point.some.injEq,
    slope_applyY W c h.1 h'.1 he, addX_applyX, addY_applyY]
  · exact ⟨rfl, rfl⟩
  · rw [negY_applyY]
    rintro ⟨hx, hy⟩
    obtain rfl := (bijective_applyX c).1 hx
    exact he ⟨rfl, (bijective_applyY c _).1 hy⟩

def pointAddEquiv : (c • W).toAffine.Point ≃+ W.toAffine.Point where
  toEquiv := pointEquiv W c
  map_add' := pointEquiv_add W c

abbrev pointAddEquivOfIsElliptic {F : Type*} [Field F] (E : WeierstrassCurve F)
    (v : WeierstrassCurve.VariableChange F) [E.IsElliptic] [DecidableEq F] :
    (v • E).toAffine.Point ≃+ E.toAffine.Point :=
  pointAddEquiv E v

end GroupLaw

variable {K : Type*} [Field K] [DecidableEq K] {W V : WeierstrassCurve K}
  (v : WeierstrassCurve.VariableChange K) (e : v • W = V)

def pointAddEquivOfEq : V.toAffine.Point ≃+ W.toAffine.Point :=
  e ▸ pointAddEquiv W v

@[simp]
theorem pointAddEquivOfEq_some {x y : K} (h : V.toAffine.Nonsingular x y) :
    pointAddEquivOfEq v e (.some x y h) =
      .some (applyX v x) (applyY v x y) ((nonsingular_iff W v x y).mpr (e.symm ▸ h)) := by
  subst V
  rfl

end

end TamAffine

namespace TamReduction

noncomputable section

open WeierstrassCurve

variable {R : Type*} {K : Type*} [CommRing R] [Field K] [Algebra R K]

variable (K) in

def IsMinimalByScaling (M : WeierstrassCurve R) : Prop :=
  ∀ (v : VariableChange K) (N : WeierstrassCurve R),
    v • M.map (algebraMap R K) = N.map (algebraMap R K) →
      ∃ b : R, algebraMap R K b = (v.u⁻¹ : Kˣ)

structure IsMinimalModel (E : WeierstrassCurve K) (M : WeierstrassCurve R) : Prop where
  exists_change : ∃ v : VariableChange K, v • E = M.map (algebraMap R K)
  minimalByScaling : IsMinimalByScaling K M

variable {M N : WeierstrassCurve R} {E : WeierstrassCurve K}

section

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

lemma IsMinimalByScaling.exists_lift (h : IsMinimalByScaling K M) (h' : IsMinimalByScaling K N)
    (v : VariableChange K)
    (e : v • M.map (algebraMap R K) = N.map (algebraMap R K)) :
    ∃ w : VariableChange R, w.map (algebraMap R K) = v ∧ w • M = N := by
  haveI hm : (M.baseChange K).IsIntegral R := ⟨⟨M, rfl⟩⟩
  haveI hn : (N.baseChange K).IsIntegral R := ⟨⟨N, rfl⟩⟩
  obtain ⟨b, hb⟩ := h v N e
  obtain ⟨a, ha⟩ := h' v⁻¹ M (by rw [← e, inv_smul_smul])
  have ha' : algebraMap R K a = v.u := by rw [ha]; rfl
  have he : a * b = 1 := by
    apply IsFractionRing.injective R K
    rw [map_mul, map_one, ha', hb]
    exact v.u.mul_inv
  let z : Rˣ := ⟨a, b, he, (mul_comm _ _).trans he⟩
  have hz : algebraMap R K (z : R) = v.u := ha'
  have ev : v • M.baseChange K = N.baseChange K := e
  obtain ⟨w, hw⟩ := variableChange_integral_of_u_integral ev hz
  have ew : w.map (algebraMap R K) = v := hw
  refine ⟨w, ew, WeierstrassCurve.map_injective (IsFractionRing.injective R K) ?_⟩
  change (w • M).map (algebraMap R K) = _
  rw [← map_variableChange, ew, e]

lemma IsMinimalModel.exists_variableChange (h : IsMinimalModel E M) (h' : IsMinimalModel E N) :
    ∃ w : VariableChange R, w • M = N := by
  obtain ⟨v,e⟩ := h.exists_change
  obtain ⟨v',e'⟩ := h'.exists_change
  obtain ⟨w,-,hw⟩ := h.minimalByScaling.exists_lift h'.minimalByScaling (v' * v⁻¹) (by
    rw [mul_smul, ← e, inv_smul_smul, e'])
  exact ⟨w, hw⟩

end

section DVR
open IsDiscreteValuationRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

variable (R) [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

lemma isMinimalByScaling_integralModel (E : WeierstrassCurve K) [E.IsMinimal R] [E.IsElliptic] :
    IsMinimalByScaling K (E.integralModel R) := by
  intro v N e
  rw [show (E.integralModel R).map (algebraMap R K) = E from baseChange_integralModel_eq ..] at e
  have : (v • E).IsIntegral R := ⟨⟨N, e⟩⟩
  have h := (IsMinimal.val_Δ_maximal (R := R) (W := E)).le (j := v) this
  rw [one_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral,
    valuation_Δ_aux_eq_of_isIntegral, variableChange_Δ, map_mul, map_pow] at h
  refine mem_integers_of_valuation_le_one K _ fun w => ?_
  rw [show w = maximalIdeal R from HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal w.isMaximal)]
  rw [← pow_le_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0),
    ← mul_le_mul_iff_left₀ (((maximalIdeal R).valuation K).pos_iff.mpr E.isUnit_Δ.ne_zero), one_mul]
  exact h

variable {R}

def IsMinimalFor (M : WeierstrassCurve R) (E : WeierstrassCurve K) : Prop :=
  (M.baseChange K).IsMinimal R ∧ ∃ C : VariableChange K, C • E = M.baseChange K

theorem IsMinimalFor.isElliptic [E.IsElliptic] (h : IsMinimalFor M E) :
    (M.baseChange K).IsElliptic := by
  obtain ⟨c, hc⟩ := h.2
  rw [← hc]
  infer_instance

theorem IsMinimalFor.isMinimalModel [E.IsElliptic] (h : IsMinimalFor M E) :
    IsMinimalModel E M := by
  haveI := h.isElliptic
  haveI hm : (M.baseChange K).IsMinimal R := h.1
  have eq : (M.baseChange K).integralModel R = M :=
    WeierstrassCurve.map_injective (IsFractionRing.injective R K)
      (baseChange_integralModel_eq ..)
  exact ⟨h.2, eq ▸ isMinimalByScaling_integralModel R (M.baseChange K)⟩

theorem IsMinimalFor.exists_variableChange [E.IsElliptic]
    (h : IsMinimalFor M E) (h' : IsMinimalFor N E) :
    ∃ w : VariableChange R, w • M = N :=
  h.isMinimalModel.exists_variableChange h'.isMinimalModel

end DVR

end

end TamReduction

noncomputable section

open IsLocalRing Polynomial WeierstrassCurve
open scoped Classical

namespace TamReduction

variable {R : Type*} [CommRing R]

section Reduction

variable [IsLocalRing R] (M : WeierstrassCurve R) (K : Type*) [Field K] [Algebra R K]

def HasNonsingularReduction : (M.baseChange K).toAffine.Point → Prop
  | .zero => True
  | .some x y _ =>
    ∀ X Y : R, algebraMap R K X = x → algebraMap R K Y = y →
      (M.map (residue R)).toAffine.Nonsingular (residue R X) (residue R Y)

def HasNonsingularReductionIndex (n : ℕ) : Prop :=
  ∃ H : AddSubgroup (M.baseChange K).toAffine.Point,
    (∀ P, P ∈ H ↔ HasNonsingularReduction M K P) ∧ H.index = n

theorem HasNonsingularReductionIndex.unique {M : WeierstrassCurve R}
    {K : Type*} [Field K] [Algebra R K] {m n : ℕ}
    (hm : HasNonsingularReductionIndex M K m)
    (hn : HasNonsingularReductionIndex M K n) : m = n := by
  obtain ⟨G, hG, rfl⟩ := hm
  obtain ⟨H, hH, rfl⟩ := hn
  congr 1
  ext x
  exact (hG x).trans (hH x).symm
end Reduction
end TamReduction
end


namespace TamReduction

noncomputable section

open scoped Classical
open WeierstrassCurve IsLocalRing
open TamAffine

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {M N : WeierstrassCurve R}

variable (K) in

def pointAddEquivOfVariableChange (c : VariableChange R) (e : c • M = N) :
    (N.baseChange K).toAffine.Point ≃+ (M.baseChange K).toAffine.Point :=
  pointAddEquivOfEq (c.map (algebraMap R K))
    (show _ • M.baseChange K = N.baseChange K by unfold baseChange; rw [map_variableChange, e])

variable [IsLocalRing R] (c : VariableChange R) (e : c • M = N)

theorem hasNonsingularReduction_variableChange (P : (N.baseChange K).toAffine.Point) :
    HasNonsingularReduction M K (pointAddEquivOfVariableChange K c e P) ↔
      HasNonsingularReduction N K P := by
  have ns (u v : R) :
      (M.map (residue R)).toAffine.Nonsingular
          (residue R (applyX c u)) (residue R (applyY c u v)) ↔
        (N.map (residue R)).toAffine.Nonsingular (residue R u) (residue R v) := by
    rw [map_applyX, map_applyY, nonsingular_iff, map_variableChange, e]
  rcases P with _ | ⟨x, y, h⟩
  · change HasNonsingularReduction M K (pointAddEquivOfVariableChange K c e 0) ↔ True
    rw [map_zero]
    exact Iff.rfl
  rw [pointAddEquivOfVariableChange, pointAddEquivOfEq_some]
  constructor
  · intro h u v hu hv
    exact (ns u v).mp (h _ _ (by rw [map_applyX, hu]) (by rw [map_applyY, hu, hv]))
  · intro h u v hu hv
    obtain ⟨s, rfl⟩ := (bijective_applyX c).surjective u
    obtain ⟨t, rfl⟩ := (bijective_applyY c s).surjective v
    rw [map_applyX, (bijective_applyX _).injective.eq_iff] at hu
    rw [map_applyY, hu, (bijective_applyY _ _).injective.eq_iff] at hv
    exact (ns s t).mpr (h _ _ hu hv)

include e in
theorem HasNonsingularReductionIndex.of_variableChange {n : ℕ}
    (h : HasNonsingularReductionIndex N K n) :
    HasNonsingularReductionIndex M K n := by
  let f := pointAddEquivOfVariableChange K c e
  obtain ⟨H, hH, rfl⟩ := h
  refine ⟨H.map f.toAddMonoidHom, ?_, AddSubgroup.index_map_equiv H f⟩
  intro P
  obtain ⟨P, rfl⟩ := f.surjective P
  refine Iff.trans ?_ (hasNonsingularReduction_variableChange c e P).symm
  constructor
  · rintro ⟨Q, hQ, he⟩
    obtain rfl := f.injective he
    exact (hH _).mp hQ
  · exact fun hP => ⟨P, (hH _).mpr hP, rfl⟩
end
end TamReduction

open TamReduction

theorem Conjectures.Bsd.TamagawaMinimalIndexInvariance : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : Nat.Primes) [Fact p.val.Prime],
    let minimalFor := fun M : WeierstrassCurve ℤ_[p] =>
      (M.baseChange ℚ_[p]).IsMinimal ℤ_[p] ∧
      ∃ C : WeierstrassCurve.VariableChange ℚ_[p], C • E.baseChange ℚ_[p] = M.baseChange ℚ_[p]
    let good := fun (M : WeierstrassCurve ℤ_[p]) (P : (M.baseChange ℚ_[p]).toAffine.Point) =>
      match P with
      | .zero => True
      | .some x y _ => ∀ X Y : ℤ_[p],
          algebraMap ℤ_[p] ℚ_[p] X = x → algebraMap ℤ_[p] ℚ_[p] Y = y →
          (M.map (IsLocalRing.residue ℤ_[p])).toAffine.Nonsingular
            (IsLocalRing.residue ℤ_[p] X) (IsLocalRing.residue ℤ_[p] Y)
    let hasIndex := fun (M : WeierstrassCurve ℤ_[p]) (n : ℕ) =>
      ∃ H : AddSubgroup (M.baseChange ℚ_[p]).toAffine.Point,
        (∀ P, P ∈ H ↔ good M P) ∧ H.index = n
    ∀ (M N : WeierstrassCurve ℤ_[p]) (m n : ℕ),
      minimalFor M → minimalFor N → hasIndex M m → hasIndex N n → m = n) := by
  classical
  intro E hE p hp minimalFor good hasIndex M N m n hM hN hm hn
  have hM' : IsMinimalFor M (E.baseChange ℚ_[p]) := hM
  have hN' : IsMinimalFor N (E.baseChange ℚ_[p]) := hN
  haveI : (E.baseChange ℚ_[p]).IsElliptic := by
    unfold WeierstrassCurve.baseChange
    infer_instance
  obtain ⟨c, hc⟩ := hM'.exists_variableChange hN'
  have hm' : HasNonsingularReductionIndex M ℚ_[p] m := by
    obtain ⟨H, hH, hi⟩ := hm
    refine ⟨H, ?_, hi⟩
    intro P
    rw [hH]
    cases P <;> rfl
  have hn' : HasNonsingularReductionIndex N ℚ_[p] n := by
    obtain ⟨H, hH, hi⟩ := hn
    refine ⟨H, ?_, hi⟩
    intro P
    rw [hH]
    cases P <;> rfl
  exact hm'.unique (hn'.of_variableChange c hc)
