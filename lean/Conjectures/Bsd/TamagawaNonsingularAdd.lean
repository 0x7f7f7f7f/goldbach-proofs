import Mathlib


-- Adapted from openai/math 5fb5af031f96140e0879663415a68e2969072960,
-- AffinePoint/Chord, IntegralEquation/LocalFactors and NonsingularReduction.
-- SPDX-License-Identifier: Apache-2.0
namespace TamAddProof
noncomputable section
open WeierstrassCurve Affine
open scoped Classical
open IsLocalRing
section
variable {R S : Type*} [CommRing R] [CommRing S]

/-- First coordinate of the gradient of the affine Weierstrass equation. -/
abbrev evalPartialX (W : Affine R) (x y : R) : R :=
  Polynomial.evalEval x y W.polynomialX

/-- Second coordinate of the gradient of the affine Weierstrass equation. -/
abbrev evalPartialY (W : Affine R) (x y : R) : R :=
  Polynomial.evalEval x y W.polynomialY

theorem evalPartialX_map (W : Affine R) (x y : R) (f : R →+* S) :
    evalPartialX (W.map f) (f x) (f y) = f (evalPartialX W x y) := by
  simp [evalPartialX, evalEval_polynomialX, map_ofNat]

theorem evalPartialY_map (W : Affine R) (x y : R) (f : R →+* S) :
    evalPartialY (W.map f) (f x) (f y) = f (evalPartialY W x y) := by
  simp [evalPartialY, evalEval_polynomialY, map_ofNat]

theorem nonsingular_iff_partial (W : Affine R) (x y : R) :
    W.Nonsingular x y ↔ W.Equation x y ∧
      (evalPartialX W x y ≠ 0 ∨ evalPartialY W x y ≠ 0) := Iff.rfl

open Polynomial in
theorem eval_derivative_addPolynomial (W : Affine R) (x y l u : R) :
    (derivative (W.addPolynomial x y l)).eval u =
      evalPartialX W u (l * (u - x) + y) + l * evalPartialY W u (l * (u - x) + y) := by
  rw [addPolynomial_eq, Cubic.toPoly]
  simp [evalPartialX, evalPartialY, evalEval_polynomialX, evalEval_polynomialY, derivative_pow]
  ring

open Polynomial in
/-- Factorization of the intersection polynomial can be tested at a single
abscissa `x`. The three conditions give the value at `x`, the sum of the
roots, and the derivative at `x`. They use no division, even if roots coincide. -/
theorem addPolynomial_eq_prod_iff (W : Affine R) (x y l u z : R) :
    W.addPolynomial x y l = -((X - C x) * (X - C u) * (X - C z)) ↔
      W.Equation x y ∧ W.addX x u l = z ∧
        evalPartialX W x y + l * evalPartialY W x y = -((x - u) * (x - z)) := by
  unfold evalPartialX evalPartialY
  rw [addPolynomial_eq, neg_inj, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective,
    Cubic.mk.injEq, equation_iff, addX, evalEval_polynomialX, evalEval_polynomialY]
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

open Polynomial in
/-- Derivative along a chord in terms of all three intersections, counted
with multiplicity. This holds at every point of the line. -/
theorem directionalDerivative_of_addPolynomial_eq_prod {W : Affine R} {x y l u z : R}
    (h : W.addPolynomial x y l = -((X - C x) * (X - C u) * (X - C z))) (r : R) :
    evalPartialX W r (l * (r - x) + y) + l * evalPartialY W r (l * (r - x) + y) =
      -((r - x) * (r - u) + (r - x) * (r - z) + (r - u) * (r - z)) := by
  rw [← eval_derivative_addPolynomial, h]
  simp only [map_neg, derivative_mul, map_sub, derivative_X, derivative_C, sub_zero,
    one_mul, mul_one, eval_neg, eval_add, eval_mul, eval_sub, eval_X, eval_C]
  ring

variable {K : Type*} [Field K] [DecidableEq K]

open Polynomial in
theorem exists_chord (W : Affine K) {x y u v : K} (h : W.Nonsingular x y)
    (h' : W.Nonsingular u v)
    (hne : Point.some x y h + Point.some u v h' ≠ 0) :
    ∃ (l z t : K) (hz : W.Nonsingular z t),
      -(Point.some x y h + Point.some u v h') = Point.some z t hz ∧
      l ^ 2 = ((z + u) + x + W.a₂) - W.a₁ * l ∧
      evalPartialX W z t + l * evalPartialY W z t = -((z - x) * (z - u)) ∧
      evalPartialX W x y + l * evalPartialY W x y = -((x - u) * (x - z)) ∧
      y - v = l * (x - u) := by
  have hv : ¬(x = u ∧ y = W.negY u v) :=
    fun ⟨hx, hy⟩ => hne (Point.add_of_Y_eq hx hy)
  let l := W.slope x u y v
  let z := W.addX x u l
  let t := W.negAddY x u y l
  have d := directionalDerivative_of_addPolynomial_eq_prod
    (x := x) (y := y) (l := l) (z := z) (W := W) (u := u)
    (addPolynomial_slope h.1 h'.1 hv)
  refine ⟨l, z, t, nonsingular_negAdd h h' hv, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Point.add_some hv, Point.neg_some, Point.some.injEq]
    exact ⟨rfl, by rw [addY, negY_negY]⟩
  · simp only [z, addX]
    ring
  · have h0 := d z
    simp only [sub_self, mul_zero, add_zero] at h0
    exact h0
  · simpa only [sub_self, mul_zero, zero_mul, zero_add] using d x
  · by_cases hx : x = u
    · have hy := Y_eq_of_Y_ne h.1 h'.1 hx (fun h => hv ⟨hx, h⟩)
      rw [hy, hx, sub_self, sub_self, mul_zero]
    · dsimp [l]
      rw [slope_of_X_ne hx, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]

end
section
variable {R : Type*} [CommRing R]



variable [IsLocalRing R] (M : WeierstrassCurve R) (K : Type*) [Field K] [Algebra R K]

/-- Pointwise criterion for membership in the subgroup of nonsingular reduction. -/
def HasNonsingularReduction : (M.baseChange K).toAffine.Point → Prop
  | .zero => True
  | .some x y _ =>
    ∀ X Y : R, algebraMap R K X = x → algebraMap R K Y = y →
      (M.map (residue R)).toAffine.Nonsingular (residue R X) (residue R Y)


end
variable {p : ℕ} [Fact p.Prime]
variable (M : WeierstrassCurve ℤ_[p])





theorem residue_zero_iff (x : ℤ_[p]) : (residue ℤ_[p]) x = 0 ↔ ‖(x : ℚ_[p])‖ < 1 :=
  (residue_eq_zero_iff x).trans PadicInt.not_isUnit_iff

theorem special_equation (x y : ℤ_[p])
    (h : Equation (M.baseChange ℚ_[p]).toAffine x y) : Equation (M.map (residue ℤ_[p])).toAffine ((residue ℤ_[p]) x) ((residue ℤ_[p]) y) :=
  Equation.map (residue ℤ_[p]) ((map_equation M.toAffine (f := algebraMap ℤ_[p] ℚ_[p])
    (fun _ _ => PadicInt.ext) x y).mp h)

theorem neg_generic (x y : ℤ_[p]) :
    (M.toAffine.negY x y : ℚ_[p]) = negY (M.baseChange ℚ_[p]).toAffine x y :=
  (map_negY (W' := M.toAffine) (algebraMap ℤ_[p] ℚ_[p]) x y).symm

theorem neg_special (x y : ℤ_[p]) :
    (residue ℤ_[p]) (M.toAffine.negY x y) = negY (M.map (residue ℤ_[p])).toAffine ((residue ℤ_[p]) x) ((residue ℤ_[p]) y) :=
  (map_negY (W' := M.toAffine) (residue ℤ_[p]) x y).symm

theorem hasNonsingularReduction_zero : HasNonsingularReduction M ℚ_[p] 0 := trivial

theorem HasNonsingularReduction.neg {P : (M.baseChange ℚ_[p]).toAffine.Point} (h : HasNonsingularReduction M ℚ_[p] P) :
    HasNonsingularReduction M ℚ_[p] (-P) := by
  cases P with
  | zero => exact hasNonsingularReduction_zero M
  | some x y hxy =>
    intro X Y hX hY
    rw [PadicInt.algebraMap_apply] at hX hY
    have he : (M.toAffine.negY X Y : ℚ_[p]) = y := by
      rw [neg_generic, hX, hY, negY_negY]
    have hred := h X (M.toAffine.negY X Y) hX he
    rwa [neg_special, nonsingular_neg] at hred

lemma bad_partial {z t : ℤ_[p]} (h : Equation (M.baseChange ℚ_[p]).toAffine z t)
    (hs : ¬ Nonsingular (M.map (residue ℤ_[p])).toAffine ((residue ℤ_[p]) z) ((residue ℤ_[p]) t)) :
    ‖evalPartialX (M.baseChange ℚ_[p]).toAffine z t‖ < 1 ∧ ‖evalPartialY (M.baseChange ℚ_[p]).toAffine z t‖ < 1 := by
  rw [nonsingular_iff_partial, and_iff_right (special_equation M z t h)] at hs
  push Not at hs
  have hx : (residue ℤ_[p]) (evalPartialX M.toAffine z t) = 0 := (evalPartialX_map _ _ _ (residue ℤ_[p])).symm.trans hs.1
  have hy : (residue ℤ_[p]) (evalPartialY M.toAffine z t) = 0 := (evalPartialY_map _ _ _ (residue ℤ_[p])).symm.trans hs.2
  let i := algebraMap ℤ_[p] ℚ_[p]
  change ‖evalPartialX (M.toAffine.map i) (i z) (i t)‖ < 1 ∧ ‖evalPartialY (M.toAffine.map i) (i z) (i t)‖ < 1
  rw [evalPartialX_map, evalPartialY_map]
  exact ⟨(residue_zero_iff _).mp hx, (residue_zero_iff _).mp hy⟩

private lemma norm_add_le' {x y : ℚ_[p]} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x + y‖ ≤ r := (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx hy)

private lemma norm_sub_le' {x y : ℚ_[p]} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact norm_add_le' hx (by rwa [norm_neg])

private lemma norm_mul_le' {x y : ℚ_[p]} {r : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ r) :
    ‖x * y‖ ≤ r := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy

private lemma norm_bound_of_sq {y b c : ℚ_[p]} {r : ℝ} (hr : 1 ≤ r)
    (h : y ^ 2 = c - b * y) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ r) :
    ‖y‖ ≤ r := by
  by_contra! hy
  have hle : ‖y‖ ^ 2 ≤ ‖y‖ := by
    rw [← norm_pow, h]
    exact norm_sub_le' (hc.trans hy.le) (norm_mul_le' hb le_rfl)
  have hy' : 1 < ‖y‖ := hr.trans_lt hy
  nlinarith

theorem norm_y_le {x y : ℚ_[p]} (h : Equation (M.baseChange ℚ_[p]).toAffine x y) (hx : ‖x‖ ≤ 1) : ‖y‖ ≤ 1 := by
  rw [equation_iff] at h
  let e := M.baseChange ℚ_[p]
  have hp (n : ℕ) : ‖x ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hx
  apply norm_bound_of_sq (b := e.a₁ * x + e.a₃)
    (c := x ^ 3 + e.a₂ * x ^ 2 + e.a₄ * x + e.a₆) le_rfl
  · rw [add_mul, eq_sub_iff_add_eq, ← add_assoc]
    exact h
  · exact norm_add_le' (norm_mul_le' M.a₁.2 hx) M.a₃.2
  · exact norm_add_le' (norm_add_le' (norm_add_le' (hp _) (norm_mul_le' M.a₂.2 (hp _)))
      (norm_mul_le' M.a₄.2 hx)) M.a₆.2

lemma bad_far {z t : ℤ_[p]} (h : Equation (M.baseChange ℚ_[p]).toAffine z t) (hs : ¬ Nonsingular (M.map (residue ℤ_[p])).toAffine ((residue ℤ_[p]) z) ((residue ℤ_[p]) t))
    {x y : ℚ_[p]} {hn : Nonsingular (M.baseChange ℚ_[p]).toAffine x y}
    (hx : HasNonsingularReduction M ℚ_[p] (.some x y hn)) :
    1 ≤ ‖(z : ℚ_[p]) - x‖ := by
  by_contra! hlt
  have xin : ‖x‖ ≤ 1 := by
    rw [← sub_sub_cancel (z : ℚ_[p]) x]
    exact norm_sub_le' z.2 hlt.le
  let X : ℤ_[p] := ⟨x, xin⟩
  let Y : ℤ_[p] := ⟨y, norm_y_le M hn.1 xin⟩
  have hred := hx X Y rfl rfl
  have he : (residue ℤ_[p]) z = (residue ℤ_[p]) X := by
    rw [← sub_eq_zero, ← map_sub, residue_zero_iff]
    exact hlt
  apply hs
  rw [he]
  by_cases ht : (residue ℤ_[p]) t = negY (M.map (residue ℤ_[p])).toAffine ((residue ℤ_[p]) X) ((residue ℤ_[p]) Y)
  · rwa [ht, nonsingular_neg]
  · rwa [Y_eq_of_Y_ne (special_equation M z t h) hred.1 he ht]

lemma slope_bound {x u z l : ℚ_[p]} {r : ℝ}
    (hl : l ^ 2 = ((z + u) + x + (M.a₂ : ℚ_[p])) - (M.a₁ : ℚ_[p]) * l)
    (hr : 1 ≤ r) (hx : ‖x‖ ≤ r) (hu : ‖u‖ ≤ r) (hz : ‖z‖ ≤ r) :
    ‖l‖ ≤ r :=
  norm_bound_of_sq hr hl M.a₁.2
    (norm_add_le' (norm_add_le' (norm_add_le' hz hu) hx) (M.a₂.2.trans hr))

lemma reduces_neg_add {x y u v : ℚ_[p]} (h : Nonsingular (M.baseChange ℚ_[p]).toAffine x y)
    (h' : Nonsingular (M.baseChange ℚ_[p]).toAffine u v)
    (hx : HasNonsingularReduction M ℚ_[p] (.some x y h))
    (hu : HasNonsingularReduction M ℚ_[p] (.some u v h')) :
    HasNonsingularReduction M ℚ_[p] (-(Point.some x y h + Point.some u v h')) := by
  by_cases h0 : Point.some x y h + Point.some u v h' = 0
  · rw [h0, neg_zero]; exact hasNonsingularReduction_zero M
  obtain ⟨l, z, t, hz, he, hl, hd, -, -⟩ := exists_chord (M.baseChange ℚ_[p]).toAffine h h' h0
  rw [he]
  rintro Z T rfl rfl
  simp only [PadicInt.algebraMap_apply] at hd
  by_contra hs
  -- Along the chord at Z, the norm of the derivative has this value by
  -- factorization. The previous two lemmas show that having singular
  -- reduction gives a strictly better bound from the partials.
  let r := ‖(Z : ℚ_[p]) - x‖ * ‖(Z : ℚ_[p]) - u‖
  have bx := bad_far M hz.1 hs hx
  have bu := bad_far M hz.1 hs hu
  have bx' : ‖(Z : ℚ_[p]) - x‖ ≤ r := le_mul_of_one_le_right (norm_nonneg _) bu
  have bu' : ‖(Z : ℚ_[p]) - u‖ ≤ r := le_mul_of_one_le_left (norm_nonneg _) bx
  have hr : 1 ≤ r := bx.trans bx'
  have bz : ‖(Z : ℚ_[p])‖ ≤ r := Z.2.trans hr
  have bl : ‖l‖ ≤ r := slope_bound M hl hr
    (by simpa using norm_sub_le' bz bx') (by simpa using norm_sub_le' bz bu') bz
  obtain ⟨fxlt, fylt⟩ := bad_partial M hz.1 hs
  apply lt_irrefl r
  calc
    r = ‖evalPartialX (M.baseChange ℚ_[p]).toAffine Z T + l * evalPartialY (M.baseChange ℚ_[p]).toAffine Z T‖ := by rw [hd, norm_neg, norm_mul]
    _ < r := by
      refine (IsUltrametricDist.norm_add_le_max ..).trans_lt
        (max_lt (fxlt.trans_le hr) ?_)
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right bl (norm_nonneg _)).trans_lt
        (mul_lt_of_lt_one_right (by linarith) fylt)

theorem HasNonsingularReduction.add {P Q : (M.baseChange ℚ_[p]).toAffine.Point}
    (h : HasNonsingularReduction M ℚ_[p] P) (h' : HasNonsingularReduction M ℚ_[p] Q) :
    HasNonsingularReduction M ℚ_[p] (P + Q) := by
  rcases P with (_|⟨x, y, hxy⟩)
  · rwa [← Point.zero_def, zero_add]
  rcases Q with (_|⟨u, v, huv⟩)
  · rwa [← Point.zero_def, add_zero]
  rw [← neg_neg (Point.some x y hxy + Point.some u v huv)]
  exact HasNonsingularReduction.neg M (reduces_neg_add M hxy huv h h')


end
end TamAddProof

theorem Conjectures.Bsd.TamagawaNonsingularAdd : (by
  classical
  exact ∀ (p : Nat.Primes) [Fact p.val.Prime] (M : WeierstrassCurve ℤ_[p]),
    let good : (M.baseChange ℚ_[p]).toAffine.Point → Prop := fun P =>
      match P with
      | .zero => True
      | .some x y _ => ∀ X Y : ℤ_[p],
          algebraMap ℤ_[p] ℚ_[p] X = x → algebraMap ℤ_[p] ℚ_[p] Y = y →
          (M.map (IsLocalRing.residue ℤ_[p])).toAffine.Nonsingular
            (IsLocalRing.residue ℤ_[p] X) (IsLocalRing.residue ℤ_[p] Y)
    ∀ P Q : (M.baseChange ℚ_[p]).toAffine.Point, good P → good Q → good (P + Q)) := by
  classical
  intro p _ M good P Q hP hQ
  have eqv (R : (M.baseChange ℚ_[p]).toAffine.Point) :
      good R ↔ TamAddProof.HasNonsingularReduction M ℚ_[p] R := by
    cases R <;> exact Iff.rfl
  exact (eqv _).mpr (TamAddProof.HasNonsingularReduction.add M ((eqv _).mp hP) ((eqv _).mp hQ))
