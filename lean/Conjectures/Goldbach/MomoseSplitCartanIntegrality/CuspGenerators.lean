import Conjectures.Goldbach.MomoseSplitCartanIntegrality.CuspField
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ModularPolynomial

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.CuspGenerators in the Goldbach archive (Apache-2.0).

section CuspFieldWeights

/-!
The two pole orders force the lower coefficients of any monic relation
to have strictly smaller weight at the first cusp. This calculation
does not use a factorization over a field of Puiseux series.
-/

noncomputable section

open Curve Polynomial WithZero

namespace CuspField.Model

variable {K : Type*} [Field K] [Algebra ℚ K] {p : ℕ} [NeZero p]
  (D : Model p K) (r : Relation p D.x D.y)

/-- A_i of the equation ∑ A_i(x) y^i = 0. -/
def coeffPoly (i : ℕ) : ℚ[X] := (r.poly.coeff i).map (algebraMap ℤ ℚ)

def term (i : ℕ) : K := (r.poly.map (intEval D.x)).coeff i * D.y ^ i

theorem term_eq (i : ℕ) :
    D.term r i = aeval D.x (D.coeffPoly r i) * D.y ^ i := by
  have h : (algebraMap ℚ K).comp (algebraMap ℤ ℚ) = algebraMap ℤ K := Subsingleton.elim ..
  rw [term, coeff_map, coeffPoly, ← eval_map_algebraMap, Polynomial.map_map, h,
    eval_map_algebraMap] <;> rfl

theorem sum_terms :
    (∑ i ∈ Finset.range p, D.term r i) + D.term r p + D.y ^ (p + 1) = 0 := by
  have hd := (r.monic.natDegree_map (intEval D.x)).trans r.degree
  have htop : (r.poly.map (intEval D.x)).coeff (p + 1) = 1 := by
    rw [← hd]
    exact (r.monic.map _).coeff_natDegree
  have h := r.root
  rw [eval_eq_sum_range, hd, Finset.sum_range_succ, Finset.sum_range_succ,
    htop, one_mul] at h
  exact h

private theorem place_weight (P : Place ℚ K) {a b : ℕ} (ha : 0 < a)
    (hx : P.ord D.x = -(a : ℤ)) (hy : P.ord D.y = -(b : ℤ))
    {i : ℕ} (hi : D.coeffPoly r i ≠ 0) :
    P.1 (D.term r i) = exp ↑(a * (D.coeffPoly r i).natDegree + b * i) := by
  have hpole : 1 < P.1 D.x := P.one_lt_valuation_iff.mpr (by rw [hx]; omega)
  rw [D.term_eq, map_mul, P.valuation_aeval_of_one_lt hpole hi, map_pow,
    P.valuation_eq_exp_neg_ord D.x_transcendental.ne_zero,
    P.valuation_eq_exp_neg_ord D.y_transcendental.ne_zero, hx, hy, neg_neg, neg_neg,
    ← exp_nsmul, ← exp_nsmul, ← exp_add, exp_inj]
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul]
  ring

theorem weight {i : ℕ} (hi : D.coeffPoly r i ≠ 0) :
    D.o.1 (D.term r i) = exp ↑((D.coeffPoly r i).natDegree + p * i) := by
  simpa only [one_mul] using
    D.place_weight r D.o (a := 1) (b := p) Nat.one_pos (by simpa using D.ord_x) D.ord_y hi

theorem weight_other {i : ℕ} (hi : D.coeffPoly r i ≠ 0) :
    D.o'.1 (D.term r i) = exp ↑(p * (D.coeffPoly r i).natDegree + i) := by
  simpa only [one_mul] using
    D.place_weight r D.o' (a := p) (b := 1) (NeZero.pos p)
      D.ord_other_x (by simpa using D.ord_other_y) hi

private theorem other_sum_le :
    D.o'.1 (∑ i ∈ Finset.range p, D.term r i) ≤
      exp ↑(p * (D.coeffPoly r p).natDegree + p + 1) := by
  have h := D.sum_terms r
  rw [add_assoc, add_eq_zero_iff_eq_neg] at h
  rw [h, D.o'.1.map_neg]
  apply D.o'.1.map_add_le
  · by_cases hz : D.coeffPoly r p = 0
    · rw [D.term_eq, hz, map_zero, zero_mul, map_zero]
      exact zero_le
    rw [D.weight_other r hz, exp_le_exp]
    omega
  · rw [map_pow, D.o'.valuation_eq_exp_neg_ord D.y_transcendental.ne_zero,
      D.ord_other_y, neg_neg, ← exp_nsmul, exp_le_exp, nsmul_eq_mul, mul_one]
    omega

private theorem residue_weight {i d : ℕ} (hi : i < p) : (p * d + i) % p = i := by
  rw [Nat.add_mod]
  simp [Nat.mod_eq_of_lt hi]

/-- The weights at the second cusp are distinct modulo p for i < p. -/
theorem low_term_le_sum {i : ℕ} (hi : i < p) :
    D.o'.1 (D.term r i) ≤ D.o'.1 (∑ j ∈ Finset.range p, D.term r j) := by
  by_contra! h
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range p)
    (fun j => D.o'.1 (D.term r j)) ⟨i, Finset.mem_range.mpr hi⟩
  have hlarge := h.trans_le (hmax i (Finset.mem_range.mpr hi))
  have hj0 : D.coeffPoly r j ≠ 0 := by
    intro hz
    rw [D.term_eq r j, hz, map_zero, zero_mul, map_zero] at hlarge
    exact (not_lt_of_ge zero_le) hlarge
  apply hlarge.ne
  refine D.o'.1.map_sum_eq_of_lt hj fun k hk => ?_
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hk
  refine (hmax k hk.1).lt_of_ne fun he => hk.2 ?_
  have hk0 : D.coeffPoly r k ≠ 0 := by
    intro hz
    rw [← he] at hlarge
    rw [D.term_eq r k, hz, map_zero, zero_mul, map_zero] at hlarge
    exact (not_lt_of_ge zero_le) hlarge
  rw [D.weight_other r hk0, D.weight_other r hj0, exp_inj, Nat.cast_inj] at he
  simpa only [residue_weight (Finset.mem_range.mp hk.1), residue_weight (Finset.mem_range.mp hj)]
    using congrArg (· % p) he

theorem low_degree {i : ℕ} (hi : i < p) :
    (D.coeffPoly r i).natDegree ≤ (D.coeffPoly r p).natDegree + 1 := by
  by_cases hz : D.coeffPoly r i = 0
  · simp [hz]
  have h := (D.low_term_le_sum r hi).trans (D.other_sum_le r)
  rw [D.weight_other r hz, exp_le_exp, Nat.cast_le] at h
  by_contra! hbad
  have hmul := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hbad)
  have hp := D.hp
  nlinarith

private theorem low_weight_aux {i : ℕ} (hi : i < p) :
    D.o.1 (D.term r i) < exp ↑((D.coeffPoly r p).natDegree + p * p) := by
  by_cases hz : D.coeffPoly r i = 0
  · rw [D.term_eq, hz, map_zero, zero_mul, map_zero]
    exact exp_pos
  rw [D.weight r hz, exp_lt_exp, Nat.cast_lt]
  have hmul := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hi)
  have hp := D.hp
  have hd := D.low_degree r hi
  nlinarith

theorem penultimate_degree : (D.coeffPoly r p).natDegree ≤ p := by
  by_contra! h
  have hz : D.coeffPoly r p ≠ 0 := by
    intro hz
    simp [hz] at h
  have ht : D.term r p = -((∑ i ∈ Finset.range p, D.term r i) + D.y ^ (p + 1)) := by
    rw [← add_eq_zero_iff_eq_neg, ← add_assoc, add_comm (D.term r p)]
    exact D.sum_terms r
  have hl : D.o.1 (D.term r p) < exp ↑((D.coeffPoly r p).natDegree + p * p) := by
    rw [ht, D.o.1.map_neg]
    apply D.o.1.map_add_lt
    · exact D.o.1.map_sum_lt' exp_pos fun _ hi => D.low_weight_aux r (Finset.mem_range.mp hi)
    · rw [map_pow, D.o.valuation_eq_exp_neg_ord D.y_transcendental.ne_zero,
        D.ord_y, neg_neg, ← exp_nsmul, exp_lt_exp, nsmul_eq_mul]
      push_cast
      nlinarith
  rw [D.weight r hz] at hl
  exact lt_irrefl _ hl

theorem low_weight {i : ℕ} (hi : i < p) :
    D.o.1 (D.term r i) < exp ((p : ℤ) * (p + 1)) := by
  refine (D.low_weight_aux r hi).trans_le (exp_le_exp.mpr ?_)
  push_cast
  have hd : ((D.coeffPoly r p).natDegree : ℤ) ≤ p := by exact_mod_cast D.penultimate_degree r
  nlinarith

end CuspField.Model

end
end CuspFieldWeights

section CuspFieldLeading

/-!
The derivative starts with T^(-p²) for every model satisfying the monic
relation. Subtracting p times the equation removes its penultimate term.
-/

noncomputable section

open Polynomial WithZero PrincipalPart

namespace CuspField

variable {K : Type*} [Field K]

private theorem euler_eval (P : K[X]) (y : K) :
    P.derivative.eval y * y =
      ∑ i ∈ Finset.range (P.natDegree + 1), (i : K) * (P.coeff i * y ^ i) := by
  rw [derivative_eval, sum_over_range P (by simp), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases i with
  | zero => simp
  | succ j =>
    rw [Nat.succ_sub_one, pow_succ]
    ring

namespace Model

variable [Algebra ℚ K] {p : ℕ} [NeZero p] (D : Model p K) (r : Relation p D.x D.y)

theorem delta_mul_sub :
    D.delta r * D.y - D.y ^ (p + 1) =
      ∑ i ∈ Finset.range p, ((i : K) - p) * D.term r i := by
  have hd := (r.monic.natDegree_map (intEval D.x)).trans r.degree
  have htop : (r.poly.map (intEval D.x)).coeff (p + 1) = 1 := by
    rw [← hd]
    exact (r.monic.map _).coeff_natDegree
  have hp : D.term r p = -((∑ i ∈ Finset.range p, D.term r i) + D.y ^ (p + 1)) := by
    rw [← add_eq_zero_iff_eq_neg, ← add_assoc, add_comm (D.term r p)]
    exact D.sum_terms r
  rw [delta, ← derivative_map, euler_eval, hd, Finset.sum_range_succ,
    Finset.sum_range_succ, htop, one_mul]
  change (∑ i ∈ Finset.range p, (i : K) * D.term r i) + (p : K) * D.term r p +
    ((p + 1 : ℕ) : K) * D.y ^ (p + 1) - D.y ^ (p + 1) = _
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hp, Nat.cast_add, Nat.cast_one]
  ring

theorem delta_mul_lt :
    D.o.1 (D.delta r * D.y - D.y ^ (p + 1)) < exp ((p : ℤ) * (p + 1)) := by
  rw [D.delta_mul_sub r]
  refine D.o.1.map_sum_lt' exp_pos fun i hi => ?_
  have h : D.o.1 ((i : K) - p) ≤ 1 := by
    simpa using D.o.1.map_intCast_le_one ((i : ℤ) - p)
  rw [map_mul]
  exact (mul_le_of_le_one_left' h).trans_lt (D.low_weight r (Finset.mem_range.mp hi))

/-- Formula (H) follows just from the pole orders and the monic equation. -/
theorem delta_start :
    LaurentSeries.StartsWith (D.e (D.delta r)) (-((p : ℤ) ^ 2)) 1 := by
  have hy := startsWith_of_integral D.y_pole
  have htop : LaurentSeries.StartsWith (D.e (D.y ^ (p + 1))) (-((p : ℤ) * (p + 1))) 1 := by
    rw [map_pow]
    simpa only [Nat.cast_add, Nat.cast_one, one_pow, mul_neg, neg_mul, mul_comm] using
      hy.pow (p + 1)
  have hh := D.delta_mul_lt r
  rw [D.at_o.valuation_lt_exp_iff, map_sub, htop.le_orderTop_sub_iff] at hh
  have h := hh.div hy one_ne_zero
  rw [map_mul, mul_div_cancel_right₀ _ (hy.ne_zero one_ne_zero), div_one] at h
  rwa [show -((p : ℤ) * (p + 1)) - -(p : ℤ) = -((p : ℤ) ^ 2) by ring] at h

theorem delta_pole : IntegralPole (D.e (D.delta r)) (p ^ 2) := by
  have h : LaurentSeries.StartsWith (D.e (D.delta r)) (-((p ^ 2 : ℕ) : ℤ)) 1 := by
    simpa using D.delta_start r
  exact ⟨D.delta_integral r, poleLE_iff.mpr h.le, h.coeff_eq⟩

include r

theorem both_bounded {f : K} (hf : f ∈ D.R) : Bounded (D.e f) ∧ Bounded (D.other f) :=
  ⟨D.bounded_of_mem r (D.delta_start r) hf,
    D.bounded_other_of_mem r (D.delta_start r) hf⟩

theorem tests_bounded {g} (hg : g ∈ D.tests) : Bounded g := by
  obtain ⟨f, hf, rfl⟩ := D.mem_tests.mp hg
  exact D.bounded_affine r (D.delta_start r) hf

end Model
end CuspField

end
end CuspFieldLeading

section CuspFieldGenerated

/-!
The concrete field inside ℚ((T)) and the two distinguished generators.
The only analytic input here is preservation of relations under swapping
the generators, supplied separately for the classical j-series.
-/

noncomputable section

open scoped LaurentSeries
open IntermediateField PrincipalPart

namespace CuspField.Generated

section Abstract

variable {K L : Type*} [Field K] [Field L]

set_option maxHeartbeats 350000 in
private theorem gen_of_image [Algebra ℚ L] (E : IntermediateField ℚ L) (a b : E)
    (h : IntermediateField.adjoin ℚ ({(a : L), (b : L)} : Set L) = E) [A : Algebra ℚ E] :
    IntermediateField.adjoin ℚ ({a, b} : Set E) = ⊤ := by
  -- The algebra inherited from L and the rational cast on E need not
  -- agree definitionally when L carries the Hahn series algebra.
  have hA : A = (E.algebra' : Algebra ℚ E) := Subsingleton.elim _ _
  subst A
  rw [IntermediateField.adjoin_eq_top_iff_image_val, Set.image_insert_eq, Set.image_singleton]
  exact h

set_option maxHeartbeats 350000 in
private def descend {p : ℕ} (e : K →+* L) (a b : K) (u v : L)
    (ha : e a = u) (hb : e b = v) (P : Polynomial (Polynomial ℤ))
    (hm : P.Monic) (hd : P.natDegree = p + 1)
    (hr : (P.map (intEval u)).eval v = 0) : Relation p a b where
  poly := P
  monic := hm
  degree := hd
  root := by
    apply e.injective
    rw [map_value, ha, hb, map_zero, hr]

set_option maxHeartbeats 350000 in
private def of_expansion [Algebra ℚ K] (p : ℕ) [NeZero p] (J : ℚ⸨X⸩)
    (a b : K) (e : K →ₐ[ℚ] ℚ⸨X⸩)
    (ha : e a = J) (hb : e b = dilate p J)
    (hgen : IntermediateField.adjoin ℚ ({a, b} : Set K) = ⊤)
    (hp : 2 ≤ p) (hJ : IntegralPole J 1)
    (hw : ∃ w : K ≃ₐ[ℚ] K, w a = b ∧ w b = a ∧ Function.Involutive w) :
    Model p K where
  hp := hp
  x := a
  y := b
  gen := hgen
  e := e
  hx := ha.symm ▸ hJ
  hy := by rw [ha, hb]
  w := Classical.choose hw
  wx := (Classical.choose_spec hw).1
  wy := (Classical.choose_spec hw).2.1
  involutive := (Classical.choose_spec hw).2.2

end Abstract

variable (p : ℕ) [NeZero p] (J : ℚ⸨X⸩)

set_option maxHeartbeats 350000 in
def F : IntermediateField ℚ ℚ⸨X⸩ := ℚ⟮J, dilate p J⟯

set_option maxHeartbeats 350000 in
def x : F p J := AdjoinPair.gen₁ ℚ J (dilate p J)

set_option maxHeartbeats 350000 in
def y : F p J := AdjoinPair.gen₂ ℚ J (dilate p J)

set_option maxHeartbeats 350000 in
def expansion : F p J →ₐ[ℚ] ℚ⸨X⸩ :=
  (SubringClass.subtype (F p J)).toRatAlgHom

set_option maxHeartbeats 350000 in
@[simp] theorem expansion_x : expansion p J (x p J) = J := rfl
set_option maxHeartbeats 350000 in
@[simp] theorem expansion_y : expansion p J (y p J) = dilate p J := rfl

set_option maxHeartbeats 350000 in
theorem gen : IntermediateField.adjoin ℚ ({x p J, y p J} : Set (F p J)) = ⊤ :=
  gen_of_image (F p J) (x p J) (y p J) rfl

set_option maxHeartbeats 350000 in
def HasSwap : Prop :=
  ∃ w : F p J ≃ₐ[ℚ] F p J,
    w (x p J) = y p J ∧ w (y p J) = x p J ∧ Function.Involutive w

set_option maxHeartbeats 350000 in
def model (hp : 2 ≤ p) (hJ : IntegralPole J 1) (hw : HasSwap p J) :
    Model p (F p J) :=
  of_expansion p J (x p J) (y p J) (expansion p J)
    (expansion_x p J) (expansion_y p J) (gen p J) hp hJ hw

set_option maxHeartbeats 350000 in
/-- Descend a monic equation on the two series through the inclusion. -/
def relation (P : Polynomial (Polynomial ℤ)) (hm : P.Monic) (hd : P.natDegree = p + 1)
    (hr : (P.map (intEval J)).eval (dilate p J) = 0) :
    Relation p (x p J) (y p J) :=
  descend (p := p) (expansion p J).toRingHom (x p J) (y p J) J (dilate p J)
    (expansion_x p J) (expansion_y p J) P hm hd hr

end CuspField.Generated

end
end CuspFieldGenerated

section CuspFieldPrime

/-!
Specialization to the classical Laurent pair. Only the monic degree,
the unswapped equation and preservation of the relations under the
Fricke substitution are used from the modular-polynomial construction.
-/

noncomputable section

open scoped LaurentSeries
open Curve IntermediateField Module PrincipalPart

namespace CuspField.ClassicalJ

abbrev J : ℚ⸨X⸩ := PhiPrime.JOver ℚ

theorem integral_J : IntegralPole J 1 := by
  have h := PhiPrime.JOver_start ℚ
  refine ⟨fun z => ?_, fun z hz => ?_, ?_⟩
  · exact Subring.mem_bot.mpr ⟨PhiPrime.JInt.coeff z, rfl⟩
  · exact h.eq_zero z (by simpa only [Nat.cast_one] using hz)
  · simpa only [Nat.cast_one] using h.coeff_eq

variable (p : ℕ) [hp : Fact p.Prime]

abbrev K := ↥(Generated.F p J)

theorem hasSwap : Generated.HasSwap p J :=
  PhiPrime.exists_fricke_rat p (Generated.expansion p J).toRingHom
    (Generated.expansion_x p J) (Generated.expansion_y p J) (Generated.gen p J)

def model : Model p (K p) := Generated.model p J hp.out.two_le integral_J (hasSwap p)

theorem expansion_x : (model p).e (model p).x = J := Generated.expansion_x p J

/-- Supplies the classical-series comparison in the Hecke correspondence. -/
theorem expansion_complex :
    LaurentSeries.mapRingHom (algebraMap ℚ ℂ) ((model p).e (model p).x) = PhiPrime.J := by
  rw [expansion_x, J, PhiPrime.map_JOver, PhiPrime.JOver_complex]

def relation : Relation p (model p).x (model p).y :=
  Generated.relation p J (PhiPrime.Φ p) (PhiPrime.Φ_monic p)
    (PhiPrime.Φ_natDegree p) (PhiPrime.Φ_root_over p ℚ)

theorem functionField : IsFunctionField ℚ (K p) := (model p).functionField (relation p)

theorem degree : finrank ℚ⟮(model p).x⟯ (K p) = p + 1 :=
  (model p).degree_x (relation p)

theorem minpoly_eq :
    minpoly ℚ⟮(model p).x⟯ (model p).y =
      (PhiPrime.Φ p).map (PhiPrime.intEval (AdjoinSimple.gen ℚ (model p).x)) :=
  (model p).minpoly_y (relation p)

theorem poles_eq :
    poles ℚ (model p).x =
      Finsupp.single (model p).o 1 + Finsupp.single (model p).o' (p : ℤ) :=
  ((model p).exhaust_x (relation p)).1

theorem affine_iff {z : K p} :
    z ∈ (model p).o.affineRing ↔
      z ∈ integralOver ℚ {(model p).x} ∧ PoleLE ((model p).other z) 0 :=
  (model p).affine_iff_integral (relation p)

theorem hasPoles : HasPoles (model p).tests (p ^ 2 - 1) :=
  (model p).hasPoles (relation p)

end CuspField.ClassicalJ

end
end CuspFieldPrime
