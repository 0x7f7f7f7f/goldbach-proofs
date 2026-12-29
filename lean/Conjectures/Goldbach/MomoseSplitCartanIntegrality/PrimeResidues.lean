import Conjectures.Goldbach.MomoseSplitCartanIntegrality.HeckeRelations
import Mathlib
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TestProducts

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.PrimeResidues in the Goldbach archive (Apache-2.0).

section PrimeResidueRoots

/-!
The integral divisor of a multiset of roots. The coordinate none is the
point zero, which contributes to the degree even though its reciprocal
linear factor is one. All multiplicities are taken before cancellation.
-/

noncomputable section

open Polynomial HeckeRelations
open scoped Classical

namespace PrimeResidue

variable {K : Type*} [Field K]

/-- The point represented by a full divisor coordinate. -/
def point (K : Type*) [Field K] : Option Kˣ ≃ K :=
  (WithZero.withZeroUnitsEquiv (G := K)).toEquiv

theorem point_none : point K none = 0 := rfl

theorem point_some (u : Kˣ) : point K (some u) = (u : K) := rfl

def divisor (s : Multiset K) : Option Kˣ →₀ ℤ :=
  (s.map fun a => Finsupp.single ((point K).symm a) (1 : ℤ)).sum

theorem divisor_cons (a : K) (s : Multiset K) :
    divisor (a ::ₘ s) = Finsupp.single ((point K).symm a) (1 : ℤ) + divisor s := by
  simp only [divisor, Multiset.map_cons, Multiset.sum_cons]

theorem divisor_apply [DecidableEq K] (s : Multiset K) (x : Option Kˣ) :
    divisor s x = (s.count (point K x) : ℤ) := by
  induction s using Multiset.induction_on with
  | empty => simp [divisor]
  | cons a s ih =>
    rw [divisor_cons, Finsupp.add_apply, ih]
    by_cases h : point K x = a
    · subst a
      rw [Equiv.symm_apply_apply, Finsupp.single_eq_same, Multiset.count_cons_self,
        Nat.cast_add, Nat.cast_one, add_comm]
    · have hx : x ≠ (point K).symm a :=
        fun he => h ((congrArg (point K) he).trans ((point K).apply_symm_apply a))
      rw [Finsupp.single_eq_of_ne hx, zero_add, Multiset.count_cons_of_ne h]

theorem divisor_sum (s : Multiset K) :
    (divisor s).sum (fun _ n => n) = (s.card : ℤ) := by
  induction s using Multiset.induction_on with
  | empty => simp [divisor]
  | cons a s ih =>
    rw [divisor_cons, Finsupp.sum_add_index' (h := fun (_ : Option Kˣ) (n : ℤ) => n)
      (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index (h := fun (_ : Option Kˣ) (n : ℤ) => n) rfl, ih,
      Multiset.card_cons, Nat.cast_add, Nat.cast_one, add_comm]

theorem balanced_sub {s t : Multiset K} (h : s.card = t.card) :
    Balanced (divisor s - divisor t) := by
  have hz : (divisor s - divisor t).sum (fun _ n => n) = 0 := by
    rw [Finsupp.sum_sub_index (h := fun (_ : Option Kˣ) (n : ℤ) => n) (fun _ _ _ => rfl),
      divisor_sum, divisor_sum, h, sub_self]
  exact ((divisor s - divisor t).sum_option_index (fun _ n => n)
    (fun _ => rfl) (fun _ _ _ => rfl)).symm.trans hz

variable {S : PowerSeries K} (hS : PowerSeries.constantCoeff S = 0)

theorem residueFactors_add (m n : Kˣ →₀ ℤ) :
    residueFactors hS Units.val (m + n) =
      residueFactors hS Units.val m * residueFactors hS Units.val n :=
  Finsupp.prod_add_index' (f := m) (g := n)
    (h := fun x : Kˣ => fun z : ℤ => factor hS (x : K) ^ z)
    (fun _ => zpow_zero _) (fun _ _ _ => zpow_add _ _ _)

private theorem factors_single (x : Option Kˣ) :
    residueFactors hS Units.val (Finsupp.single x (1 : ℤ)).some = factor hS (point K x) := by
  cases x with
  | none =>
    apply Units.ext
    simp [residueFactors, point_none]
  | some u =>
    rw [Finsupp.some_single_some, residueFactors,
      Finsupp.prod_single_index (h := fun x : Kˣ => fun z : ℤ => factor hS (x : K) ^ z)
        (zpow_zero _), zpow_one, point_some]

private theorem reverse_linear (a : K) :
    aeval S (X - C a).reverse = (factor hS a : PowerSeries K) := by
  rw [Polynomial.reverse, natDegree_X_sub_C, reflect_sub, reflect_one_X, reflect_C, pow_one,
    map_sub, map_one, map_mul, aeval_C, aeval_X, PowerSeries.algebraMap_eq, factor_val]

private theorem reverse_product (s : Multiset K) :
    aeval S (s.map fun a => X - C a).prod.reverse =
      (residueFactors hS Units.val (divisor s).some : PowerSeries K) := by
  induction s using Multiset.induction_on with
  | empty =>
    have h1 : (1 : K[X]).reverse = 1 := by
      rw [Polynomial.reverse, natDegree_one, reflect_one, pow_zero]
    simp [h1, divisor, residueFactors]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, map_mul,
      reverse_linear hS, ih, divisor_cons, Finsupp.some_add, residueFactors_add, factors_single,
      Equiv.apply_symm_apply, Units.val_mul]

theorem aeval_reverse {P : K[X]} (hm : P.Monic) (hs : P.Splits) :
    aeval S P.reverse = (residueFactors hS Units.val (divisor P.roots).some : PowerSeries K) := by
  have he := reverse_product hS P.roots
  rw [← hs.eq_prod_roots_of_monic hm] at he
  exact he

/-- Clear a denominator unit in the full divisor, allowing common roots. -/
theorem quotient_of_mul (m n : Option Kˣ →₀ ℤ) {U : PowerSeries K}
    (h : U * (residueFactors hS Units.val n.some : PowerSeries K) =
      (residueFactors hS Units.val m.some : PowerSeries K)) :
    U = (residueFactors hS Units.val (m - n).some : PowerSeries K) := by
  apply (residueFactors hS Units.val n.some).isUnit.mul_left_inj.mp
  rw [h, ← Units.val_mul, ← residueFactors_add, ← Finsupp.some_add, sub_add_cancel]

end PrimeResidue

end
end PrimeResidueRoots

section PolyTestSeries

/-!
Equal-degree polynomial quotients in a reciprocal coordinate.
The two factors are evaluated separately so that reduction and further
coefficient changes use the same coordinate. Reflection at the common
degree also remembers factors of X, even when the reverse drops degree.
-/

noncomputable section

open scoped Polynomial

namespace MazurQuotient.PolyTest

variable {R S : Type*} [CommRing R] [CommRing S] {A B : ℤ[X]}

/-- The reciprocal polynomial evaluated in a chosen coordinate. -/
def factor (A : ℤ[X]) (t : R) : R :=
  A.reverse.eval₂ (Int.castRingHom R) t

def quotient (A B : ℤ[X]) (t : R) : R :=
  factor A t * Ring.inverse (factor B t)

theorem map_eval (A : ℤ[X]) (f : R →+* S) (x : R) :
    f (A.eval₂ (Int.castRingHom R) x) = A.eval₂ (Int.castRingHom S) (f x) := by
  rw [Polynomial.hom_eval₂]
  exact Polynomial.eval₂_congr (RingHom.ext_int _ _) rfl rfl

theorem map_factor (A : ℤ[X]) (f : R →+* S) (t : R) :
    f (factor A t) = factor A (f t) :=
  map_eval A.reverse f t

theorem factor_zero (hA : A.Monic) : factor A (0 : R) = 1 := by
  rw [factor, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_reverse, hA.leadingCoeff,
    map_one]

theorem factor_mul_pow {K : Type*} [Field K] (A : ℤ[X]) {x : K} (hx : x ≠ 0) :
    factor A x⁻¹ * x ^ A.natDegree = A.eval₂ (Int.castRingHom K) x := by
  letI : Invertible x := invertibleOfNonzero hx
  simpa only [factor, invOf_eq_inv] using
    Polynomial.eval₂_reverse_mul_pow (Int.castRingHom K) x A

/-- Cancel the common power of x. This includes degree zero. -/
theorem eval_div {K : Type*} [Field K] (hd : A.natDegree = B.natDegree)
    {x : K} (hx : x ≠ 0) :
    A.eval₂ (Int.castRingHom K) x / B.eval₂ (Int.castRingHom K) x = quotient A B x⁻¹ := by
  rw [← factor_mul_pow A hx, ← factor_mul_pow B hx, hd,
    mul_div_mul_right _ _ (pow_ne_zero _ hx), quotient, Ring.inverse_eq_inv, div_eq_mul_inv]

section Series

variable {T : PowerSeries R}

theorem constantCoeff_factor (hA : A.Monic) (hT : PowerSeries.constantCoeff T = 0) :
    PowerSeries.constantCoeff (factor A T) = 1 := by
  rw [map_factor, hT, factor_zero hA]

theorem isUnit_factor (hA : A.Monic) (hT : PowerSeries.constantCoeff T = 0) :
    IsUnit (factor A T) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_factor hA hT]
  exact isUnit_one

theorem quotient_mul (A : ℤ[X]) (hB : B.Monic) (hT : PowerSeries.constantCoeff T = 0) :
    quotient A B T * factor B T = factor A T :=
  Ring.inverse_mul_cancel_right _ _ (isUnit_factor hB hT)

/-- Covers evaluation on the Tate disc and arbitrary changes of coefficients. -/
theorem map_quotient (A : ℤ[X]) (hB : B.Monic) (hT : PowerSeries.constantCoeff T = 0)
    (f : PowerSeries R →+* S) : f (quotient A B T) = quotient A B (f T) := by
  unfold quotient
  rw [map_mul, (isUnit_factor hB hT).map_ringInverse f, map_factor, map_factor]

theorem constantCoeff_quotient (hA : A.Monic) (hB : B.Monic)
    (hT : PowerSeries.constantCoeff T = 0) :
    PowerSeries.constantCoeff (quotient A B T) = 1 := by
  rw [map_quotient A hB hT, hT, quotient, factor_zero hA, factor_zero hB,
    Ring.inverse_one, mul_one]

theorem factor_eq_aeval (A : ℤ[X]) (T : PowerSeries R) :
    factor A T = Polynomial.aeval T (A.reverse.map (Int.castRingHom R)) := by
  rw [factor, Polynomial.aeval_def, Polynomial.eval₂_map]
  exact Polynomial.eval₂_congr (RingHom.ext_int _ _) rfl rfl

/-- Monicity allows factoring the polynomial over the target before reversing it. -/
theorem factor_eq_aeval_reverse [Nontrivial R] (hA : A.Monic) (T : PowerSeries R) :
    factor A T = Polynomial.aeval T (A.map (Int.castRingHom R)).reverse := by
  rw [factor_eq_aeval]
  unfold Polynomial.reverse
  rw [hA.natDegree_map, Polynomial.reflect_map]

end Series

/-- Any nonzero coordinate vanishing at the origin is transcendental over
the coefficient field. The common degree lets us undo reflection after
reduction, including when either original polynomial has zero constant term. -/
theorem quotient_eq_one_iff {K : Type*} [Field K] {T : PowerSeries K}
    (hB : B.Monic) (hd : A.natDegree = B.natDegree)
    (hT : PowerSeries.constantCoeff T = 0) (hne : T ≠ 0) :
    quotient A B T = 1 ↔ A.map (Int.castRingHom K) = B.map (Int.castRingHom K) := by
  have ht : Transcendental K T := by
    apply Transcendental.of_not_isUnit hne
    rw [PowerSeries.isUnit_iff_constantCoeff, hT]
    simp
  rw [← (isUnit_factor hB hT).mul_left_inj, quotient_mul A hB hT, one_mul,
    factor_eq_aeval, factor_eq_aeval, (transcendental_iff_injective.mp ht).eq_iff]
  unfold Polynomial.reverse
  rw [← Polynomial.reflect_map, ← Polynomial.reflect_map, hd]
  constructor
  · intro he
    simpa only [Polynomial.reflect_reflect] using congrArg (Polynomial.reflect B.natDegree) he
  · exact fun he => congrArg (Polynomial.reflect B.natDegree) he

end MazurQuotient.PolyTest

end
end PolyTestSeries

section PolyTest

/-!
An integral monic quotient of equal degrees as a test on the Tate disc.
The same series can be reduced over any residue field before a Hecke
transform. Its Coleman logarithmic derivative detects distinct reductions
in all degrees.
-/

noncomputable section

open scoped Polynomial

namespace MazurQuotient

namespace PolyTest

variable {p : ℕ} [Fact p.Prime] {A : ℤ[X]} {z : ℂ_[p]}

theorem inv_j_eq_evalHom (hz : ‖z‖ < 1) :
    (TateUnit.j z)⁻¹ = YapNorm.evalHom hz (TateUnit.Jinv p) :=
  inv_inv (YapNorm.value (TateUnit.Jinv p) z)

/-- In particular, the denominator has no zero on the punctured Tate disc. -/
theorem eval_j_ne_zero (hA : A.Monic) (hz₀ : z ≠ 0) (hz : ‖z‖ < 1) :
    A.eval₂ (Int.castRingHom ℂ_[p]) (TateUnit.j z) ≠ 0 := by
  have hj := TateUnit.j_ne_zero (norm_pos_iff.mpr hz₀) hz
  have hu := (isUnit_factor hA (TateUnit.constantCoeff_Jinv p)).map (YapNorm.evalHom hz)
  rw [map_factor] at hu
  rw [← factor_mul_pow A hj, inv_j_eq_evalHom hz]
  exact mul_ne_zero hu.ne_zero (pow_ne_zero _ hj)

end PolyTest

/-- The rational function A/B, normalized to have value one at the cusp. -/
def polyTest (p : ℕ) [Fact p.Prime] (A B : ℤ[X]) (_hA : A.Monic) (hB : B.Monic)
    (hd : A.natDegree = B.natDegree) : Test p where
  fn z := A.eval₂ (Int.castRingHom _) z / B.eval₂ (Int.castRingHom _) z
  map ρ z := by rw [map_div₀, PolyTest.map_eval, PolyTest.map_eval]
  series := PolyTest.quotient A B (TateUnit.Jinv p)
  eval z hz₀ hz := by
    have hj := TateUnit.j_ne_zero (norm_pos_iff.mpr hz₀) hz
    rw [PolyTest.eval_div hd hj, PolyTest.inv_j_eq_evalHom hz]
    exact (PolyTest.map_quotient A hB (TateUnit.constantCoeff_Jinv p) (YapNorm.evalHom hz)).symm

variable (p : ℕ) [Fact p.Prime] {A B : ℤ[X]} (hA : A.Monic) (hB : B.Monic)
    (hd : A.natDegree = B.natDegree)

theorem polyTest_fn {K : Type} [Field K] (z : K) :
    (polyTest p A B hA hB hd).fn z =
      A.eval₂ (Int.castRingHom K) z / B.eval₂ (Int.castRingHom K) z := rfl

theorem polyTest_series :
    (polyTest p A B hA hB hd).series = PolyTest.quotient A B (TateUnit.Jinv p) := rfl

theorem polyTest_constant :
    PowerSeries.constantCoeff (polyTest p A B hA hB hd).series = 1 :=
  PolyTest.constantCoeff_quotient hA hB (TateUnit.constantCoeff_Jinv p)

section Coefficients

variable {R : Type*} [CommRing R] (f : ℤ_[p] →+* R)

theorem PolyTest.constantCoeff_map_Jinv :
    PowerSeries.constantCoeff (PowerSeries.map f (TateUnit.Jinv p)) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, TateUnit.constantCoeff_Jinv, map_zero]

theorem PolyTest.coeff_one_map_Jinv :
    PowerSeries.coeff 1 (PowerSeries.map f (TateUnit.Jinv p)) = 1 := by
  rw [PowerSeries.coeff_map, TateUnit.coeff_one_Jinv, map_one]

theorem polyTest_map_series :
    PowerSeries.map f (polyTest p A B hA hB hd).series =
      PolyTest.quotient A B (PowerSeries.map f (TateUnit.Jinv p)) :=
  PolyTest.map_quotient A hB (TateUnit.constantCoeff_Jinv p) (PowerSeries.map f)

/-- Clear the denominator in the target ring, where the polynomials can
be split into linear factors before taking a multiplicative transform. -/
theorem polyTest_map_series_mul [Nontrivial R] :
    let T := PowerSeries.map f (TateUnit.Jinv p)
    PowerSeries.map f (polyTest p A B hA hB hd).series *
      Polynomial.aeval T (B.map (Int.castRingHom R)).reverse =
        Polynomial.aeval T (A.map (Int.castRingHom R)).reverse := by
  dsimp only
  rw [polyTest_map_series, ← PolyTest.factor_eq_aeval_reverse hB,
    ← PolyTest.factor_eq_aeval_reverse hA]
  exact PolyTest.quotient_mul A hB (PolyTest.constantCoeff_map_Jinv p f)

end Coefficients

theorem polyTest_map_eq_one_iff {K : Type*} [Field K] (f : ℤ_[p] →+* K) :
    PowerSeries.map f (polyTest p A B hA hB hd).series = 1 ↔
      A.map (Int.castRingHom K) = B.map (Int.castRingHom K) := by
  rw [polyTest_map_series]
  refine PolyTest.quotient_eq_one_iff hB hd (PolyTest.constantCoeff_map_Jinv p f) ?_
  intro he
  have h := PolyTest.coeff_one_map_Jinv p f
  rw [he, map_zero] at h
  exact zero_ne_one h

theorem polyTest_mod_ne_one
    (hne : A.map (Int.castRingHom (ZMod p)) ≠ B.map (Int.castRingHom (ZMod p))) :
    PowerSeries.map PadicInt.toZMod (polyTest p A B hA hB hd).series ≠ 1 :=
  fun he => hne ((polyTest_map_eq_one_iff p hA hB hd PadicInt.toZMod).mp he)

theorem polyTest_logDerivative_ne_zero
    (hne : A.map (Int.castRingHom (ZMod p)) ≠ B.map (Int.castRingHom (ZMod p))) :
    YapNorm.logDerivative (YapNorm.coleman (polyTest p A B hA hB hd).series) ≠ 0 :=
  YapNorm.logDerivative_ne_zero (polyTest_constant p hA hB hd)
    (polyTest_mod_ne_one p hA hB hd hne)

end MazurQuotient

end
end PolyTest

section PrimeResidue

/-!
Split an integral test after reduction, using the roots of the two
reduced polynomials. No choice of lifts of the residue roots is needed.
-/

noncomputable section

open Polynomial HeckeRelations MazurQuotient

namespace PrimeResidue

variable (K : Type*) [Field K] {A B : ℤ[X]}

/-- Signed multiplicities in the full affine line, including the coordinate none. -/
def multiplicities (A B : ℤ[X]) : Option Kˣ →₀ ℤ :=
  divisor (A.map (Int.castRingHom K)).roots - divisor (B.map (Int.castRingHom K)).roots

theorem multiplicities_apply (A B : ℤ[X]) (x : Option Kˣ) :
    multiplicities K A B x =
      (rootMultiplicity (point K x) (A.map (Int.castRingHom K)) : ℤ) -
      (rootMultiplicity (point K x) (B.map (Int.castRingHom K)) : ℤ) := by
  classical
  rw [multiplicities, Finsupp.sub_apply, divisor_apply, divisor_apply, count_roots, count_roots]

theorem balanced [IsAlgClosed K] (hA : A.Monic) (hB : B.Monic)
    (hd : A.natDegree = B.natDegree) : Balanced (multiplicities K A B) := by
  unfold multiplicities
  apply balanced_sub
  rw [← (IsAlgClosed.splits (A.map (Int.castRingHom K))).natDegree_eq_card_roots,
    ← (IsAlgClosed.splits (B.map (Int.castRingHom K))).natDegree_eq_card_roots,
    hA.natDegree_map, hB.natDegree_map, hd]

theorem split [IsAlgClosed K] (p : ℕ) [Fact p.Prime] (f : ℤ_[p] →+* K)
    (hA : A.Monic) (hB : B.Monic) (hd : A.natDegree = B.natDegree) :
    PowerSeries.map f (polyTest p A B hA hB hd).series =
      (residueFactors (PolyTest.constantCoeff_map_Jinv p f) Units.val
        (multiplicities K A B).some : PowerSeries K) := by
  have hS := PolyTest.constantCoeff_map_Jinv p f
  have he := polyTest_map_series_mul p hA hB hd f
  dsimp only at he
  rw [aeval_reverse hS (hB.map (Int.castRingHom K)) (IsAlgClosed.splits _),
    aeval_reverse hS (hA.map (Int.castRingHom K)) (IsAlgClosed.splits _)] at he
  exact quotient_of_mul hS (divisor (A.map (Int.castRingHom K)).roots)
    (divisor (B.map (Int.castRingHom K)).roots) he

variable (p : ℕ) [Fact p.Prime]

abbrev k := AlgebraicClosure (ZMod p)

def reduction : ℤ_[p] →+* k p := red (algebraMap (ZMod p) (k p))

def S : PowerSeries (k p) := PowerSeries.map (reduction p) (TateUnit.Jinv p)

theorem constantCoeff_S : PowerSeries.constantCoeff (S p) = 0 :=
  PolyTest.constantCoeff_map_Jinv p (reduction p)

theorem coeff_one_S : PowerSeries.coeff 1 (S p) = 1 :=
  PolyTest.coeff_one_map_Jinv p (reduction p)

end PrimeResidue

end
end PrimeResidue
