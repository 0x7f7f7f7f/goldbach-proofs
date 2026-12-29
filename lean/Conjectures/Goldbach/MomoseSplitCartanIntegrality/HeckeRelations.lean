import Mathlib
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.IntegralNorm
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.HeckeDuality
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ColemanLogarithms

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.HeckeRelations in the Goldbach archive (Apache-2.0).

section HeckeRelationsFactors

/-!
The residue-field part of InertAll §6.2, equation (11).
Signed multiplicities are exponents in the group of power series units.
The simple fractions are separated directly in k[[T]] by subtracting
their constant terms and cancelling the common parameter S.
-/

noncomputable section

open PowerSeries

namespace HeckeRelations

section Units

variable {R R' ι : Type*} [CommRing R] [CommRing R']

def principal (F : PowerSeries R) (h : constantCoeff F = 1) : (PowerSeries R)ˣ :=
  (isUnit_iff_constantCoeff.mpr (h.symm ▸ isUnit_one)).unit

@[simp] theorem principal_val (F : PowerSeries R) (h : constantCoeff F = 1) :
    (principal F h : PowerSeries R) = F := rfl

def mapUnit (f : R →+* R') : (PowerSeries R)ˣ →* (PowerSeries R')ˣ :=
  Units.map (PowerSeries.map f).toMonoidHom

@[simp] theorem mapUnit_val (f : R →+* R') (u : (PowerSeries R)ˣ) :
    (mapUnit f u : PowerSeries R') = PowerSeries.map f u := rfl

def dlog (u : (PowerSeries R)ˣ) : PowerSeries R :=
  derivative (u : PowerSeries R) * ↑u⁻¹

theorem dlog_spec (u : (PowerSeries R)ˣ) :
    dlog u * (u : PowerSeries R) = derivative (u : PowerSeries R) := by
  rw [dlog, mul_assoc, Units.inv_mul, mul_one]

theorem dlog_eq_of_mul (u : (PowerSeries R)ˣ) (y : PowerSeries R)
    (hy : y * (u : PowerSeries R) = derivative (u : PowerSeries R)) : dlog u = y := by
  rw [dlog, ← hy, mul_assoc, Units.mul_inv, mul_one]

@[simp] theorem dlog_one : dlog (1 : (PowerSeries R)ˣ) = 0 := by
  rw [dlog, Units.val_one, derivative_one, zero_mul]

theorem dlog_mul (u v : (PowerSeries R)ˣ) : dlog (u * v) = dlog u + dlog v := by
  apply dlog_eq_of_mul
  rw [Units.val_mul, derivative.leibniz, smul_eq_mul, smul_eq_mul, ← dlog_spec u, ← dlog_spec v]
  ring

theorem dlog_inv (u : (PowerSeries R)ˣ) : dlog u⁻¹ = -dlog u := by
  rw [eq_neg_iff_add_eq_zero, ← dlog_mul, inv_mul_cancel, dlog_one]

theorem dlog_pow (u : (PowerSeries R)ˣ) (n : ℕ) : dlog (u ^ n) = n • dlog u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, dlog_mul, ih, succ_nsmul]

theorem dlog_zpow (u : (PowerSeries R)ˣ) (m : ℤ) : dlog (u ^ m) = m • dlog u := by
  cases m with
  | ofNat n =>
    change dlog (u ^ (n : ℤ)) = (n : ℤ) • dlog u
    rw [zpow_natCast, natCast_zsmul, dlog_pow]
  | negSucc n =>
    change dlog (u ^ (-((n + 1 : ℕ) : ℤ))) = (-((n + 1 : ℕ) : ℤ)) • dlog u
    rw [zpow_neg, dlog_inv, zpow_natCast, dlog_pow, neg_smul, natCast_zsmul]

theorem dlog_prod (s : Finset ι) (u : ι → (PowerSeries R)ˣ) :
    dlog (∏ i ∈ s, u i) = ∑ i ∈ s, dlog (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, dlog_mul, ih, Finset.sum_insert hi]

theorem map_derivative (f : R →+* R') (F : PowerSeries R) :
    PowerSeries.map f (derivative F) = derivative (PowerSeries.map f F) := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_map, coeff_derivative, map_mul, map_add, map_natCast, map_one]

theorem map_dlog (f : R →+* R') (u : (PowerSeries R)ˣ) :
    PowerSeries.map f (dlog u) = dlog (mapUnit f u) := by
  rw [dlog, map_mul, map_derivative]
  rfl

end Units

section Fractions

variable {k J : Type*} [Field k] {S : PowerSeries k}

def factor (hS : constantCoeff S = 0) (a : k) : (PowerSeries k)ˣ :=
  principal (1 - C a * S) (by simp [hS])

@[simp] theorem factor_val (hS : constantCoeff S = 0) (a : k) :
    (factor hS a : PowerSeries k) = 1 - C a * S := rfl

def frac (hS : constantCoeff S = 0) (a : k) : PowerSeries k := ↑(factor hS a)⁻¹

theorem frac_spec (hS : constantCoeff S = 0) (a : k) : (1 - C a * S) * frac hS a = 1 :=
  Units.mul_inv (factor hS a)

@[simp] theorem constant_frac (hS : constantCoeff S = 0) (a : k) :
    constantCoeff (frac hS a) = 1 := by
  simpa [hS] using congrArg (constantCoeff (R := k)) (frac_spec hS a)

theorem dlog_factor (hS : constantCoeff S = 0) (a : k) :
    dlog (factor hS a) = -derivative S * (C a * frac hS a) := by
  change derivative (1 - C a * S) * frac hS a = _
  rw [map_sub, derivative_one, derivative.leibniz, derivative_C, smul_zero, smul_eq_mul]
  ring

private theorem sum_zero (hS : constantCoeff S = 0) (a : J → k) (s : Finset J)
    (c : J → k) (hc : ∑ i ∈ s, C (c i) * frac hS (a i) = 0) :
    ∑ i ∈ s, c i = 0 := by
  simpa only [map_sum, map_mul, constantCoeff_C, constant_frac, mul_one, map_zero] using
    congrArg (constantCoeff (R := k)) hc

/-- A relation among the fractions remains a relation after multiplying
each coefficient by its point. This is the difference quotient by S. -/
private theorem shift (hS : constantCoeff S = 0) (hne : S ≠ 0)
    (a : J → k) (s : Finset J) (c : J → k)
    (hc : ∑ i ∈ s, C (c i) * frac hS (a i) = 0) :
    ∑ i ∈ s, C (a i * c i) * frac hS (a i) = 0 := by
  have he (i : J) : S * (C (a i * c i) * frac hS (a i)) =
      C (c i) * frac hS (a i) - C (c i) := by
    rw [map_mul]
    linear_combination -C (c i) * frac_spec hS (a i)
  suffices hm : S * (∑ i ∈ s, C (a i * c i) * frac hS (a i)) = 0 from
    (mul_eq_zero.mp hm).resolve_left hne
  rw [Finset.mul_sum]
  simp_rw [he]
  rw [Finset.sum_sub_distrib, hc, ← map_sum, sum_zero hS a s c hc, map_zero, sub_zero]

/-- Simple fractions at distinct points are independent even in
positive characteristic. No substitution inverse or rational-function
field is required. -/
theorem fractions_independent (hS : constantCoeff S = 0) (hne : S ≠ 0)
    (a : J → k) (ha : Function.Injective a) (s : Finset J) (c : J → k)
    (hc : ∑ i ∈ s, C (c i) * frac hS (a i) = 0) : ∀ i ∈ s, c i = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert j s hj ih =>
    have hshift := shift hS hne a (insert j s) c hc
    have hkill : ∑ i ∈ insert j s, C ((a i - a j) * c i) * frac hS (a i) = 0 := by
      calc
        _ = (∑ i ∈ insert j s, C (a i * c i) * frac hS (a i)) -
            C (a j) * (∑ i ∈ insert j s, C (c i) * frac hS (a i)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_mul, map_sub, map_mul]
          ring
        _ = 0 := by rw [hshift, hc, mul_zero, sub_zero]
    rw [Finset.sum_insert hj, sub_self, zero_mul, map_zero, zero_mul, zero_add] at hkill
    have hs (i : J) (hi : i ∈ s) : c i = 0 := by
      have hij : i ≠ j := fun e => hj (e ▸ hi)
      exact (mul_eq_zero.mp (ih (fun t => (a t - a j) * c t) hkill i hi)).resolve_left
        (sub_ne_zero.mpr (ha.ne hij))
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have h := sum_zero hS a _ c hc
      rwa [Finset.sum_insert hj, Finset.sum_eq_zero hs, add_zero] at h
    · exact hs i hi

variable [Fintype J]

def factors (hS : constantCoeff S = 0) (a : J → k) (m : J → ℤ) : (PowerSeries k)ˣ :=
  ∏ j, factor hS (a j) ^ m j

theorem factors_add (hS : constantCoeff S = 0) (a : J → k) (m n : J → ℤ) :
    factors hS a (fun j => m j + n j) = factors hS a m * factors hS a n := by
  simp only [factors, zpow_add, Finset.prod_mul_distrib]

theorem factors_scale (hS : constantCoeff S = 0) (a : J → k) (m : J → ℤ) (r : ℕ) :
    factors hS a (fun j => (r : ℤ) * m j) = factors hS a m ^ r := by
  unfold factors
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact (zpow_mul' (factor hS (a j)) (r : ℤ) (m j)).trans (zpow_natCast _ r)

theorem factors_prod {ι : Type*} (hS : constantCoeff S = 0) (a : J → k)
    (m : ι → J → ℤ) (s : Finset ι) (r : ι → ℕ) :
    (∏ i ∈ s, factors hS a (m i) ^ r i) =
      factors hS a (fun j => ∑ i ∈ s, (r i : ℤ) * m i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [factors]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, ih]
    simp_rw [Finset.sum_insert hi]
    rw [factors_add, factors_scale]

/-- The first digit of every signed multiplicity is detected by dlog.
The factor for the point zero is omitted because it is identically one. -/
theorem dvd_of_dlog_factors_eq_zero (p : ℕ) [CharP k p]
    (hS : constantCoeff S = 0) (hlin : coeff 1 S ≠ 0)
    (a : J → k) (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (m : J → ℤ) (h : dlog (factors hS a m) = 0) :
    ∀ j, (p : ℤ) ∣ m j := by
  have hder : derivative S ≠ 0 := by
    intro e
    have he := congrArg (coeff (R := k) 0) e
    apply hlin
    simpa [coeff_derivative] using he
  have hne : S ≠ 0 := fun e => hlin (by rw [e, map_zero])
  have hsum : -derivative S * (∑ j, C ((m j : k) * a j) * frac hS (a j)) = 0 := by
    rw [← h, factors, dlog_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dlog_zpow, dlog_factor, zsmul_eq_mul, map_mul, map_intCast]
    ring
  have hw := (mul_eq_zero.mp hsum).resolve_left (neg_ne_zero.mpr hder)
  intro j
  have hj := fractions_independent hS hne a ha Finset.univ
    (fun i => (m i : k) * a i) hw j (Finset.mem_univ j)
  exact (CharP.intCast_eq_zero_iff k p (m j)).mp ((mul_eq_zero.mp hj).resolve_right (ha0 j))

end Fractions
end HeckeRelations

end
end HeckeRelationsFactors

section HeckeRelationsFrobenius

/-!
Repeated division of the multiplicities in InertAll (11). An admissible
family only needs to lift p-th roots that already exist in the residue
series ring. The final section constructs the residue root over the prime
field by selecting the coefficients of indices divisible by p.
-/

noncomputable section

open PowerSeries

namespace HeckeRelations

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k]

section Filtration

variable [CharP k p]
variable {R J : Type*} [CommRing R] [IsDomain R] [CharZero R] [Fintype J]

/-- A residue p-th root of an admissible unit lifts to an admissible
p-th root with the specified reduction. -/
def LiftsRoots (p : ℕ) (ρ : R →+* k) (P : (PowerSeries R)ˣ → Prop) : Prop :=
  ∀ u, P u → ∀ v : (PowerSeries k)ˣ, mapUnit ρ u = v ^ p →
    ∃ w, P w ∧ mapUnit ρ w = v ∧ u = w ^ p

/-- Finite precision form of (11). This detects every digit of the
multiplicities, including those invisible to the first logarithmic derivative. -/
theorem dlog_dvd_iff (ρ : R →+* k) (P : (PowerSeries R)ˣ → Prop)
    (hroot : LiftsRoots p ρ P) {S : PowerSeries k}
    (hS : constantCoeff S = 0) (hlin : coeff 1 S ≠ 0)
    (a : J → k) (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (n : ℕ) (u : (PowerSeries R)ˣ) (m : J → ℤ)
    (hu : P u) (hsplit : mapUnit ρ u = factors hS a m) :
    (p : PowerSeries R) ^ n ∣ dlog u ↔ ∀ j, (p : ℤ) ^ n ∣ m j := by
  have hpR : (p : PowerSeries R) ≠ 0 := by
    intro h
    have h' := congrArg (constantCoeff (R := R)) h
    rw [map_natCast, map_zero] at h'
    exact (Nat.cast_ne_zero.mpr hp.out.ne_zero) h'
  have hpZ : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  induction n generalizing u m with
  | zero => simp
  | succ n ih =>
    by_cases h : ∀ j, (p : ℤ) ∣ m j
    · change ∀ j, ∃ z : ℤ, m j = (p : ℤ) * z at h
      choose b hb using h
      have hm : m = fun j => (p : ℤ) * b j := funext hb
      rw [hm, factors_scale] at hsplit
      obtain ⟨w, hw, hwred, huw⟩ := hroot u hu _ hsplit
      rw [huw, dlog_pow, nsmul_eq_mul, pow_succ', mul_dvd_mul_iff_left hpR]
      refine Iff.trans (ih w b hw hwred) ?_
      exact forall_congr' fun j => by rw [hb j, pow_succ', mul_dvd_mul_iff_left hpZ]
    · refine iff_of_false (fun hd => h ?_) (fun he => h fun j =>
        (dvd_pow_self _ (Nat.succ_ne_zero n)).trans (he j))
      obtain ⟨y, hy⟩ := (dvd_pow_self _ (Nat.succ_ne_zero n)).trans hd
      have hzero : PowerSeries.map ρ (dlog u) = 0 := by
        let : CharP (PowerSeries k) p :=
          charP_of_injective_ringHom (PowerSeries.C_injective (R := k)) p
        rw [hy, map_mul, map_natCast, CharP.cast_eq_zero _ p, zero_mul]
      rw [map_dlog, hsplit] at hzero
      exact dvd_of_dlog_factors_eq_zero p hS hlin a ha ha0 m hzero

end Filtration

section Residue

/-- Reduction followed by any embedding of the prime residue field. -/
def red (e : ZMod p →+* k) : ℤ_[p] →+* k := e.comp PadicInt.toZMod

theorem red_pow (e : ZMod p →+* k) (x : ℤ_[p]) : red e x ^ p = red e x := by
  rw [red, RingHom.comp_apply, ← map_pow, ZMod.pow_card]

theorem red_eq_iff (e : ZMod p →+* k) (F G : PowerSeries ℤ_[p]) :
    PowerSeries.map (red e) F = PowerSeries.map (red e) G ↔
      PowerSeries.map PadicInt.toZMod F = PowerSeries.map PadicInt.toZMod G :=
  (PowerSeries.map_injective e e.injective).eq_iff

variable [CharP k p]

theorem coeff_frobenius (F : PowerSeries k) (n : ℕ) :
    coeff (p * n) (F ^ p) = coeff n F ^ p := by
  rw [← PowerSeries.map_frobenius_expand p hp.out.ne_zero, coeff_map,
    coeff_expand_mul, frobenius_def]

def everyP (F : PowerSeries ℤ_[p]) : PowerSeries ℤ_[p] :=
  PowerSeries.mk fun n => coeff (p * n) F

@[simp] theorem constant_everyP (F : PowerSeries ℤ_[p]) :
    constantCoeff (everyP F) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, everyP, coeff_mk, mul_zero,
    coeff_zero_eq_constantCoeff_apply]

/-- Even when the factorization is over an algebraic closure, its root
is already the reduction of an integral series over the original base. -/
theorem red_everyP (e : ZMod p →+* k) {F : PowerSeries ℤ_[p]} {V : PowerSeries k}
    (h : PowerSeries.map (red e) F = V ^ p) :
    PowerSeries.map (red e) (everyP F) = V := by
  apply PowerSeries.ext
  intro n
  have hc := congrArg (coeff (R := k) (p * n)) h
  rw [coeff_map, coeff_frobenius] at hc
  rw [coeff_map, everyP, coeff_mk]
  apply (frobenius k p).injective
  rw [frobenius_def, frobenius_def, red_pow, hc]

end Residue
end HeckeRelations

end
end HeckeRelationsFrobenius

section HeckeRelationsPadic

/-!
From integer powers at all finite precisions to the full p-adic weight
relation in InertAll (11). Only the finitely many weights in s are scaled.
-/

noncomputable section

open PowerSeries

namespace HeckeRelations

variable {ι J : Type*} {p : ℕ} [hp : Fact p.Prime]

/-- Test ordinary nonnegative integer exponents at every precision.
The matrix of divisor multiplicities is signed. -/
def Tests (s : Finset ι) (D : ι → PowerSeries ℤ_[p]) (m : ι → J → ℤ) : Prop :=
  ∀ (n : ℕ) (r : ι → ℕ),
    (p : PowerSeries ℤ_[p]) ^ n ∣ (∑ i ∈ s, r i • D i) ↔
      ∀ j, (p : ℤ) ^ n ∣ (∑ i ∈ s, (r i : ℤ) * m i j)

private theorem series_zero {F : PowerSeries ℤ_[p]}
    (h : ∀ n : ℕ, (p : PowerSeries ℤ_[p]) ^ n ∣ F) : F = 0 := by
  apply PowerSeries.ext
  intro i
  rw [map_zero]
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  rw [map_zero, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  obtain ⟨G, hG⟩ := h n
  have hc : C ((p : ℤ_[p]) ^ n) = (p : PowerSeries ℤ_[p]) ^ n := by
    rw [map_pow, map_natCast]
  exact ⟨coeff i G, by rw [hG, ← hc, coeff_C_mul]⟩

namespace Tests

variable {s : Finset ι} {D : ι → PowerSeries ℤ_[p]} {m : ι → J → ℤ}

/-- The n-th test can use the canonical representatives modulo p^n.
The p-adic logarithmic derivative is needed only modulo the same p^n. -/
theorem at_precision (h : Tests s D m) (w : ι → ℤ_[p]) (n : ℕ) :
    (p : PowerSeries ℤ_[p]) ^ n ∣ (∑ i ∈ s, C (w i) * D i) ↔
      ∀ j, PadicInt.toZModPow n (∑ i ∈ s, w i * (m i j : ℤ_[p])) = 0 := by
  let r : ι → ℕ := fun i => (PadicInt.toZModPow n (w i)).val
  have hdiff : (p : PowerSeries ℤ_[p]) ^ n ∣
      (∑ i ∈ s, C (w i) * D i) - ∑ i ∈ s, r i • D i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    have hi : (p : ℤ_[p]) ^ n ∣ w i - (r i : ℤ_[p]) := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
        map_sub, map_natCast]
      exact sub_eq_zero.mpr (ZMod.natCast_zmod_val _).symm
    have hc := map_dvd (C (R := ℤ_[p])) hi
    rw [map_pow, map_natCast, map_sub, map_natCast] at hc
    rw [nsmul_eq_mul, ← sub_mul]
    exact dvd_mul_of_dvd_left hc _
  rw [dvd_iff_dvd_of_dvd_sub hdiff, h n r]
  refine forall_congr' fun j => ?_
  rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, r, ZMod.natCast_zmod_val,
    map_sum, map_mul, map_intCast]

theorem integral_weights (h : Tests s D m) (w : ι → ℤ_[p]) :
    (∑ i ∈ s, C (w i) * D i) = 0 ↔
      ∀ j, (∑ i ∈ s, w i * (m i j : ℤ_[p])) = 0 := by
  constructor
  · intro hzero j
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    rw [map_zero]
    exact (h.at_precision w n).mp (by rw [hzero]; exact dvd_zero _) j
  · intro hw
    apply series_zero
    intro n
    exact (h.at_precision w n).mpr fun j => by rw [hw j, map_zero]

theorem cast_weights (h : Tests s D m) (w : ι → ℤ_[p]) :
    (∑ i ∈ s, (w i : ℚ_[p]) • PowerSeries.map PadicInt.Coe.ringHom (D i)) = 0 ↔
      ∀ j, (∑ i ∈ s, (w i : ℚ_[p]) * (m i j : ℚ_[p])) = 0 := by
  let f : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
  have hf : Function.Injective f := fun _ _ he => PadicInt.coe_inj.mp he
  have hc : PowerSeries.map f (∑ i ∈ s, C (w i) * D i) =
      ∑ i ∈ s, (w i : ℚ_[p]) • PowerSeries.map PadicInt.Coe.ringHom (D i) := by
    simp only [map_sum, map_mul, PowerSeries.map_C, smul_eq_C_mul, f,
      PadicInt.Coe.ringHom_apply]
  rw [← hc, ← map_zero (PowerSeries.map f), (PowerSeries.map_injective f hf).eq_iff,
    h.integral_weights]
  refine forall_congr' fun j => ?_
  rw [← PadicInt.coe_eq_zero, PadicInt.coe_sum]
  simp only [PadicInt.coe_mul, PadicInt.coe_intCast]

/-- Full weights in the fraction field. A single nonzero common
denominator works for the whole finite set of indices. -/
theorem rational_weights (h : Tests s D m) (w : ι → ℚ_[p]) :
    (∑ i ∈ s, w i • PowerSeries.map PadicInt.Coe.ringHom (D i)) = 0 ↔
      ∀ j, (∑ i ∈ s, w i * (m i j : ℚ_[p])) = 0 := by
  classical
  obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ_[p]) s w
  let d : ℚ_[p] := ((t : ℤ_[p]) : ℚ_[p])
  have hd : d ≠ 0 := PadicInt.coe_ne_zero.mpr (nonZeroDivisors.ne_zero t.property)
  have he : ∀ i ∈ s, ∃ b : ℤ_[p], (b : ℚ_[p]) = d * w i := by
    intro i hi
    obtain ⟨b, hb⟩ := ht i hi
    rw [Algebra.smul_def] at hb
    exact ⟨b, hb⟩
  choose! b hb using he
  have hs : d • (∑ i ∈ s, w i • PowerSeries.map PadicInt.Coe.ringHom (D i)) =
      ∑ i ∈ s, (b i : ℚ_[p]) • PowerSeries.map PadicInt.Coe.ringHom (D i) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [smul_smul, hb i hi]
  have hm (j : J) : d * (∑ i ∈ s, w i * (m i j : ℚ_[p])) =
      ∑ i ∈ s, (b i : ℚ_[p]) * (m i j : ℚ_[p]) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [hb i hi, mul_assoc]
  rw [← smul_eq_zero_iff_right hd, hs, h.cast_weights]
  exact forall_congr' fun j => by rw [← hm j, mul_eq_zero_iff_left hd]

end Tests
end HeckeRelations

end
end HeckeRelationsPadic

section HeckeRelations

/-!
InertAll §6.2 (11) for normalized norm-fixed series. Coleman uniqueness
lifts a residue p-th root, so division of the exponent vector is exact in
characteristic zero. The converse uses the same division at every digit.
-/

noncomputable section

open PowerSeries

namespace HeckeRelations

variable {p : ℕ} [hp : Fact p.Prime] {ι J k : Type*} [Field k] [CharP k p]

def Fixed (u : (PowerSeries ℤ_[p])ˣ) : Prop :=
  constantCoeff (u : PowerSeries ℤ_[p]) = 1 ∧
    YapNorm.formalNorm p (u : PowerSeries ℤ_[p]) = (u : PowerSeries ℤ_[p])

namespace Fixed

variable {u v : (PowerSeries ℤ_[p])ˣ}

theorem one : Fixed (1 : (PowerSeries ℤ_[p])ˣ) := by
  have h := YapNorm.norm_fixed (1 : PowerSeries ℤ_[p])
  rw [YapNorm.coleman_one] at h
  exact ⟨map_one _, h⟩

theorem mul (hu : Fixed u) (hv : Fixed v) : Fixed (u * v) := by
  constructor
  · rw [Units.val_mul, map_mul, hu.1, hv.1, one_mul]
  · rw [Units.val_mul, YapNorm.norm_mul_series hp.out.pos, hu.2, hv.2]

theorem pow (hu : Fixed u) (r : ℕ) : Fixed (u ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul hu

theorem prod (s : Finset ι) (G : ι → (PowerSeries ℤ_[p])ˣ)
    (hG : ∀ i ∈ s, Fixed (G i)) : Fixed (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hG i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => hG j (Finset.mem_insert_of_mem hj))

theorem coleman_eq (hu : Fixed u) :
    YapNorm.coleman (u : PowerSeries ℤ_[p]) = (u : PowerSeries ℤ_[p]) :=
  (YapNorm.norm_unique hu.2 (YapNorm.norm_fixed _) (YapNorm.lift_dvd _)).symm

theorem eq_of_red (e : ZMod p →+* k) (hu : Fixed u) (hv : Fixed v)
    (he : mapUnit (red e) u = mapUnit (red e) v) : u = v := by
  have hr : PowerSeries.map (red e) (u : PowerSeries ℤ_[p]) =
      PowerSeries.map (red e) (v : PowerSeries ℤ_[p]) :=
    congrArg (fun x : (PowerSeries k)ˣ => (x : PowerSeries k)) he
  have h := (YapNorm.coleman_eq_iff _ _).mpr ((red_eq_iff e _ _).mp hr)
  rw [hu.coleman_eq, hv.coleman_eq] at h
  exact Units.ext h

end Fixed

/-- Extract the p-divisible indices, then take the canonical Coleman lift.
Both its reduction and its p-th power are prescribed. -/
theorem coleman_lifts_roots (e : ZMod p →+* k) :
    LiftsRoots p (red e) (Fixed (p := p)) := by
  intro u hu v hred
  let F := everyP (u : PowerSeries ℤ_[p])
  have hF : constantCoeff F = 1 := (constant_everyP _).trans hu.1
  let w := principal (YapNorm.coleman F) (YapNorm.constant_coleman hF)
  have hw : Fixed w := ⟨YapNorm.constant_coleman hF, YapNorm.norm_fixed F⟩
  have hr : PowerSeries.map (red e) (u : PowerSeries ℤ_[p]) = (v : PowerSeries k) ^ p :=
    congrArg (fun x : (PowerSeries k)ˣ => (x : PowerSeries k)) hred
  have hwred : mapUnit (red e) w = v := by
    apply Units.ext
    have h : PowerSeries.map (red e) (YapNorm.coleman F) = PowerSeries.map (red e) F :=
      (red_eq_iff e _ _).mpr (YapNorm.coleman_mod F)
    exact h.trans (red_everyP e hr)
  refine ⟨w, hw, hwred, Fixed.eq_of_red e hu (hw.pow p) ?_⟩
  rw [map_pow, hwred, hred]

variable [Fintype J] {S : PowerSeries k}

/-- The finite precision tests for an arbitrary finite product of the
given normalized series. Only the chosen indices need to split. -/
theorem tests_of_split (e : ZMod p →+* k)
    (hS : constantCoeff S = 0) (hlin : coeff 1 S ≠ 0)
    (a : J → k) (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (s : Finset ι) (G : ι → (PowerSeries ℤ_[p])ˣ) (m : ι → J → ℤ)
    (hG : ∀ i ∈ s, Fixed (G i))
    (hsplit : ∀ i ∈ s, mapUnit (red e) (G i) = factors hS a (m i)) :
    Tests s (fun i => dlog (G i)) m := by
  intro n r
  let u := ∏ i ∈ s, G i ^ r i
  let M : J → ℤ := fun j => ∑ i ∈ s, (r i : ℤ) * m i j
  have hu : Fixed u := Fixed.prod s _ fun i hi => (hG i hi).pow (r i)
  have hr : mapUnit (red e) u = factors hS a M := by
    unfold u M
    rw [map_prod, ← factors_prod]
    exact Finset.prod_congr rfl fun i hi => by rw [map_pow, hsplit i hi]
  have h := dlog_dvd_iff (red e) Fixed (coleman_lifts_roots e)
    hS hlin a ha ha0 n u M hu hr
  simpa only [u, M, dlog_prod, dlog_pow] using h

/-- Equation (11) for the actual norm-fixed series, with signed divisor
orders. The local coordinate S can have any nonzero linear coefficient. -/
theorem logDerivative_relation (e : ZMod p →+* k)
    (hS : constantCoeff S = 0) (hlin : coeff 1 S ≠ 0)
    (a : J → k) (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (s : Finset ι) (G : ι → PowerSeries ℤ_[p]) (m : ι → J → ℤ)
    (h0 : ∀ i, constantCoeff (G i) = 1)
    (hG : ∀ i ∈ s, YapNorm.formalNorm p (G i) = G i)
    (hsplit : ∀ i ∈ s, PowerSeries.map (red e) (G i) =
      (factors hS a (m i) : PowerSeries k)) (w : ι → ℚ_[p]) :
    (∑ i ∈ s, w i • PowerSeries.map PadicInt.Coe.ringHom
      (YapNorm.logDerivative (G i))) = 0 ↔
      ∀ j, (∑ i ∈ s, w i * (m i j : ℚ_[p])) = 0 := by
  let U := fun i => principal (G i) (h0 i)
  have hU : ∀ i ∈ s, Fixed (U i) := fun i hi => ⟨h0 i, hG i hi⟩
  have hr : ∀ i ∈ s, mapUnit (red e) (U i) = factors hS a (m i) :=
    fun i hi => Units.ext (hsplit i hi)
  have hd (i : ι) : dlog (U i) = YapNorm.logDerivative (G i) :=
    dlog_eq_of_mul _ _ (YapNorm.logDerivative_mul (h0 i))
  have ht := tests_of_split e hS hlin a ha ha0 s U m hU hr
  simpa only [hd] using ht.rational_weights w

/-- Version for input series before the Coleman lift. All residue
factorizations are checked on the input, without computing the lift. -/
theorem coleman_relation (e : ZMod p →+* k)
    (hS : constantCoeff S = 0) (hlin : coeff 1 S ≠ 0)
    (a : J → k) (ha : Function.Injective a) (ha0 : ∀ j, a j ≠ 0)
    (s : Finset ι) (F : ι → PowerSeries ℤ_[p]) (m : ι → J → ℤ)
    (h0 : ∀ i, constantCoeff (F i) = 1)
    (hsplit : ∀ i ∈ s, PowerSeries.map (red e) (F i) =
      (factors hS a (m i) : PowerSeries k)) (w : ι → ℚ_[p]) :
    (∑ i ∈ s, w i • PowerSeries.map PadicInt.Coe.ringHom
      (YapNorm.logDerivative (YapNorm.coleman (F i)))) = 0 ↔
      ∀ j, (∑ i ∈ s, w i * (m i j : ℚ_[p])) = 0 := by
  refine logDerivative_relation e hS hlin a ha ha0 s (fun i => YapNorm.coleman (F i)) m
    (fun i => YapNorm.constant_coleman (h0 i)) (fun i _ => YapNorm.norm_fixed _) ?_ w
  intro i hi
  exact ((red_eq_iff e _ _).mpr (YapNorm.coleman_mod (F i))).trans (hsplit i hi)

end HeckeRelations

end
end HeckeRelations

section HeckeRelationsColumns

/-!
Rational divisor columns in InertAll (11). A column has finite support,
but its ambient point set and the set of operators may both be infinite.
The missing coordinate at zero is recovered from the degree.
-/

noncomputable section

open scoped TensorProduct

namespace HeckeRelations

variable {ι X K : Type*} [Field K] [Algebra ℚ K]

def column (m : X →₀ ℤ) : X →₀ ℚ :=
  m.mapRange (fun z : ℤ => (z : ℚ)) (by simp)

@[simp] theorem column_apply (m : X →₀ ℤ) (x : X) :
    column m x = (m x : ℚ) := rfl

theorem columns_tensor_iff (m : ι → X →₀ ℤ) (s : Finset ι) (w : ι → K) :
    (∑ i ∈ s, w i ⊗ₜ[ℚ] column (m i)) = 0 ↔
      ∀ x, (∑ i ∈ s, w i * (m i x : K)) = 0 := by
  classical
  rw [← (TensorProduct.finsuppScalarRight ℚ K K X).map_eq_zero_iff, map_sum, Finsupp.ext_iff]
  simp only [Finsupp.finsetSum_apply, TensorProduct.finsuppScalarRight_apply_tmul_apply,
    column_apply, Int.cast_smul_eq_zsmul, zsmul_eq_mul, Finsupp.zero_apply, mul_comm]

/-- An additional coordinate in a rational vector space, for instance a
number field, can be recovered by any prescribed rational linear map. -/
theorem anchor_relation {E : Type*} [AddCommGroup E] [Module ℚ E]
    {m : ι → X →₀ ℤ} {s : Finset ι} {w : ι → K}
    (L : (X →₀ ℚ) →ₗ[ℚ] E) (b : ι → E)
    (hb : ∀ i ∈ s, L (column (m i)) = b i)
    (h : (∑ i ∈ s, w i ⊗ₜ[ℚ] column (m i)) = 0) :
    (∑ i ∈ s, w i ⊗ₜ[ℚ] b i) = 0 := by
  have he := congrArg (L.baseChange K) h
  rw [map_sum, map_zero] at he
  refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) he
  rw [LinearMap.baseChange_tmul, hb i hi]

/-- The omitted point is represented by none. Its value can be any
rational linear functional of the other entries. -/
theorem columns_anchor_iff (m : ι → Option X →₀ ℤ) (s : Finset ι) (w : ι → K)
    (L : Module.Dual ℚ (X →₀ ℚ))
    (hL : ∀ i ∈ s, L (column (m i).some) = (m i none : ℚ)) :
    (∑ i ∈ s, w i ⊗ₜ[ℚ] column (m i)) = 0 ↔
      (∑ i ∈ s, w i ⊗ₜ[ℚ] column (m i).some) = 0 := by
  constructor
  · rw [columns_tensor_iff, columns_tensor_iff (fun i => (m i).some)]
    exact fun h x => h (some x)
  · intro h
    rw [columns_tensor_iff]
    intro x
    cases x with
    | some x => exact (columns_tensor_iff (fun i => (m i).some) s w).mp h x
    | none =>
      have hz : (∑ i ∈ s, L (column (m i).some) • w i) = 0 := by
        simpa only [map_sum, Module.Dual.baseChange_apply_tmul, map_zero] using
          congrArg (Module.Dual.baseChange K L) h
      refine Eq.trans (Finset.sum_congr rfl fun i hi => ?_) hz
      rw [hL i hi, Int.cast_smul_eq_zsmul, zsmul_eq_mul, mul_comm]

def degreeAnchor (X : Type*) : Module.Dual ℚ (X →₀ ℚ) :=
  Finsupp.linearCombination ℚ (fun _ : X => (-1 : ℚ))

theorem degreeAnchor_column (m : X →₀ ℤ) :
    degreeAnchor X (column m) = ((-∑ x ∈ m.support, m x : ℤ) : ℚ) := by
  have hs : (column m).support = m.support := by
    ext x
    simp [Finsupp.mem_support_iff]
  rw [degreeAnchor, Finsupp.linearCombination_apply, Finsupp.sum, hs]
  simp only [column_apply, smul_eq_mul, mul_neg_one, Finset.sum_neg_distrib,
    Int.cast_neg, Int.cast_sum]

def Balanced (m : Option X →₀ ℤ) : Prop :=
  m none + (∑ x ∈ m.some.support, m.some x) = 0

theorem columns_balanced_iff (m : ι → Option X →₀ ℤ) (s : Finset ι) (w : ι → K)
    (hdeg : ∀ i ∈ s, Balanced (m i)) :
    (∑ i ∈ s, w i ⊗ₜ[ℚ] column (m i)) = 0 ↔
      (∑ i ∈ s, w i ⊗ₜ[ℚ] column (m i).some) = 0 := by
  apply columns_anchor_iff m s w (degreeAnchor X)
  intro i hi
  rw [degreeAnchor_column, eq_neg_iff_add_eq_zero.mpr (hdeg i hi)]

end HeckeRelations

end
end HeckeRelationsColumns

section HeckeRelationsDual

/-!
Equation (11) in the tensor form used by HeckeDual.ActionSystem. Take the
union of the supports only after fixing the finite set of operators.
-/

noncomputable section

open PowerSeries
open scoped TensorProduct

namespace HeckeRelations

variable {p : ℕ} [Fact p.Prime] {ι X k : Type*} [Field k] [CharP k p]
variable {S : PowerSeries k}

def residueFactors (hS : constantCoeff S = 0) (a : X → k) (m : X →₀ ℤ) :
    (PowerSeries k)ˣ :=
  m.prod fun x z => factor hS (a x) ^ z

theorem residueFactors_eq (hS : constantCoeff S = 0) (a : X → k) (m : X →₀ ℤ)
    (t : Finset X) (ht : m.support ⊆ t) :
    residueFactors hS a m = factors hS (fun x : t => a x) (fun x => m x) := by
  calc
    _ = ∏ x ∈ t, factor hS (a x) ^ m x :=
      m.prod_of_support_subset ht (fun x z => factor hS (a x) ^ z) (by simp)
    _ = _ := (Finset.prod_coe_sort t (fun x => factor hS (a x) ^ m x)).symm

/-- The rational columns for all nonzero points, with varying supports. -/
theorem sparse_relation (e : ZMod p →+* k)
    (hS : constantCoeff S = 0) (hlin : coeff 1 S ≠ 0)
    (a : X → k) (ha : Function.Injective a) (ha0 : ∀ x, a x ≠ 0)
    (s : Finset ι) (G : ι → PowerSeries ℤ_[p]) (m : ι → X →₀ ℤ)
    (h0 : ∀ i, constantCoeff (G i) = 1)
    (hG : ∀ i ∈ s, YapNorm.formalNorm p (G i) = G i)
    (hsplit : ∀ i ∈ s, PowerSeries.map (red e) (G i) =
      (residueFactors hS a (m i) : PowerSeries k)) (w : ι → ℚ_[p]) :
    (∑ i ∈ s, w i • PowerSeries.map PadicInt.Coe.ringHom
      (YapNorm.logDerivative (G i))) = 0 ↔
      (∑ i ∈ s, w i ⊗ₜ[ℚ] column (m i)) = 0 := by
  classical
  let t := s.biUnion fun i => (m i).support
  have ht (i : ι) (hi : i ∈ s) : (m i).support ⊆ t :=
    fun _ hx => Finset.mem_biUnion.mpr ⟨i, hi, hx⟩
  let b : t → k := fun x => a x
  let n : ι → t → ℤ := fun i x => m i x
  have hb : Function.Injective b := fun _ _ h => Subtype.ext (ha h)
  have hs (i : ι) (hi : i ∈ s) :
      PowerSeries.map (red e) (G i) = (factors hS b (n i) : PowerSeries k) := by
    rw [hsplit i hi, residueFactors_eq hS a (m i) t (ht i hi)]
  refine (logDerivative_relation e hS hlin b hb (fun x => ha0 x) s G n h0 hG hs w).trans ?_
  rw [columns_tensor_iff]
  constructor
  · intro h x
    by_cases hx : x ∈ t
    · exact h ⟨x, hx⟩
    · refine Finset.sum_eq_zero fun i hi => ?_
      have hz : x ∉ (m i).support := fun he => hx (ht i hi he)
      rw [Finsupp.notMem_support_iff.mp hz, Int.cast_zero, mul_zero]
  · exact fun h x => h x

section Hecke

variable {A W : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup W] [Module ℚ W]
variable (H : HeckeDual.ActionSystem ι A W) (ω : ℚ_[p] ⊗[ℚ] W)
variable (qexp : (ℚ_[p] ⊗[ℚ] W) →ₗ[ℚ_[p]] PowerSeries ℚ_[p])

/-- Once the q-expansion of each translate is known, (11) gives precisely
the hypothesis of HeckeDual.ActionSystem.ker_orbit. -/
theorem hecke_relations (hq : Function.Injective qexp) (e : ZMod p →+* k)
    (hS : constantCoeff S = 0) (hlin : coeff 1 S ≠ 0)
    (a : X → k) (ha : Function.Injective a) (ha0 : ∀ x, a x ≠ 0)
    (G : ι → PowerSeries ℤ_[p]) (m : ι → X →₀ ℤ)
    (h0 : ∀ i, constantCoeff (G i) = 1)
    (hG : ∀ i, YapNorm.formalNorm p (G i) = G i)
    (hsplit : ∀ i, PowerSeries.map (red e) (G i) =
      (residueFactors hS a (m i) : PowerSeries k))
    (hact : ∀ i, qexp (H.actK ℚ_[p] (H.T i) ω) =
      PowerSeries.map PadicInt.Coe.ringHom (YapNorm.logDerivative (G i))) :
    H.Relations ω (fun i => column (m i)) := by
  intro s w
  rw [← hq.eq_iff, map_sum, map_zero]
  simp only [map_smul, hact]
  exact sparse_relation e hS hlin a ha ha0 s G m h0 (fun i _ => hG i)
    (fun i _ => hsplit i) w

/-- Full divisors, including zero, for the Coleman lifts of the original
series. The splitting identity is on F itself, before taking the lift. -/
theorem hecke_coleman_relations (hq : Function.Injective qexp) (e : ZMod p →+* k)
    (hS : constantCoeff S = 0) (hlin : coeff 1 S ≠ 0)
    (a : X → k) (ha : Function.Injective a) (ha0 : ∀ x, a x ≠ 0)
    (F : ι → PowerSeries ℤ_[p]) (m : ι → Option X →₀ ℤ)
    (h0 : ∀ i, constantCoeff (F i) = 1) (hdeg : ∀ i, Balanced (m i))
    (hsplit : ∀ i, PowerSeries.map (red e) (F i) =
      (residueFactors hS a (m i).some : PowerSeries k))
    (hact : ∀ i, qexp (H.actK ℚ_[p] (H.T i) ω) =
      PowerSeries.map PadicInt.Coe.ringHom (YapNorm.logDerivative (YapNorm.coleman (F i)))) :
    H.Relations ω (fun i => column (m i)) := by
  have hs (i : ι) : PowerSeries.map (red e) (YapNorm.coleman (F i)) =
      (residueFactors hS a (m i).some : PowerSeries k) :=
    ((red_eq_iff e _ _).mpr (YapNorm.coleman_mod (F i))).trans (hsplit i)
  have hr := hecke_relations H ω qexp hq e hS hlin a ha ha0 (fun i => YapNorm.coleman (F i))
    (fun i => (m i).some) (fun i => YapNorm.constant_coleman (h0 i))
    (fun i => YapNorm.norm_fixed (F i)) hs hact
  intro s w
  exact (hr s w).trans (columns_balanced_iff m s w (fun i _ => hdeg i)).symm

/-- A single nonzero multiplicity suffices for the nonvanishing hypothesis
of HeckeDual.ActionSystem.exists_uniform_operator. -/
theorem omega_ne_zero (m : ι → X →₀ ℤ)
    (h : H.Relations ω (fun i => column (m i))) (i : ι) (x : X) (hne : m i x ≠ 0) :
    ω ≠ 0 := by
  intro hz
  have he := (h {i} (fun _ => 1)).mp (by simp [hz])
  have hc := (columns_tensor_iff m {i} (fun _ => (1 : ℚ_[p]))).mp he x
  rw [Finset.sum_singleton, one_mul] at hc
  exact hne (Int.cast_eq_zero.mp hc)

end Hecke
end HeckeRelations

end
end HeckeRelationsDual

section ColemanLogRelations

/-!
The local multiplicative transform supplies the expansion identity used
in (11). Only the initial expansion, the coefficient law (7), and the
residue factorization of the transformed functions are needed.
-/

noncomputable section

open PowerSeries YapNorm HeckeRelations
open scoped TensorProduct

namespace ColemanLog

variable {p : ℕ} [Fact p.Prime] {F : PowerSeries ℤ_[p]}

theorem value_heckeSeries (q n : ℕ) (G : PowerSeries ℤ_[p])
    {z : ℂ_[p]} (hz : ‖z‖ < 1) (hz0 : z ≠ 0) :
    value (heckeSeries q n G) z = heckeProduct q n G z := by
  change evalHom hz (heckeSeries q n G) = _
  rw [heckeSeries, map_prod, heckeProduct]
  refine Finset.prod_congr rfl fun a ha => ?_
  have hdvd := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ha).1
  have hpos := Nat.pos_of_dvd_of_pos hdvd (Nat.succ_pos n)
  have hd := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos n) hdvd) hpos
  have hza : ‖z ^ a‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz hpos.ne'
  change value (branch a ((n + 1) / a) G) z = _
  rw [branch, dite_eq_right hpos.ne', value_expand]
  exact eval_formalNorm_eq_prod hza (pow_ne_zero a hz0) hd.ne' G

/-- The log derivative of the lifted multiplicative translate, in exactly
the coefficient representation of OddPrimitive.hecke. -/
theorem coleman_hecke_coeff (hF : constantCoeff F = 1) (n i : ℕ) :
    PadicInt.Coe.ringHom (coeff i (logDerivative (coleman (heckeSeries p n F)))) =
      OddPrimitive.hecke p (fun j => PadicInt.Coe.ringHom (coeff j (logDerivative (coleman F)))) n i := by
  rw [coleman_heckeSeries]
  have hG := constant_coleman hF
  have he := logDerivative_hecke p n hG (constant_heckeSeries p n hG)
    (fun _ hz hz0 => value_heckeSeries p n (coleman F) hz hz0)
  let c := fun j => PadicInt.Coe.ringHom (coeff j (logDerivative (coleman F)))
  apply (algebraMap ℚ_[p] ℂ_[p]).injective
  exact congrFun (he.trans (hecke_embed p c n)) i

variable {A W : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup W] [Module ℚ W]
variable (H : HeckeDual.ActionSystem ℕ A W) (ω : ℚ_[p] ⊗[ℚ] W)
variable (qexp : (ℚ_[p] ⊗[ℚ] W) →ₗ[ℚ_[p]] PowerSeries ℚ_[p])

theorem expansion_of_coefficients (hF : constantCoeff F = 1)
    (hω : qexp ω = PowerSeries.map PadicInt.Coe.ringHom (logDerivative (coleman F)))
    (hT : ∀ n i, coeff i (qexp (H.actK ℚ_[p] (H.T n) ω)) =
      OddPrimitive.hecke p (fun j => coeff j (qexp ω)) n i) (n : ℕ) :
    qexp (H.actK ℚ_[p] (H.T n) ω) =
      PowerSeries.map PadicInt.Coe.ringHom (logDerivative (coleman (heckeSeries p n F))) := by
  apply PowerSeries.ext
  intro i
  rw [hT, hω]
  simpa only [coeff_map] using (coleman_hecke_coeff hF n i).symm

/-- Equation (11) with the transformed residue functions computed in
characteristic p. Indices n and i both start at zero. -/
theorem relations_of_coefficients {k X : Type*} [Field k] [CharP k p]
    (hq : Function.Injective qexp) (hF : constantCoeff F = 1)
    (hω : qexp ω = PowerSeries.map PadicInt.Coe.ringHom (logDerivative (coleman F)))
    (hT : ∀ n i, coeff i (qexp (H.actK ℚ_[p] (H.T n) ω)) =
      OddPrimitive.hecke p (fun j => coeff j (qexp ω)) n i)
    (e : ZMod p →+* k) {S : PowerSeries k} (hS : constantCoeff S = 0) (hlin : coeff 1 S ≠ 0)
    (a : X → k) (ha : Function.Injective a) (ha0 : ∀ x, a x ≠ 0)
    (m : ℕ → Option X →₀ ℤ) (hdeg : ∀ n, Balanced (m n))
    (hsplit : ∀ n, heckeSeries p n (PowerSeries.map (red e) F) =
      (residueFactors hS a (m n).some : PowerSeries k)) :
    H.Relations ω (fun n => column (m n)) := by
  refine hecke_coleman_relations H ω qexp hq e hS hlin a ha ha0
    (fun n => heckeSeries p n F) m (fun n => constant_heckeSeries p n hF) hdeg ?_
    (expansion_of_coefficients H ω qexp hF hω hT)
  intro n
  exact (map_heckeSeries (red e) p n F).trans (hsplit n)

end ColemanLog

end
end ColemanLogRelations
