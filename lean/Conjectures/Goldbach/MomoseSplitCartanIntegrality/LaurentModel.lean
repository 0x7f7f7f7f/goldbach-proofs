import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ModularPolynomial
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.IntegralNorm

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.LaurentModel in the Goldbach archive (Apache-2.0).

section JIdentities

/-!
Relate the analytic modular invariant to integral formal series by the
two Eisenstein identities. The normalized series has constant term one.
-/

open UpperHalfPlane Modular ModularForm LaurentSeries PowerSeries
open scoped MatrixGroups
noncomputable section
namespace PhiPrime

abbrev E4s := qExpansion 1 E₄
abbrev E6s := qExpansion 1 E₆
abbrev Ds := qExpansion 1 discriminant

theorem j_times_discriminant :
    J * (Ds : ℂ⸨X⸩) = (E4s : ℂ⸨X⸩)^3 := by
  apply (J_expansion.mul hasQExpansion_discriminant).unique
  have he : jInvariant * discriminant = (⇑E₄)^3 := by
    funext τ
    change jInvariant τ * discriminant τ = E₄ τ ^ 3
    exact div_mul_cancel₀ _ (discriminant_ne_zero τ)
  rw [he]
  exact (hasQExpansion_modularForm E₄).pow 3

set_option maxHeartbeats 280000 in
theorem discriminant_series : 1728 * Ds = E4s^3 - E6s^2 := by
  rw [eq_sub_iff_add_eq]
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [map_add,map_mul,map_ofNat,map_pow,map_pow]
  have hconst : HasQExpansion 1 (fun _ => (1728:ℂ)) (1728 : ℂ⸨X⸩) := by
    simpa only [map_ofNat] using hasQExpansion_const (N := 1) (1728 : ℂ)
  apply ((hconst.mul hasQExpansion_discriminant).add
    ((hasQExpansion_modularForm E₆).pow 2)).unique
  have he : (fun _ => (1728:ℂ)) * discriminant + (⇑E₆)^2 = (⇑E₄)^3 := by
    funext τ
    simp only [Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
    rw [discriminant_eq_E₄_cube_sub_E₆_sq, mul_div_cancel₀ _ (by norm_num : (1728:ℂ) ≠ 0),
      sub_add_cancel]
  rw [he]
  exact (hasQExpansion_modularForm E₄).pow 3

def normalized := J.powerSeriesPart

theorem normalized_coe :
    (normalized : ℂ⸨X⸩) = HahnSeries.single 1 1 * J := by
  unfold normalized
  rw [ofPowerSeries_powerSeriesPart,J_start.order_eq one_ne_zero,neg_neg]

theorem normalized_relation : normalized * Ds = X * E4s^3 := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [map_mul,map_mul,map_pow,HahnSeries.ofPowerSeries_X]
  rw [normalized_coe,mul_assoc,j_times_discriminant]

theorem delta_factor : ∃ U : PowerSeries ℂ, IsUnit U ∧ Ds = X * U := by
  have hd : constantCoeff Ds = 0 := by
    rw [←coeff_zero_eq_constantCoeff,←coeff_coe_powerSeries]
    exact startsWith_discriminant.eq_zero 0 (by decide)
  obtain ⟨U,hU⟩ := X_dvd_iff.mpr hd
  refine ⟨U,?_,hU⟩
  have hu : coeff 1 Ds = 1 := by
    rw [←coeff_coe_powerSeries]
    exact startsWith_discriminant.coeff_eq
  rw [hU,coeff_succ_X_mul 0,coeff_zero_eq_constantCoeff] at hu
  rw [isUnit_iff_constantCoeff,hu]
  exact isUnit_one

end PhiPrime

end
end JIdentities

section TateUnit

/-!
The Tate equation of Silverman, *Advanced Topics in the Arithmetic of Elliptic
Curves*, V, Theorem 3.1, and the power-series step in Jit Wu Yap, *A new proof of
Merel's uniform boundedness theorem*, arXiv:2611.39721, §2.3, pp. 5–8.

The specializations below use the conventions of TateCurvesTheta's
`TateCurve/Weierstrass.lean` and `TateCurve/EisensteinSeries.lean`.
The coefficients of the equation are integral even at 2 and 3. The first
two coefficients of the discriminant suffice to control its absolute value
on the open disc. The bound on p enters only for the CM difference 54000.
-/

noncomputable section

namespace TateUnit

open PowerSeries

private theorem twelve_dvd (n : ℕ) :
    12 ∣ 5 * ArithmeticFunction.sigma 3 n + 7 * ArithmeticFunction.sigma 5 n := by
  rw [ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.dvd_sum fun d _ => ?_
  have h : ∀ x : ZMod 12, 5 * x ^ 3 + 7 * x ^ 5 = 0 := by decide
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact h d

section Formal

variable (p : ℕ) [Fact p.Prime]

/-- The divisor sums defining the Tate equation. -/
def s (k : ℕ) : PowerSeries ℤ_[p] :=
  mk fun n => (ArithmeticFunction.sigma k n : ℤ_[p])

def a₄ : PowerSeries ℤ_[p] := -5 * s p 3

/-- Divide in ℕ before passing to ℤ_[p]. Exactness is proved in `twelve_mul_a₆`. -/
def a₆ : PowerSeries ℤ_[p] :=
  -(mk fun n =>
    (((5 * ArithmeticFunction.sigma 3 n + 7 * ArithmeticFunction.sigma 5 n) / 12 : ℕ) : ℤ_[p]))

theorem twelve_mul_a₆ : 12 * a₆ p = -(5 * s p 3 + 7 * s p 5) := by
  apply PowerSeries.ext
  intro n
  simp only [a₆, s, mul_neg, map_neg, map_add, coeff_ofNat_mul, coeff_mk]
  simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using
    congrArg (fun m : ℕ => -(m : ℤ_[p])) (Nat.mul_div_cancel' (twelve_dvd n))

@[simp] theorem constantCoeff_s (k : ℕ) : constantCoeff (s p k) = 0 := by
  simp [s, constantCoeff_mk]

@[simp] theorem constantCoeff_a₄ : constantCoeff (a₄ p) = 0 := by
  simp [a₄]

@[simp] theorem constantCoeff_a₆ : constantCoeff (a₆ p) = 0 := by
  simp [a₆, constantCoeff_mk]

@[simp] theorem coeff_one_a₆ : coeff 1 (a₆ p) = -1 := by
  norm_num [a₆, coeff_mk]

/-- The integral family y² + xy = x³ + a₄x + a₆, including the singular fibre at 0. -/
def model : WeierstrassCurve (PowerSeries ℤ_[p]) := ⟨1, 0, 0, a₄ p, a₆ p⟩

theorem model_c₄ : (model p).c₄ = 1 + 240 * s p 3 := by
  simp only [model, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, a₄]
  ring

theorem model_Δ : (model p).Δ =
    a₄ p ^ 2 - a₆ p - 64 * a₄ p ^ 3 - 432 * a₆ p ^ 2 + 72 * (a₄ p * a₆ p) := by
  simp only [model, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

@[simp] theorem constantCoeff_c₄ : constantCoeff (model p).c₄ = 1 := by
  simp [model_c₄]

theorem isUnit_c₄ : IsUnit (model p).c₄ := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_c₄]
  exact isUnit_one

@[simp] theorem constantCoeff_Δ : constantCoeff (model p).Δ = 0 := by
  simp [model_Δ]

@[simp] theorem coeff_one_Δ : coeff 1 (model p).Δ = 1 := by
  norm_num [model_Δ, coeff_one_mul, coeff_one_pow]

/-- The reciprocal of the Tate j-series, obtained by division by a formal unit. -/
def Jinv : PowerSeries ℤ_[p] :=
  (model p).Δ * Ring.inverse ((model p).c₄ ^ 3)

theorem Jinv_mul_c₄_cube : Jinv p * (model p).c₄ ^ 3 = (model p).Δ :=
  Ring.inverse_mul_cancel_right _ _ ((isUnit_c₄ p).pow 3)

@[simp] theorem constantCoeff_Jinv : constantCoeff (Jinv p) = 0 := by
  rw [Jinv, map_mul, constantCoeff_Δ, zero_mul]

@[simp] theorem coeff_one_Jinv : coeff 1 (Jinv p) = 1 := by
  simpa only [coeff_one_mul, map_pow, constantCoeff_c₄, one_pow, mul_one,
    constantCoeff_Jinv, mul_zero, add_zero, coeff_one_Δ] using
    congrArg (coeff (R := ℤ_[p]) 1) (Jinv_mul_c₄_cube p)

/-- Yap's CM quotient pulled back to the Tate parameter. -/
def F : PowerSeries ℤ_[p] := 1 - 54000 * Jinv p

@[simp] theorem constantCoeff_F : constantCoeff (F p) = 1 := by
  simp [F]

@[simp] theorem coeff_one_F : coeff 1 (F p) = -54000 := by
  simp [F]

end Formal

variable {p : ℕ} [hp : Fact p.Prime]

theorem isUnit_coeff_one_F (h7 : 7 ≤ p) : IsUnit (coeff 1 (F p)) := by
  have small (a : ℕ) (ha : 0 < a) (hlt : a < p) : p.Coprime a :=
    hp.out.coprime_iff_not_dvd.mpr fun hd => hlt.not_ge (Nat.le_of_dvd ha hd)
  have hc : p.Coprime 54000 := by
    rw [show (54000 : ℕ) = 2 ^ 4 * 3 ^ 3 * 5 ^ 3 by norm_num, Nat.coprime_mul_iff_right,
      Nat.coprime_mul_iff_right]
    exact ⟨⟨(small 2 (by decide) (by omega)).pow_right 4,
      (small 3 (by decide) (by omega)).pow_right 3⟩, (small 5 (by decide) (by omega)).pow_right 3⟩
  rw [coeff_one_F, PadicInt.isUnit_iff, norm_neg]
  simpa only [Nat.cast_ofNat] using (PadicInt.norm_natCast_eq_one_iff (p := p)).mpr hc

section Specialization

variable {z t : ℂ_[p]}

/-- Indexed exactly as in `TateParameter.eisenstein_eq_qexp`. -/
theorem evalHom_s_eq_qexp (hz : ‖z‖ < 1) (k : ℕ) :
    YapNorm.evalHom hz (s p k) =
      ∑' n : ℕ, (∑ d ∈ (n + 1).divisors, (d : ℂ_[p]) ^ k) * z ^ (n + 1) := by
  change YapNorm.value (s p k) z = _
  rw [YapNorm.value, (YapNorm.hasSum_value hz (s p k)).summable.tsum_eq_zero_add,
    coeff_zero_eq_constantCoeff_apply, constantCoeff_s, map_zero, zero_mul, zero_add]
  refine tsum_congr fun n => ?_
  rw [s, coeff_mk, map_natCast, ArithmeticFunction.sigma_apply, Nat.cast_sum]
  simp only [Nat.cast_pow]

theorem evalHom_a₄ (hz : ‖z‖ < 1) :
    YapNorm.evalHom hz (a₄ p) = -5 * YapNorm.evalHom hz (s p 3) := by
  rw [a₄, map_mul, map_neg, map_ofNat]

theorem evalHom_a₆ (hz : ‖z‖ < 1) :
    YapNorm.evalHom hz (a₆ p) =
      -(5 * YapNorm.evalHom hz (s p 3) + 7 * YapNorm.evalHom hz (s p 5)) / 12 := by
  apply (eq_div_iff (by norm_num : (12 : ℂ_[p]) ≠ 0)).mpr
  rw [mul_comm]
  simpa only [map_mul, map_neg, map_add, map_ofNat] using
    congrArg (YapNorm.evalHom hz) (twelve_mul_a₆ p)

/-- The Tate equation specialized by the same homomorphism as the reciprocal series. -/
def curve (hz : ‖z‖ < 1) : WeierstrassCurve ℂ_[p] :=
  (model p).map (YapNorm.evalHom hz)

theorem curve_eq (hz : ‖z‖ < 1) :
    curve hz = ⟨1, 0, 0, -5 * YapNorm.evalHom hz (s p 3),
      -(5 * YapNorm.evalHom hz (s p 3) + 7 * YapNorm.evalHom hz (s p 5)) / 12⟩ := by
  simp only [curve, model, WeierstrassCurve.map, map_one, map_zero, evalHom_a₄, evalHom_a₆]

theorem norm_c₄ (hz : ‖z‖ < 1) : ‖(curve hz).c₄‖ = 1 := by
  rw [curve, WeierstrassCurve.map_c₄]
  exact YapNorm.norm_evalHom_unit hz (isUnit_c₄ p)

theorem c₄_ne_zero (hz : ‖z‖ < 1) : (curve hz).c₄ ≠ 0 := by
  apply norm_pos_iff.mp
  rw [norm_c₄]
  exact zero_lt_one

theorem norm_Δ (hz : ‖z‖ < 1) : ‖(curve hz).Δ‖ = ‖z‖ := by
  have h := sub_const_eq_shift_mul_X (model p).Δ
  rw [constantCoeff_Δ, map_zero, sub_zero] at h
  have hu : IsUnit (mk fun k => coeff (k + 1) (model p).Δ) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_mk]
    change IsUnit (coeff 1 (model p).Δ)
    rw [coeff_one_Δ]
    exact isUnit_one
  rw [curve, WeierstrassCurve.map_Δ, h, map_mul, YapNorm.evalHom_X, norm_mul,
    YapNorm.norm_evalHom_unit hz hu, one_mul]

theorem isElliptic (hz₀ : 0 < ‖z‖) (hz : ‖z‖ < 1) : (curve hz).IsElliptic := by
  refine ⟨isUnit_iff_ne_zero.mpr (norm_pos_iff.mp ?_)⟩
  rwa [norm_Δ]

theorem curve_j_ne_zero (hz : ‖z‖ < 1) [(curve hz).IsElliptic] : (curve hz).j ≠ 0 :=
  fun h => c₄_ne_zero hz ((curve hz).j_eq_zero_iff.mp h)

theorem norm_curve_j (hz : ‖z‖ < 1) [(curve hz).IsElliptic] :
    ‖(curve hz).j‖ = ‖z‖⁻¹ := by
  rw [WeierstrassCurve.j_eq, norm_mul, norm_inv, norm_Δ, norm_pow, norm_c₄, one_pow, mul_one]

/-- A total function for use in finite products. On the punctured disc it is the
j-invariant of `curve hz` by `j_eq_curve_j` and `isElliptic`. -/
def j (z : ℂ_[p]) : ℂ_[p] := (YapNorm.value (Jinv p) z)⁻¹

/-- The quotient in `TateParameter.tateJ_def`, without an ellipticity instance. -/
theorem j_eq (hz : ‖z‖ < 1) : j z = (curve hz).c₄ ^ 3 / (curve hz).Δ := by
  have h : YapNorm.value (Jinv p) z = (curve hz).Δ / (curve hz).c₄ ^ 3 := by
    apply (eq_div_iff (pow_ne_zero 3 (c₄_ne_zero hz))).mpr
    change YapNorm.evalHom hz (Jinv p) * (curve hz).c₄ ^ 3 = _
    rw [curve, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, ← map_pow, ← map_mul,
      Jinv_mul_c₄_cube]
  rw [j, h, inv_div]

theorem j_eq_curve_j (hz : ‖z‖ < 1) [(curve hz).IsElliptic] : j z = (curve hz).j := by
  rw [j_eq hz, WeierstrassCurve.j_eq, div_eq_inv_mul]

theorem value_Jinv (hz : ‖z‖ < 1) [(curve hz).IsElliptic] :
    YapNorm.value (Jinv p) z = (curve hz).j⁻¹ := by
  rw [← j_eq_curve_j hz, j, inv_inv]

theorem norm_j (hz₀ : 0 < ‖z‖) (hz : ‖z‖ < 1) : ‖j z‖ = ‖z‖⁻¹ := by
  letI := isElliptic hz₀ hz
  rw [j_eq_curve_j hz, norm_curve_j]

theorem j_ne_zero (hz₀ : 0 < ‖z‖) (hz : ‖z‖ < 1) : j z ≠ 0 := by
  letI := isElliptic hz₀ hz
  rw [j_eq_curve_j hz]
  exact curve_j_ne_zero hz

theorem value_F (hz : ‖z‖ < 1) : YapNorm.value (F p) z = 1 - 54000 / j z := by
  rw [div_eq_mul_inv, j, inv_inv]
  change YapNorm.evalHom hz (1 - 54000 * Jinv p) = 1 - 54000 * YapNorm.evalHom hz (Jinv p)
  rw [map_sub, map_one, map_mul, map_ofNat]

theorem prod_eq_value (ht : ‖t‖ < 1) (r : ℕ) :
    (∏ z ∈ Polynomial.nthRootsFinset (p ^ r) t, (1 - 54000 / j z)) =
      ∏ z ∈ Polynomial.nthRootsFinset (p ^ r) t, YapNorm.value (F p) z := by
  refine Finset.prod_congr rfl fun z hz => (value_F ?_).symm
  have he := (Polynomial.mem_nthRootsFinset (pow_pos hp.out.pos r) t).mp hz
  by_contra! h
  have hle : 1 ≤ ‖z‖ ^ (p ^ r) := one_le_pow₀ h
  rw [← norm_pow, he] at hle
  exact ht.not_ge hle

/-- The product has exactly the same distance from 1 at every layer. -/
theorem norm_prod_sub_one (h7 : 7 ≤ p) (ht₀ : 0 < ‖t‖) (ht : ‖t‖ < 1) (r : ℕ) :
    ‖(∏ z ∈ Polynomial.nthRootsFinset (p ^ r) t, (1 - 54000 / j z)) - 1‖ = ‖t‖ := by
  rw [prod_eq_value ht r]
  exact YapNorm.norm_prod_sub_one ht (norm_pos_iff.mp ht₀) r (F p)
    (constantCoeff_F p) (isUnit_coeff_one_F h7)

/-- The simultaneous congruences of Yap, Theorem 2.3, fail on the punctured Tate disc. -/
theorem exists_layer (h7 : 7 ≤ p) (ht₀ : 0 < ‖t‖) (ht : ‖t‖ < 1) :
    ∃ r : ℕ, 1 ≤ r ∧
      ‖(∏ z ∈ Polynomial.nthRootsFinset (p ^ r) t, (1 - 54000 / j z)) - 1‖ >
        ‖(p : ℂ_[p])‖ ^ (r + 1) := by
  by_contra! h
  apply norm_pos_iff.mp ht₀
  apply YapNorm.eq_zero_of_product_congruences ht (F p)
    (constantCoeff_F p) (isUnit_coeff_one_F h7)
  intro r hr
  rw [← prod_eq_value ht r]
  exact h r hr

end Specialization

end TateUnit

end
end TateUnit

section JModel

/-!
Comparison of the integer Laurent expansion of the modular invariant
with the equation of the Tate curve at every residue characteristic.
The cancellation of 1728 is in characteristic zero before reduction.
-/

open PowerSeries LaurentSeries TateUnit
noncomputable section
namespace PhiPrime

def divisorsSeries (R : Type*) [CommRing R] (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => (ArithmeticFunction.sigma k n : R)

def c4Series (R : Type*) [CommRing R] : PowerSeries R := 1 + 240 * divisorsSeries R 3
def c6Series (R : Type*) [CommRing R] : PowerSeries R := 1 + -504 * divisorsSeries R 5

theorem map_divisorsSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (k : ℕ) :
    PowerSeries.map f (divisorsSeries R k) = divisorsSeries S k := by
  ext n
  rw [coeff_map,divisorsSeries,divisorsSeries,coeff_mk,coeff_mk,map_natCast]

theorem c4Series_complex : c4Series ℂ = E4s := by
  ext n
  rw [c4Series,divisorsSeries,map_add,coeff_one,coeff_ofNat_mul,coeff_mk,E4s,
    qExpansion_E₄_coeff]
  by_cases h : n = 0
  · subst n
    simp
  simp only [h,ite_false,zero_add]

theorem c6Series_complex : c6Series ℂ = E6s := by
  ext n
  rw [c6Series,divisorsSeries,map_add,coeff_one,neg_mul,map_neg,coeff_ofNat_mul,coeff_mk,
    E6s,qExpansion_E₆_coeff]
  by_cases h : n = 0
  · subst n
    simp
  simp only [h,ite_false,zero_add,neg_mul]

private theorem change_coeff {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : PowerSeries R) :
    LaurentSeries.mapRingHom f (a : R⸨X⸩) = (PowerSeries.map f a : S⸨X⸩) := by
  ext n
  simp [PowerSeries.coeff_coe,apply_ite f]

private def equation (R : Type*) [CommRing R] (j : R⸨X⸩) : R⸨X⸩ :=
  j * ((c4Series R : R⸨X⸩)^3 - (c6Series R : R⸨X⸩)^2) - 1728 * (c4Series R : R⸨X⸩)^3

private theorem equation_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (j : R⸨X⸩) :
    LaurentSeries.mapRingHom f (equation R j) = equation S (LaurentSeries.mapRingHom f j) := by
  simp only [equation,map_sub,map_mul,map_pow,map_ofNat,change_coeff,c4Series,c6Series,
    map_add,map_one,map_neg,map_divisorsSeries]

private theorem equation_integral : equation ℤ JInt = 0 := by
  have hi : Function.Injective (algebraMap ℤ ℂ) := Int.cast_injective
  apply LaurentSeries.mapRingHom_injective hi
  rw [equation_map,JInt_map,equation,c4Series_complex,c6Series_complex,map_zero,sub_eq_zero]
  have hd := congrArg (HahnSeries.ofPowerSeries ℤ ℂ) discriminant_series
  rw [map_mul,map_ofNat,map_sub,map_pow,map_pow] at hd
  rw [←hd,mul_left_comm,j_times_discriminant]

variable (p : ℕ) [Fact p.Prime]

theorem c6Series_padic : c6Series ℤ_[p] = -(model p).c₆ := by
  change 1 + -504 * s p 5 = -(model p).c₆
  simp only [model,WeierstrassCurve.c₆,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,a₄]
  linear_combination -72 * twelve_mul_a₆ p

theorem JOver_model :
    JOver ℤ_[p] * ((model p).Δ : ℤ_[p]⸨X⸩) = ((model p).c₄ : ℤ_[p]⸨X⸩)^3 := by
  have h := congrArg (LaurentSeries.mapRingHom (algebraMap ℤ ℤ_[p])) equation_integral
  have hc : c4Series ℤ_[p] = (model p).c₄ := (model_c₄ p).symm
  rw [equation_map,map_zero,equation,sub_eq_zero,hc,c6Series_padic,map_neg,neg_sq] at h
  have hd := congrArg (HahnSeries.ofPowerSeries ℤ ℤ_[p]) (model p).c_relation
  rw [map_mul,map_ofNat,map_sub,map_pow,map_pow] at hd
  rw [←hd,mul_left_comm] at h
  have hn : (1728 : ℤ_[p]⸨X⸩) ≠ 0 := by
    intro hz
    have h' : (1728 : PowerSeries ℤ_[p]) = 0 := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      rwa [map_ofNat,map_zero]
    have hc' := congrArg PowerSeries.constantCoeff h'
    rw [map_ofNat,map_zero] at hc'
    exact (by norm_num : (1728:ℤ_[p]) ≠ 0) hc'
  exact mul_left_cancel₀ hn h

theorem JOver_Jinv : JOver ℤ_[p] * (Jinv p : ℤ_[p]⸨X⸩) = 1 := by
  have hn : ((model p).c₄ : ℤ_[p]⸨X⸩) ≠ 0 :=
    ((isUnit_c₄ p).map (HahnSeries.ofPowerSeries ℤ ℤ_[p])).ne_zero
  apply mul_right_cancel₀ (pow_ne_zero 3 hn)
  rw [one_mul,mul_assoc,←map_pow,←map_mul,Jinv_mul_c₄_cube,JOver_model,map_pow]

end PhiPrime

end
end JModel
