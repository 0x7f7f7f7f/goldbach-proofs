import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.OrderPrimes

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from GraphTransfer in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! The integral modulus on which all unit exponents divisible by the chosen period are trivial. -/

noncomputable section
open Finset Filter
open scoped Classical BigOperators Topology

namespace Qrt2.Orders

open Qrt2.Field Qrt2.Fejer
open Qrt2.Supply (modulus modulus_ne)

def exponent (R : ℕ) : ℕ := 6 * Nat.lcmUpto R

theorem exponent_pos (R : ℕ) : 0 < exponent R :=
  Nat.mul_pos (by decide) (Nat.lcmUpto_pos R)

theorem exponent_even (R : ℕ) : 2 ∣ exponent R :=
  (show 2 ∣ 6 by decide).trans (dvd_mul_right _ _)

theorem dvd_exponent {R m : ℕ} (hm : 0 < m) (hle : m ≤ R) : m ∣ exponent R := by
  have hd : m ∣ Nat.lcmUpto R :=
    Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hm, hle⟩)
  exact hd.trans (dvd_mul_left _ _)

theorem exponent_log_linear {R : ℕ} (hR : 0 < R) :
    Real.log (exponent R : ℝ) ≤ (Real.log 6 + Real.log 4 + 4) * R := by
  have h := Chebyshev.psi_le_const_mul_self (show 0 ≤ (R : ℝ) by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at h
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hC : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hR' hC
  rw [exponent, Nat.cast_mul, Real.log_mul (by norm_num) (by exact_mod_cast
    (Nat.lcmUpto_pos R).ne')]
  push_cast
  simpa only [add_mul, one_mul, mul_one, add_assoc] using (add_le_add hmul h)

theorem exponent_log_quadratic :
    ∀ᶠ R : ℕ in atTop, Real.log (exponent R : ℝ) ≤ ((R : ℝ) ^ 2) := by
  filter_upwards [eventually_ge_atTop (⌈Real.log 6 + Real.log 4 + 4⌉₊),
    eventually_gt_atTop (0 : ℕ)] with R hR hR₀
  have hbound := (Nat.le_ceil _).trans (by exact_mod_cast hR :
    (⌈Real.log 6 + Real.log 4 + 4⌉₊ : ℝ) ≤ R)
  rw [pow_two]
  exact (exponent_log_linear hR₀).trans (mul_le_mul_of_nonneg_right hbound (by positivity))

theorem poweredOrder_span_dvd {E : ℕ} {I J : Ideal O} (hIJ : I ≤ J)
    (h : poweredOrder E I = 1) : poweredOrder E J = 1 := by
  rw [poweredOrder_eq_one_iff] at h ⊢
  intro u
  apply Units.ext
  change Ideal.Quotient.mk J (unitMap (u ^ E) : O) = Ideal.Quotient.mk J 1
  rw [Ideal.Quotient.eq]
  have hu : Ideal.Quotient.mk I (unitMap (u ^ E) : O) = Ideal.Quotient.mk I 1 :=
    congrArg (fun v : (O ⧸ I)ˣ => (v : O ⧸ I)) (h u)
  exact hIJ (Ideal.Quotient.eq.mp hu)

theorem poweredOrder_of_dvd {d E : ℕ} {I : Ideal O} (h : d ∣ E)
    (hd : poweredOrder d I = 1) : poweredOrder E I = 1 := by
  obtain ⟨k, rfl⟩ := h
  rw [poweredOrder_eq_one_iff] at hd ⊢
  intro u
  rw [pow_mul, map_pow, hd, one_pow]

theorem poweredOrder_one_when_card_sub_one_dvd (E : ℕ) {I : Ideal O} (hI : I.IsPrime)
    (hI₀ : I ≠ ⊥) (hd : I.absNorm - 1 ∣ E) : poweredOrder E I = 1 := by
  apply poweredOrder_of_dvd hd
  rw [poweredOrder_eq_one_iff, ← local_unit_card I hI hI₀]
  intro u
  rw [map_pow]
  exact pow_card_eq_one'

theorem poweredOrder_exponent_small (R : ℕ) {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥)
    (hP : I.absNorm ≤ R + 1) : poweredOrder (exponent R) I = 1 :=
  poweredOrder_one_when_card_sub_one_dvd _ hI hI₀ <|
    dvd_exponent (by have := prime_absNorm_ge_two hI hI₀; omega) (by omega)


def mainModulus (R : ℕ) : ℕ := exponent R

theorem mainModulus_pos (R : ℕ) : 0 < mainModulus R := exponent_pos R

theorem three_dvd_mainModulus (R : ℕ) : 3 ∣ mainModulus R :=
  (show 3 ∣ 6 by decide).trans (dvd_mul_right _ _)

lemma poweredOrder_level_iff (R : ℕ) (I : Ideal O) :
    poweredOrder (exponent R) I = 1 ↔ modulus (mainModulus R) ≤ I := by
  have hn : mainModulus R ≠ 1 := by
    have := Nat.le_of_dvd (mainModulus_pos R) (three_dvd_mainModulus R)
    omega
  rw [poweredOrder_eq_one_iff,Supply.level_le_iff hn]
  exact forall_congr' fun _ => ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩

theorem poweredOrder_mainModulus (R : ℕ) :
    poweredOrder (exponent R) (modulus (mainModulus R)) = 1 :=
  (poweredOrder_level_iff R _).mpr le_rfl

theorem poweredOrder_exponent_one_iff_mem {R : ℕ} {I : Ideal O} (hI : I.IsPrime)
    (_hI₀ : I ≠ ⊥) :
    poweredOrder (exponent R) I = 1 ↔ I ∈ primesAbove (mainModulus R) := by
  rw [poweredOrder_level_iff,mem_primesAbove (mainModulus_pos R),and_iff_right hI]

theorem small_mem_primesAbove_mainModulus {R : ℕ} {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥)
    (hP : I.absNorm ≤ R + 1) : I ∈ primesAbove (mainModulus R) :=
  (poweredOrder_exponent_one_iff_mem hI hI₀).mp (poweredOrder_exponent_small R hI hI₀ hP)

def mainLabelUnit (R : ℕ) : Label (exponent R) →* (O ⧸ modulus (mainModulus R))ˣ :=
  labelUnit (exponent R) (exponent_even R) (modulus (mainModulus R))
    ((poweredOrder_eq_one_iff _ _).mp (poweredOrder_mainModulus R))

theorem fixed_prime_divisor_mem_mainModulus {x : O} (hx : x ≠ 0)
    {R : ℕ} (hR : ((Algebra.norm ℤ x : ℤ)).natAbs ≤ R + 1)
    {I : Ideal O} (hI : I ∈ primeDivisors x) :
    I ∈ primesAbove (mainModulus R) := by
  obtain ⟨hIp, him⟩ := (mem_primeDivisors hx).mp hI
  have hI₀ : I ≠ ⊥ := fun h => hx (by simpa only [h, Ideal.mem_bot] using him)
  apply small_mem_primesAbove_mainModulus hIp hI₀
  have hpos := Nat.pos_of_ne_zero <| Ideal.absNorm_eq_zero_iff.not.mpr
    (Ideal.span_singleton_eq_bot.not.mpr hx)
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr him)
  rw [← Ideal.absNorm_span_singleton] at hR
  exact (Nat.le_of_dvd hpos hd).trans hR

end Qrt2.Orders

end
end
