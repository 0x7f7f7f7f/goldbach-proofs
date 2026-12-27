import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.MainLevel
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.BandsReal

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from BandsReal in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


namespace Qrt2.Orders
export Cubic81.Orders (dyadicPoint dyadicPoint_zero dyadicPoint_succ dyadicPoint_ge
  dyadicPoint_pos log_dyadicPoint dyadicBand mem_dyadicBand
  sum_dyadic sum_dyadic_of_window exists_dyadicPoint_ge sum_dyadic_le_tsum
  dyadicPoint_rpow_neg dyadic_power_bound summable_dyadic_rpow_neg tsum_dyadic_rpow_neg
  sum_linear_inv_sq_le PrimePowerPeriod primePowerPeriod_one primePowerPeriod_pos
  primePowerPeriod_totient primeAPBetween mem_primeAPBetween primeAPBetween_card_le
  prime_mod_sub_one_dvd prime_mod_gt primeAP_card_one primeAP_reciprocal_base
  primeAP_reciprocal_dyadic primeAP_reciprocal_small_modulus dyadicPoint_nat_log_cover harmonic_sum_range_le
  primeAP_reciprocal_window primeAP_reciprocal_le)
end Qrt2.Orders

section

/-! Reciprocal prime ideal bounds obtained from the quartic degree and the norm of short powers. -/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Qrt2.Orders

open Qrt2.Field Qrt2.Fejer

def PrimeFamily (s : Finset (Ideal O)) : Prop :=
  ∀ I ∈ s, I.IsPrime ∧ I ≠ ⊥

def basePrime (I : Ideal O) : ℕ := I.absNorm.minFac

def residueDegree (I : Ideal O) : ℕ := Nat.log (basePrime I) I.absNorm

theorem basePrime_data {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥) :
    (basePrime I).Prime ∧ I ∈ rationalPrimes (basePrime I) ∧
      0 < residueDegree I ∧ residueDegree I ≤ 4 ∧
      I.absNorm = basePrime I ^ residueDegree I := by
  obtain ⟨p, f, hp, hpI, hf, hf', h⟩ := prime_absNorm_data hI hI₀
  have hbase : basePrime I = p := by rw [basePrime, h, hp.pow_minFac hf.ne']
  have hdeg : residueDegree I = f := by rw [residueDegree, hbase, h, Nat.log_pow hp.one_lt]
  simp only [hbase, hdeg]
  exact ⟨hp, (mem_rationalPrimes hp.pos).mpr ⟨hI, hpI⟩, hf, hf', h⟩

theorem basePrime_eq_absNorm {I : Ideal O} (hI : I.absNorm.Prime) : basePrime I = I.absNorm :=
  hI.minFac_eq

theorem residueDegree_eq_one_iff {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥) :
    residueDegree I = 1 ↔ I.absNorm.Prime := by
  have h := basePrime_data hI hI₀
  constructor
  · intro he
    rw [h.2.2.2.2, he, pow_one]
    exact h.1
  · intro hp
    rw [residueDegree, basePrime_eq_absNorm hp]
    simpa only [pow_one] using Nat.log_pow hp.one_lt 1

theorem basePrime_weight_le {s : Finset (Ideal O)} (hs : PrimeFamily s)
    (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) :
    (∑ I ∈ s, w (basePrime I)) ≤ 4 * ∑ p ∈ s.image basePrime, w p := by
  rw [← Finset.sum_fiberwise_of_maps_to' (g := basePrime) (t := s.image basePrime)
    (fun I h => Finset.mem_image_of_mem _ h), Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hw _)
  apply Nat.cast_le (α := ℝ) |>.mpr
  obtain ⟨I, hIs, rfl⟩ := Finset.mem_image.mp hp
  refine (Finset.card_le_card (t := rationalPrimes (basePrime I)) ?_).trans
    (rationalPrimes_card_le_four (basePrime_data (hs I hIs).1 (hs I hIs).2).1)
  intro J hJ
  obtain ⟨hJs, hJb⟩ := Finset.mem_filter.mp hJ
  exact hJb ▸ (basePrime_data (hs J hJs).1 (hs J hJs).2).2.1

theorem degreeOne_weight_le {s : Finset (Ideal O)} (hs : PrimeFamily s)
    (hdeg : ∀ I ∈ s, I.absNorm.Prime) (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) :
    (∑ I ∈ s, w I.absNorm) ≤ 4 * ∑ p ∈ s.image Ideal.absNorm, w p := by
  have hi : s.image basePrime = s.image Ideal.absNorm :=
    Finset.image_congr fun I hI => basePrime_eq_absNorm (hdeg I hI)
  rw [← hi]
  exact (Finset.sum_congr rfl (fun I hI => congrArg w
    (basePrime_eq_absNorm (hdeg I hI)).symm)).le.trans (basePrime_weight_le hs w hw)

theorem natural_card_bounded {s : Finset ℕ} {z : ℝ}
    (hs : ∀ n ∈ s, 0 < n ∧ (n : ℝ) ≤ z) : (s.card : ℝ) ≤ max 0 z := by
  have hsub : s ⊆ Finset.Icc 1 ⌊max 0 z⌋₊ := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨(hs n hn).1, Nat.le_floor ((hs n hn).2.trans (le_max_right _ _))⟩
  have hcard : s.card ≤ ⌊max 0 z⌋₊ := by
    simpa using Finset.card_le_card hsub
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le (le_max_left _ _))

theorem finite_reciprocal_le {α : Type*} (s : Finset α) (size : α → ℝ)
    {z C : ℝ} (hz : 0 < z) (hs : ∀ a ∈ s, z ≤ size a) (hc : (s.card : ℝ) ≤ C) :
    (∑ a ∈ s, 1 / size a) ≤ C / z := by
  calc
    _ ≤ ∑ _a ∈ s, 1 / z := Finset.sum_le_sum fun a ha => one_div_le_one_div_of_le hz (hs a ha)
    _ = (s.card : ℝ) / z := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right hc hz.le

theorem finite_rpow_neg_le {α : Type*} (s : Finset α) (size : α → ℝ)
    {z C γ : ℝ} (hz : 0 < z) (hγ : 0 ≤ γ)
    (hs : ∀ a ∈ s, z ≤ size a) (hc : (s.card : ℝ) ≤ C) :
    (∑ a ∈ s, size a ^ (-γ)) ≤ C * z ^ (-γ) := by
  calc
    _ ≤ ∑ _a ∈ s, z ^ (-γ) :=
      Finset.sum_le_sum fun a ha => Real.rpow_le_rpow_of_nonpos hz (hs a ha) (neg_nonpos.mpr hγ)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hz.le _)

theorem rational_power_tail {s : Finset ℕ} {z γ : ℝ} (hz : 0 < z) (hγ : 1 < γ)
    (hs : ∀ p ∈ s, z < p) :
    (∑ p ∈ s, (p : ℝ) ^ (-γ)) ≤ 2 * z ^ (-(γ - 1)) / (1 - (2 : ℝ) ^ (-(γ - 1))) := by
  have hγ' : 0 < γ - 1 := sub_pos.mpr hγ
  have hsum := (summable_dyadic_rpow_neg hγ' hz).mul_left 2
  refine (sum_dyadic_le_tsum s (fun p => (p : ℝ)) (fun p => (p : ℝ) ^ (-γ)) hz hs hsum
     (fun j => mul_nonneg (by norm_num) (dyadic_power_bound hz j)) ?_).trans_eq ?_
  · intro j
    let x := dyadicPoint z j
    let A := dyadicBand s (fun p => (p : ℝ)) x
    have hx := dyadicPoint_pos hz j
    have hc : (A.card : ℝ) ≤ 2 * x := by
      have hh := natural_card_bounded (s := A) (fun p hp => by
        have hm := mem_dyadicBand.mp hp
        exact ⟨by exact_mod_cast hx.trans hm.2.1, hm.2.2⟩)
      rwa [max_eq_right (by positivity)] at hh
    apply (finite_rpow_neg_le A _ hx (zero_le_one.trans hγ.le)
      (fun p hp => (mem_dyadicBand.mp hp).2.1.le) hc).trans_eq
    rw [mul_assoc, ← Real.rpow_one x, ← Real.rpow_add hx]
    congr 3
    ring
  · rw [tsum_mul_left, tsum_dyadic_rpow_neg hγ' hz, mul_div_assoc]

theorem higherDegree_tail_quantitative {s : Finset (Ideal O)} (hs : PrimeFamily s)
    (hdeg : ∀ I ∈ s, ¬ I.absNorm.Prime) {z : ℝ} (hz : 1 ≤ z)
    (hP : ∀ I ∈ s, z < I.absNorm) :
    (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤ 48 * z ^ (-(1 / 2 : ℝ)) := by

  let s₂ := s.filter (fun I : Ideal O => residueDegree I = 2)
  let s₃ := s.filter (fun I : Ideal O => residueDegree I = 3)
  let s₄ := s.filter (fun I : Ideal O => residueDegree I = 4)
  have hpos : 0 < z := zero_lt_one.trans_le hz
  have hsplit : s₂ ∪ s₃ ∪ s₄ = s := by
    ext I
    simp only [s₂,s₃,s₄, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      have hb := basePrime_data (hs I h).1 (hs I h).2
      have hh : residueDegree I ≠ 1 := fun he =>
        hdeg I h ((residueDegree_eq_one_iff (hs I h).1 (hs I h).2).mp he)
      simp only [h,true_and]
      omega
  have hd : Disjoint s₂ s₃ := by
    simp only [Finset.disjoint_left,s₂,s₃,Finset.mem_filter]
    rintro I ⟨_,h⟩ ⟨_,h'⟩; omega
  have hd' : Disjoint (s₂ ∪ s₃) s₄ := by
    simp only [Finset.disjoint_left,s₂,s₃,s₄,Finset.mem_filter,Finset.mem_union]
    rintro I (⟨_,h⟩|⟨_,h⟩) ⟨_,h'⟩ <;> omega
  rw [← hsplit, Finset.sum_union hd', Finset.sum_union hd]
  have hh (f : ℕ) (hf : 1 < f) :
      (∑ I ∈ s.filter (fun I => residueDegree I = f), 1 / (I.absNorm : ℝ)) ≤
        8 * z ^ (-(1 - 1 / (f : ℝ))) / (1 - (2 : ℝ) ^ (-((f : ℝ) - 1))) := by
    let sf := s.filter (fun I => residueDegree I = f)
    have hf' : (1 : ℝ) < f := by exact_mod_cast hf
    have hs' : PrimeFamily sf := fun I hI => hs I (Finset.mem_filter.mp hI).1
    have he (I : Ideal O) (hI : I ∈ sf) : I.absNorm = basePrime I ^ f := by
      rw [← (Finset.mem_filter.mp hI).2]
      exact (basePrime_data (hs' I hI).1 (hs' I hI).2).2.2.2.2
    have he' (I : Ideal O) (hI : I ∈ sf) : (1 : ℝ) / I.absNorm = (basePrime I : ℝ) ^ (-(f : ℝ)) := by
      rw [he I hI, Real.rpow_neg (by positivity), Real.rpow_natCast, Nat.cast_pow, one_div]
    have hwin (p : ℕ) (hp : p ∈ sf.image basePrime) : z ^ (1 / (f : ℝ)) < p := by
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hp
      have hv := hP I (Finset.mem_filter.mp hI).1
      rw [he I hI, Nat.cast_pow] at hv
      have hf₀ : 0 < (f : ℝ) := zero_lt_one.trans hf'
      have hlt := Real.rpow_lt_rpow hpos.le hv (one_div_pos.mpr hf₀)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        mul_one_div, div_self hf₀.ne', Real.rpow_one] at hlt
      exact hlt
    have hmain := rational_power_tail (s := sf.image basePrime)
      (Real.rpow_pos_of_pos hpos (1 / (f : ℝ))) hf' hwin
    change (∑ I ∈ sf, 1 / (I.absNorm : ℝ)) ≤ _
    rw [Finset.sum_congr rfl he']
    refine (basePrime_weight_le hs' (fun n => (n : ℝ) ^ (-(f : ℝ)))
      (fun _ => by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left hmain (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul hpos.le]
    have hff : (f : ℝ) ≠ 0 := by positivity
    have hex : 1 / (f : ℝ) * (-((f : ℝ) - 1)) = -(1 - 1 / (f : ℝ)) := by field_simp
    rw [hex]
    ring
  have h₂ := hh 2 (by decide)
  have h₃ := hh 3 (by decide)
  have h₄ := hh 4 (by decide)
  norm_num [Real.rpow_neg] at h₂ h₃ h₄
  have hpow : z ^ (-(2 / 3 : ℝ)) ≤ z ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
  have hpow' : z ^ (-(3 / 4 : ℝ)) ≤ z ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hz (by norm_num)
  have hnonneg : 0 ≤ z ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hpos.le _
  change (∑ I ∈ s₂, 1 / (I.absNorm : ℝ)) + (∑ I ∈ s₃, 1 / (I.absNorm : ℝ)) +
    (∑ I ∈ s₄, 1 / (I.absNorm : ℝ)) ≤ _
  norm_num [Real.rpow_neg] at hpow hpow' hnonneg ⊢
  linarith

theorem smallOrder_reciprocal_le {s : Finset (Ideal O)} (hs : PrimeFamily s)
    {z H : ℝ} (hz : 0 < z) (hH : 0 ≤ H) (hP : ∀ I ∈ s, z ≤ I.absNorm)
    (hord : ∀ I ∈ s, (orderOf (residueUnit I turn) : ℝ) ≤ H) :
    (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤ 18 * H ^ 2 / z := by
  apply finite_reciprocal_le s (fun I => (I.absNorm : ℝ)) hz hP
  have hh : s ⊆ smallOrderPrimes ⌊H⌋₊ := by
    intro I hI
    exact mem_smallOrderPrimes (hs I hI).1 (hs I hI).2 (Nat.le_floor (hord I hI))
  have hc := (Finset.card_le_card hh).trans (smallOrderPrimes_card _)
  refine (by exact_mod_cast hc : (s.card : ℝ) ≤ 18 * (⌊H⌋₊ : ℝ) ^ 2).trans ?_
  have hf := Nat.floor_le hH
  gcongr

theorem smallOrder_tail {s : Finset (Ideal O)} (hs : PrimeFamily s)
    {z γ : ℝ} (hz : 0 < z) (hγ₀ : 0 < γ) (hγ : γ < 1 / 2)
    (hP : ∀ I ∈ s, z < I.absNorm)
    (hord : ∀ I ∈ s, (orderOf (residueUnit I turn) : ℝ) ≤ (I.absNorm : ℝ) ^ γ) :
    (∑ I ∈ s, 1 / (I.absNorm : ℝ)) ≤
      18 * (2 : ℝ) ^ (2 * γ) * z ^ (-(1 - 2 * γ)) / (1 - (2 : ℝ) ^ (-(1 - 2 * γ))) := by
  let C := 18 * (2 : ℝ) ^ (2 * γ)
  let p := 1 - 2 * γ
  have hp : 0 < p := by dsimp [p]; linarith
  have hsum := (summable_dyadic_rpow_neg hp hz).mul_left C
  refine (sum_dyadic_le_tsum s (fun I => (I.absNorm : ℝ)) (fun I => 1 / (I.absNorm : ℝ))
    hz hP hsum (fun j => mul_nonneg (by positivity) (dyadic_power_bound hz j)) ?_).trans_eq ?_
  · intro j
    let x := dyadicPoint z j
    let A := dyadicBand s (fun I => (I.absNorm : ℝ)) x
    have hx := dyadicPoint_pos hz j
    have hB (I : Ideal O) (hI : I ∈ A) : (orderOf (residueUnit I turn) : ℝ) ≤ (2 * x) ^ γ := by
      obtain ⟨hi, hlo, hhi⟩ := mem_dyadicBand.mp hI
      exact (hord I hi).trans (Real.rpow_le_rpow (hx.trans hlo).le hhi hγ₀.le)
    apply (smallOrder_reciprocal_le (s := A) (fun I hI => hs I (mem_dyadicBand.mp hI).1)
      hx (by positivity) (fun I hI => (mem_dyadicBand.mp hI).2.1.le) hB).trans_eq
    change 18 * ((2 * x) ^ γ) ^ (2 : ℕ) / x = C * x ^ (-p)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num) hx.le]
    push_cast
    have hpow : x ^ (2 * γ) / x = x ^ (-p) := by
      calc
        _ = x ^ (2 * γ) / x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = x ^ (2 * γ - 1) := (Real.rpow_sub hx _ _).symm
        _ = _ := by dsimp [p]; congr 1; ring
    rw [show γ * 2 = 2 * γ by ring]
    calc
      _ = C * (x ^ (2 * γ) / x) := by unfold C; ring
      _ = _ := by rw [hpow]
  · rw [tsum_mul_left, tsum_dyadic_rpow_neg hp hz, mul_div_assoc]

end Qrt2.Orders

end
end

section

/-! Counting individual residue fibers in a box in the exponent lattice. -/

noncomputable section
open scoped Classical BigOperators

namespace Qrt2.Orders

open Qrt2.Field Qrt2.Fejer

private theorem interval_progression_card_le (S : Finset ℤ) (d B : ℕ) (a : ℤ)
    (hd : 0 < d) (hS : ∀ x ∈ S, a ≤ x ∧ x ≤ a + (B : ℤ))
    (hcong : ∀ x ∈ S, ∀ y ∈ S, (d : ℤ) ∣ x - y) :
    (S.card : ℝ) ≤ 1 + (B : ℝ) / (d : ℝ) := by
  by_cases hne : S.Nonempty
  · let m := S.min' hne
    have hm : m ∈ S := Finset.min'_mem _ _
    have hd' : 0 < (d : ℤ) := by exact_mod_cast hd
    let k (x : ℤ) : ℕ := ((x - m) / (d : ℤ)).toNat
    have hk (x : ℤ) (hx : x ∈ S) : (d : ℤ) * (k x : ℤ) = x - m := by
      have hmx : 0 ≤ x - m := sub_nonneg.mpr (Finset.min'_le _ _ hx)
      rw [Int.toNat_of_nonneg (Int.ediv_nonneg hmx hd'.le), mul_comm]
      exact Int.ediv_mul_cancel (hcong x hx m hm)
    have hmaps : (S : Set ℤ).MapsTo k (Finset.range (⌊(B : ℝ) / d⌋₊ + 1)) := by
      intro x hx
      have hxb : x - m ≤ (B : ℤ) := by
        linarith [(hS x hx).2, (hS m hm).1]
      rw [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.le_floor
      rw [le_div_iff₀ (by exact_mod_cast hd : 0 < (d : ℝ)), mul_comm]
      exact_mod_cast (hk x hx).trans_le hxb
    have hinj : (S : Set ℤ).InjOn k := by
      intro x hx y hy he
      have hxy : x - m = y - m := by rw [← hk x hx, ← hk y hy, he]
      exact sub_left_injective hxy
    have hc := Finset.card_le_card_of_injOn k hmaps hinj
    rw [Finset.card_range] at hc
    exact (Nat.cast_le.mpr hc).trans (by
      rw [Nat.cast_add, Nat.cast_one, add_comm]
      exact add_le_add_right (Nat.floor_le (by positivity : (0 : ℝ) ≤ (B : ℝ) / d)) _)
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
    positivity

theorem residueUnit_turn_dvd_coordinate_sub (I : Ideal O) (u v : Expo)
    (huv : residueUnit I u = residueUnit I v)
    (ha : u.toAdd.1 = v.toAdd.1) (hs : u.toAdd.2.2 = v.toAdd.2.2) :
    (orderOf (residueUnit I turn) : ℤ) ∣ u.toAdd.2.1 - v.toAdd.2.1 := by
  have hu : u = expo u.toAdd.1 u.toAdd.2.1 u.toAdd.2.2 := rfl
  have hv : v = expo v.toAdd.1 v.toAdd.2.1 v.toAdd.2.2 := rfl
  conv at huv =>
    lhs
    rw [hu, expo_decomp, map_mul, map_mul, map_zpow, map_zpow]
  conv at huv =>
    rhs
    rw [hv, expo_decomp, map_mul, map_mul, map_zpow, map_zpow]
  rw [ha, hs] at huv
  exact (orderOf_dvd_sub_iff_zpow_eq_zpow).mpr
    (mul_left_cancel (mul_right_cancel huv))

theorem unit_fiber_card_le (U : Finset Expo) (B : ℕ) (a₀ b₀ : ℤ)
    (hU : ∀ u ∈ U, (a₀ ≤ u.toAdd.1 ∧ u.toAdd.1 ≤ a₀ + (B : ℤ)) ∧
      (b₀ ≤ u.toAdd.2.1 ∧ u.toAdd.2.1 ≤ b₀ + (B : ℤ)))
    (I : Ideal O) (hI : I.IsPrime) (hI₀ : I ≠ ⊥)
    (z : O) (hz : z ∉ I) (γ : Oˣ) (b : O ⧸ I) :
    ((U.filter fun u => Ideal.Quotient.mk I (z * (γ : O) * (unitMap u : O)) = b).card : ℝ) ≤
    2 * ((B : ℝ) + 1) * (1 + (B : ℝ) / (orderOf (residueUnit I turn) : ℝ)) := by
  let _ : I.IsPrime := hI
  let _ := Ideal.finiteQuotientOfFreeOfNeBot I hI₀
  let S := U.filter fun u => Ideal.Quotient.mk I (z * (γ : O) * (unitMap u : O)) = b
  let g (u : Expo) : ℤ × ZMod 2 := (u.toAdd.1, u.toAdd.2.2)
  let d := orderOf (residueUnit I turn)
  have hd : 0 < d := orderOf_pos _
  let G := (Finset.Icc a₀ (a₀ + (B : ℤ))).product (Finset.univ : Finset (ZMod 2))
  have hG : (S : Set Expo).MapsTo g G := by
    intro u hu
    have hu' := (Finset.mem_filter.mp hu).1
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (hU u hu').1, Finset.mem_univ _⟩
  have hfiber (c : ℤ × ZMod 2) : ((S.filter fun u => g u = c).card : ℝ) ≤
      1 + (B : ℝ) / (d : ℝ) := by
    let V := S.filter fun u => g u = c
    let f (u : Expo) := u.toAdd.2.1
    have hcoords {u v : Expo} (hu : u ∈ V) (hv : v ∈ V) :
        u.toAdd.1 = v.toAdd.1 ∧ u.toAdd.2.2 = v.toAdd.2.2 := by
      have h := (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm
      have ha : (g u).1 = (g v).1 := congrArg Prod.fst h
      have hs : (g u).2 = (g v).2 := congrArg Prod.snd h
      exact ⟨ha, hs⟩
    have hfinj : (V : Set Expo).InjOn f := by
      intro u hu v hv he
      obtain ⟨ha, hs⟩ := hcoords hu hv
      exact Multiplicative.toAdd.injective (Prod.ext ha (Prod.ext he hs))
    have hred {u v : Expo} (hu : u ∈ V) (hv : v ∈ V) :
        residueUnit I u = residueUnit I v := by
      have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.trans
        (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.symm
      simp only [map_mul] at h
      have hz' : Ideal.Quotient.mk I z ≠ 0 := mt (Ideal.Quotient.eq_zero_iff_mem).mp hz
      have hγ : Ideal.Quotient.mk I (γ : O) ≠ 0 := ((γ.isUnit).map _).ne_zero
      apply Units.ext
      simp only [residueUnit_val]
      exact mul_left_cancel₀ (mul_ne_zero hz' hγ) h
    change (V.card : ℝ) ≤ _
    rw [← Finset.card_image_of_injOn hfinj]
    apply interval_progression_card_le _ d B b₀ hd
    · intro x hx
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      exact (hU u (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).2
    · intro x hx y hy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact residueUnit_turn_dvd_coordinate_sub I u v (hred hu hv) (hcoords hu hv).1
        (hcoords hu hv).2
  have hGc : G.card = (B + 1) * 2 := by
    have hlen : a₀ + (B : ℤ) + 1 - a₀ = ((B + 1 : ℕ) : ℤ) := by push_cast; ring
    simp [G, Finset.card_product, Int.card_Icc, hlen, ZMod.card]
  change (S.card : ℝ) ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hG, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ G, (1 + (B : ℝ) / (d : ℝ)) := Finset.sum_le_sum fun c _ => hfiber c
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hGc]; push_cast; ring

end Qrt2.Orders

end
end
