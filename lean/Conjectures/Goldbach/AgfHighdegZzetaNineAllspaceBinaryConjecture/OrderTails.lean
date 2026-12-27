import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.UnitOrders

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from UnitPrimes and BandsReal in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


open NumberField Finset CMGold
open scoped Classical BigOperators
noncomputable section
namespace NineCM.Orders
open NineCM.Field NineCM.Fejer

def turnDifference (n : ℕ) : O := (unitMap turn : O)^n - 1

theorem turnDifference_ne_zero {n : ℕ} (hn : 0 < n) : turnDifference n ≠ 0 := by
  have he : turnDifference n = into (Cubic81.Orders.turnDifference n) := by
    rw [turnDifference,unit_turn,Cubic81.Orders.turnDifference,map_sub,map_pow,map_one,
      Cubic81.Orders.turnU_val,into_root]
  exact fun h => Cubic81.Orders.turnDifference_ne_zero hn
    (into_inj (he.symm.trans (h.trans (map_zero _).symm)))

theorem absNorm_turnDifference_le {n : ℕ} (hn : 0 < n) :
    (Ideal.span {turnDifference n}).absNorm ≤ 2 ^ (18 * n) := by
  have h (v : InfinitePlace K) :
      ‖emb (turnDifference n) v‖ ≤ (2:ℝ)^(3*n) := by
    let ψ : O →+* ℂ := v.embedding.comp (algebraMap O K)
    have hr : ‖ψ CycloNine.r‖ = 1 := by
      apply le_antisymm
      · apply le_of_pow_le_pow_left₀ (n:=9) (by decide) zero_le_one
        rw [← norm_pow,←map_pow,CycloNine.r9,map_one,show ‖(1:ℂ)‖ = 1 by simp,one_pow]
      apply le_of_pow_le_pow_left₀ (n:=9) (by decide) (norm_nonneg _)
      rw [← norm_pow,←map_pow,CycloNine.r9,map_one,show ‖(1:ℂ)‖ = 1 by simp,one_pow]
    have ht : ‖ψ root‖ ≤ 2 := by
      rw [root,CycloNine.t,map_neg,map_add,map_pow,norm_neg]
      refine (norm_add_le _ _).trans ?_
      rw [norm_pow,hr,one_pow]
      norm_num
    change ‖ψ (turnDifference n)‖ ≤ _
    rw [turnDifference,unit_turn,map_sub,map_one,map_pow]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,show ‖(1:ℂ)‖ = 1 by simp]
    have hx : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    calc
      _ ≤ (2:ℝ)^n+(2:ℝ)^n := add_le_add (pow_le_pow_left₀ (norm_nonneg _) ht _) hx
      _ = (2:ℝ)^(n+1) := by rw [pow_succ];ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have he := nrm_upper_of_emb_le (by positivity) h
  rw [deg_eq,rank,← pow_mul,show 3*n*6=18*n by ring] at he
  rw [Ideal.absNorm_span_singleton]
  exact_mod_cast (show (CMGold.nrm (turnDifference n):ℝ) ≤ 2^(18*n) from he)

def shortPowerProduct (Y : ℕ) : O :=
  ∏ k ∈ Finset.range Y, turnDifference (k + 1)

theorem shortPowerProduct_ne_zero (Y : ℕ) : shortPowerProduct Y ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k _ => turnDifference_ne_zero (Nat.succ_pos k)

theorem absNorm_shortPowerProduct_le (Y : ℕ) :
    (Ideal.span {shortPowerProduct Y}).absNorm ≤ 2 ^ (18 * Y ^ 2) := by
  have hs : Ideal.span {shortPowerProduct Y} =
      ∏ k ∈ Finset.range Y, Ideal.span {turnDifference (k + 1)} := by
    unfold shortPowerProduct
    induction Y with
    | zero => simp
    | succ Y ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ← Ideal.span_singleton_mul_span_singleton,
        ih]
  rw [hs, map_prod]
  calc
    _ ≤ ∏ _k ∈ Finset.range Y, 2 ^ (18 * Y) := by
      refine Finset.prod_le_prod fun k hk => (absNorm_turnDifference_le (Nat.succ_pos k)).trans ?_
      exact Nat.pow_le_pow_right (by decide) (by
        have hky := Finset.mem_range.mp hk
        omega)
    _ = _ := by rw [Finset.prod_const, Finset.card_range, ← pow_mul]; congr 1; ring

def smallOrderPrimes (Y : ℕ) : Finset (Ideal O) := primeDivisors (shortPowerProduct Y)

theorem mem_smallOrderPrimes {Y : ℕ} {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥)
    (h : orderOf (residueUnit I turn) ≤ Y) : I ∈ smallOrderPrimes Y := by
  rw [smallOrderPrimes, mem_primeDivisors (shortPowerProduct_ne_zero Y)]
  refine ⟨hI, ?_⟩
  let _ := Ideal.finiteQuotientOfFreeOfNeBot I hI₀
  let m := orderOf (residueUnit I turn)
  have hm : 0 < m := orderOf_pos _
  have hmem : m - 1 ∈ Finset.range Y := Finset.mem_range.mpr (by omega)
  apply I.mem_of_dvd (Finset.dvd_prod_of_mem _ hmem)
  have hp := pow_orderOf_eq_one (residueUnit I turn)
  have hval : (residueUnit I turn : O ⧸ I) = Ideal.Quotient.mk I (unitMap turn : O) := by
    rfl
  rw [Nat.sub_add_cancel hm, ← Ideal.Quotient.eq_zero_iff_mem]
  have hz := congrArg (fun v : (O ⧸ I)ˣ => (v : O ⧸ I)) hp
  change ((residueUnit I turn ^ m : (O ⧸ I)ˣ) : O ⧸ I) = (↑(1 : (O ⧸ I)ˣ)) at hz
  rw [Units.val_pow_eq_pow_val, Units.val_one, hval] at hz
  simpa only [turnDifference, map_sub, map_pow, map_one] using sub_eq_zero.mpr hz

theorem smallOrderPrimes_card (Y : ℕ) : (smallOrderPrimes Y).card ≤ 18 * Y ^ 2 := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (idealPrimeFactors_pow_card_le_absNorm
    (Ideal.span_singleton_eq_bot.not.mpr (shortPowerProduct_ne_zero Y))).trans
      (absNorm_shortPowerProduct_le Y)

end NineCM.Orders
end

section

/-! Reciprocal prime ideal bounds obtained from the norm of short powers. -/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace NineCM.Orders

open NineCM.Field NineCM.Fejer

def PrimeFamily (s : Finset (Ideal O)) : Prop :=
  ∀ I ∈ s, I.IsPrime ∧ I ≠ ⊥


open Cubic81.Orders (finite_reciprocal_le dyadicPoint dyadicBand dyadicPoint_pos
  mem_dyadicBand summable_dyadic_rpow_neg sum_dyadic_le_tsum dyadic_power_bound
  tsum_dyadic_rpow_neg)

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

end NineCM.Orders

end
end

section

/-! Counting individual residue fibers in a box in the exponent lattice. -/

noncomputable section
open scoped Classical BigOperators

namespace NineCM.Orders

open NineCM.Field NineCM.Fejer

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

end NineCM.Orders

end
end
