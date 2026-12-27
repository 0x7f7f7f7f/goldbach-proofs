import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.Separation
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.FieldSupply
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.LocalWave
import Conjectures.Goldbach.AntoQuarticPureThreeAllspaceEvenSumConjecture.SievePrelim

-- SPDX-License-Identifier: Apache-2.0
-- Includes changes from the Apache-2.0 quartic-2 development (gb_agoc_zfourth2_acct1).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-! Unit residue maps and the finite quotient of the exponent lattice. -/

noncomputable section
open scoped Classical

namespace Quartic3.Orders

open Quartic3.Field Quartic3.Fejer

abbrev Label (E : ℕ) := Multiplicative (ZMod E × ZMod E × ZMod 2)

def labelMap (E : ℕ) : Expo →* Label E :=
  AddMonoidHom.toMultiplicative <|
    (Int.castAddHom (ZMod E)).prodMap <|
      (Int.castAddHom (ZMod E)).prodMap (AddMonoidHom.id (ZMod 2))

theorem labelMap_expo (E : ℕ) (a b : ℤ) (s : ZMod 2) :
    labelMap E (expo a b s) = Multiplicative.ofAdd ((a : ZMod E), (b : ZMod E), s) :=
  rfl

theorem labelMap_surjective (E : ℕ) : Function.Surjective (labelMap E) := by
  intro h
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective h.toAdd.1
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective h.toAdd.2.1
  refine ⟨expo a b h.toAdd.2.2, ?_⟩
  rw [labelMap_expo, ha, hb]
  rfl

theorem label_card (E : ℕ) [NeZero E] : Nat.card (Label E) = 2 * E ^ 2 := by
  change Nat.card (ZMod E × ZMod E × ZMod 2) = _
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card]
  ring

theorem labelMap_eq_one_iff (E : ℕ) (he : 2 ∣ E) (u : Expo) :
    labelMap E u = 1 ↔ ∃ v : Expo, v ^ E = u := by
  generalize hu : u.toAdd = x
  obtain ⟨a, b, s⟩ := x
  have heq : u = expo a b s := congrArg Multiplicative.ofAdd hu
  subst u
  have hzero : ∀ t : ZMod 2, E • t = 0 := by
    intro t
    rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff E 2).mpr he, zero_mul]
  constructor
  · intro h
    have ha : (a : ZMod E) = 0 := congrArg (fun z => z.toAdd.1) h
    have hb : (b : ZMod E) = 0 := congrArg (fun z => z.toAdd.2.1) h
    have hs : s = 0 := congrArg (fun z => z.toAdd.2.2) h
    obtain ⟨a', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a E).mp ha
    obtain ⟨b', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd b E).mp hb
    refine ⟨expo a' b' 0, ?_⟩
    apply Multiplicative.toAdd.injective
    simp [expo, hs]
  · rintro ⟨v, hv⟩
    have hv' := congrArg Multiplicative.toAdd hv
    change E • v.toAdd = (a, b, s) at hv'
    have hs₀ : E • v.toAdd.2.2 = 0 := hzero _
    have ha := congrArg Prod.fst hv'
    have hb := congrArg (fun x => x.2.1) hv'
    have hs : 0 = s := hs₀.symm.trans (congrArg (fun x => x.2.2) hv')
    have hd₁ : (↑E : ℤ) ∣ a := ⟨v.toAdd.1, by simpa [nsmul_eq_mul] using ha.symm⟩
    have hd₂ : (↑E : ℤ) ∣ b := ⟨v.toAdd.2.1, by simpa [nsmul_eq_mul] using hb.symm⟩
    simp [labelMap_expo, (ZMod.intCast_zmod_eq_zero_iff_dvd a E).mpr hd₁,
      (ZMod.intCast_zmod_eq_zero_iff_dvd b E).mpr hd₂, ← hs]

def residueUnit (I : Ideal O) : Expo →* (O ⧸ I)ˣ :=
  (Units.map (Ideal.Quotient.mk I).toMonoidHom).comp unitMap

theorem residueUnit_val (I : Ideal O) (u : Expo) :
    (residueUnit I u : O ⧸ I) = Ideal.Quotient.mk I (unitMap u : O) :=
  rfl

def labelUnit (E : ℕ) (he : 2 ∣ E) (I : Ideal O)
    (hI : ∀ u : Expo, residueUnit I (u ^ E) = 1) :
    Label E →* (O ⧸ I)ˣ :=
  (labelMap E).liftOfSurjective (labelMap_surjective E) <|
    ⟨residueUnit I, fun u hu => by
      obtain ⟨v, rfl⟩ := (labelMap_eq_one_iff E he u).mp (MonoidHom.mem_ker.mp hu)
      exact MonoidHom.mem_ker.mpr (hI v)⟩

theorem labelUnit_apply (E : ℕ) (he : 2 ∣ E) (I : Ideal O)
    (hI : ∀ u : Expo, residueUnit I (u ^ E) = 1) (u : Expo) :
    labelUnit E he I hI (labelMap E u) = residueUnit I u := by
  simp [labelUnit]

theorem labelUnit_range (E : ℕ) (he : 2 ∣ E) (I : Ideal O)
    (hI : ∀ u : Expo, residueUnit I (u ^ E) = 1) :
    (labelUnit E he I hI).range = (residueUnit I).range := by
  ext v
  constructor
  · rintro ⟨h, rfl⟩
    obtain ⟨u, rfl⟩ := labelMap_surjective E h
    exact ⟨u, (labelUnit_apply E he I hI u).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨labelMap E u, labelUnit_apply E he I hI u⟩

def residueOrder (I : Ideal O) : ℕ :=
  Nat.card (residueUnit I).range

def poweredResidue (E : ℕ) (I : Ideal O) : Expo →* (O ⧸ I)ˣ :=
  (powMonoidHom E).comp (residueUnit I)

theorem poweredResidue_apply (E : ℕ) (I : Ideal O) (u : Expo) :
    poweredResidue E I u = residueUnit I (u ^ E) := by
  simp [poweredResidue]

def poweredOrder (E : ℕ) (I : Ideal O) : ℕ :=
  Nat.card (poweredResidue E I).range

theorem poweredOrder_eq_one_iff (E : ℕ) (I : Ideal O) :
    poweredOrder E I = 1 ↔ ∀ u : Expo, residueUnit I (u ^ E) = 1 := by
  rw [poweredOrder, ← Subgroup.eq_bot_iff_card, MonoidHom.range_eq_bot_iff]
  simp [MonoidHom.ext_iff, poweredResidue_apply]

theorem local_unit_card (I : Ideal O) (hI : I.IsPrime) (hI₀ : I ≠ ⊥) :
    Nat.card (O ⧸ I)ˣ = I.absNorm - 1 := by
  let _ : I.IsMaximal := hI.isMaximal hI₀
  let _ := Ideal.Quotient.field I
  rw [Nat.card_units, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem residueOrder_dvd (I : Ideal O) (hI : I.IsPrime) (hI₀ : I ≠ ⊥) :
    residueOrder I ∣ I.absNorm - 1 := by
  rw [residueOrder, ← local_unit_card I hI hI₀]
  exact Subgroup.card_subgroup_dvd_card _

theorem orderOf_residue_dvd (I : Ideal O) (u : Expo) :
    orderOf (residueUnit I u) ∣ residueOrder I := by
  let f := residueUnit I
  change orderOf (f.range.subtype (f.rangeRestrict u)) ∣ Nat.card f.range
  rw [orderOf_injective f.range.subtype f.range.subtype_injective]
  exact orderOf_dvd_natCard _

theorem poweredOrder_formula (E : ℕ) (I : Ideal O) (hI : I.IsPrime) (hI₀ : I ≠ ⊥) :
    poweredOrder E I = residueOrder I / Nat.gcd (residueOrder I) E := by
  let _ : I.IsPrime := hI
  let _ := Ideal.finiteQuotientOfFreeOfNeBot I hI₀
  let f := residueUnit I
  let g : f.range →* f.range := powMonoidHom E
  change Nat.card ((poweredResidue E I).range) = _
  have hr : (poweredResidue E I).range = g.range.map f.range.subtype := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨g (f.rangeRestrict u), ⟨f.rangeRestrict u, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      obtain ⟨u, rfl⟩ := f.rangeRestrict_surjective y
      exact ⟨u, rfl⟩
  rw [hr, Subgroup.card_map_of_injective f.range.subtype_injective]
  exact IsCyclic.card_powMonoidHom_range f.range E

theorem expo_decomp (a b : ℤ) (s : ZMod 2) :
    expo a b s = grow ^ a * turn ^ b * expo 0 0 s := by
  apply Multiplicative.toAdd.injective
  simp [expo, grow, turn]

theorem parity_pow_eq_one (E : ℕ) (he : 2 ∣ E) (s : ZMod 2) :
    expo 0 0 s ^ E = 1 := by
  apply Multiplicative.toAdd.injective
  have hzero := (ZMod.natCast_eq_zero_iff E 2).mpr he
  change E • ((0 : ℤ), (0 : ℤ), s) = (0, 0, 0)
  ext <;> simp [nsmul_eq_mul, hzero]

theorem poweredOrder_le_mul (E : ℕ) (he : 2 ∣ E) (I : Ideal O) (hI : I.IsPrime)
    (hI₀ : I ≠ ⊥) :
    poweredOrder E I ≤ orderOf (residueUnit I (grow ^ E)) *
      orderOf (residueUnit I (turn ^ E)) := by
  let _ : I.IsPrime := hI
  let _ := Ideal.finiteQuotientOfFreeOfNeBot I hI₀
  let f := poweredResidue E I
  obtain ⟨v, hv⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic f.range)
  obtain ⟨u, rfl⟩ := f.rangeRestrict_surjective v
  let A := orderOf (residueUnit I (grow ^ E))
  let B := orderOf (residueUnit I (turn ^ E))
  have ha : f grow ^ (A * B) = 1 := by
    rw [poweredResidue_apply, pow_mul]
    change ((residueUnit I (grow ^ E)) ^ orderOf (residueUnit I (grow ^ E))) ^ B = 1
    simp
  have hb : f turn ^ (A * B) = 1 := by
    rw [mul_comm A B, poweredResidue_apply, pow_mul]
    change ((residueUnit I (turn ^ E)) ^ orderOf (residueUnit I (turn ^ E))) ^ A = 1
    simp
  have hpar (s : ZMod 2) : f (expo 0 0 s) = 1 := by
    rw [poweredResidue_apply, parity_pow_eq_one E he, map_one]
  have hpow : f u ^ (A * B) = 1 := by
    have hu : u = expo u.toAdd.1 u.toAdd.2.1 u.toAdd.2.2 := rfl
    nth_rw 1 [hu]
    rw [expo_decomp, map_mul, map_mul, map_zpow, map_zpow, hpar, mul_one, mul_pow]
    rw [← zpow_natCast (f grow ^ u.toAdd.1), ← zpow_natCast (f turn ^ u.toAdd.2.1),
      ← zpow_mul, ← zpow_mul, zpow_mul', zpow_mul', zpow_natCast, zpow_natCast, ha, hb]
    simp
  have hk : 0 < A * B := Nat.mul_pos (orderOf_pos _) (orderOf_pos _)
  change Nat.card f.range ≤ A * B
  rw [← hv, ← orderOf_injective f.range.subtype f.range.subtype_injective]
  exact Nat.le_of_dvd hk (orderOf_dvd_of_pow_eq_one hpow)

theorem poweredOrder_pow_le_one_generator (E : ℕ) (he : 2 ∣ E)
    (I : Ideal O) (hI : I.IsPrime) (hI₀ : I ≠ ⊥) (ζ : ℝ)
    (h : (I.absNorm : ℝ) ^ ζ ≤ poweredOrder E I) :
    (I.absNorm : ℝ) ^ (ζ / 2) ≤ orderOf (residueUnit I (grow ^ E)) ∨
      (I.absNorm : ℝ) ^ (ζ / 2) ≤ orderOf (residueUnit I (turn ^ E)) := by
  have hP : 0 < (I.absNorm : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI₀)
  have hprod := poweredOrder_le_mul E he I hI hI₀
  by_contra! hneg
  obtain ⟨ha, hb⟩ := hneg
  have hh := (mul_le_mul_of_nonneg_right ha.le (by positivity :
    (0 : ℝ) ≤ orderOf (residueUnit I (turn ^ E)))).trans_lt
      (mul_lt_mul_of_pos_left hb (Real.rpow_pos_of_pos hP (ζ / 2)))
  rw [← Real.rpow_add hP, show ζ / 2 + ζ / 2 = ζ by ring] at hh
  exact (not_lt_of_ge (h.trans (by exact_mod_cast hprod))) hh

end Quartic3.Orders

end
end

section

/-! Norm bounds for small-order units and finite ideal reduction. -/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Quartic3.Orders

open Quartic3.Field Quartic3.Fejer

theorem coords_ofQuad (x : Quad) : coords.symm (ofQuad x) = x :=
  coords.symm_apply_apply x

def archEval {t : ℝ} (ht : Root t) (i : Fin 3) : O →+* ℂ where
  toFun x := arch t i (coords.symm x)
  map_zero' := by simp
  map_one' := by
    rw [← ofQuad_one]
    simpa only [coords_ofQuad] using arch_one_unit t i
  map_add' := by simp
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := ofQuad_onto x
    obtain ⟨b, rfl⟩ := ofQuad_onto y
    rw [← ofQuad_mul]
    simpa only [coords_ofQuad] using arch_mul ht.quart i a b


theorem archEval_turn {t : ℝ} (ht : Root t) (i : Fin 3) :
    archEval ht i (turnU : O) = arch t i (1,-1,0,1) := by
  change arch t i (coords.symm (ofQuad (1,-1,0,1))) = _
  rw [coords_ofQuad]

theorem archEval_turn_bound {t : ℝ} (ht : Root t) (i : Fin 3) :
    ‖archEval ht i (turnU : O)‖ ≤ (2 : ℝ) ^ 2 := by
  rw [archEval_turn,←unitVec_turn,←abs_place]
  have hp := ht.lo
  fin_cases i
  · change |place t turn 0| ≤ _
    rw [abs_of_pos (zero_lt_one.trans ht.turn0),place_turn_zero]
    have h := pow_lt_pow_right₀ hp (show (3:ℕ)<4 by decide)
    rw [ht.quart] at h
    linarith
  · exact (abs_lt.mpr ht.turn1_bounds).le.trans (by norm_num)
  · change |place t turn 2| ≤ _
    have hf : t^2 ≤ 2 := le_of_pow_le_pow_left₀ (n:=2) (by decide) (by norm_num)
      (by rw [←pow_mul]; norm_num [ht.quart])
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by norm_num)
    rw [ht.turn_sq]
    linarith only [hf]

theorem archEval_norm {t : ℝ} (ht : Root t) (x : O) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ i : Fin 3, ‖archEval ht i x‖^mult i := by
  obtain ⟨v, rfl⟩ := ofQuad_onto x
  rw [norm_eq, ← arch_prod ht.quart]
  simp only [archEval, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, coords_ofQuad]

def turnDifference (n : ℕ) : O := (turnU : O) ^ n - 1

theorem turnDifference_ne_zero {n : ℕ} (hn : 0 < n) : turnDifference n ≠ 0 := by
  obtain ⟨t, ht⟩ := root_exists
  intro h
  have he := congrArg (archEval ht 0) h
  simp only [turnDifference, map_sub, map_pow, map_one, map_zero, archEval_turn] at he

  rw [←unitVec_turn] at he
  have he' : place t turn 0 ^ n - 1 = 0 := by
    apply Complex.ofReal_injective
    push_cast
    exact he
  exact (one_lt_pow₀ ht.turn0 hn.ne').ne' (sub_eq_zero.mp he')

theorem absNorm_turnDifference_le {n : ℕ} (hn : 0 < n) :
    (Ideal.span {turnDifference n}).absNorm ≤ 2 ^ (18 * n) := by
  obtain ⟨t, ht⟩ := root_exists
  rw [Ideal.absNorm_span_singleton]
  suffices h : |((Algebra.norm ℤ (turnDifference n) : ℤ) : ℝ)| ≤ (2 : ℝ) ^ (18 * n) by
    apply (Nat.cast_le (α := ℝ)).mp
    simpa only [Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow, Nat.cast_ofNat] using h
  rw [archEval_norm ht]

  have hi (i : Fin 3) : ‖archEval ht i (turnDifference n)‖ ≤ (2 : ℝ) ^ (3 * n) := by
    rw [turnDifference, map_sub, map_pow, map_one]
    calc
      _ ≤ ‖archEval ht i (turnU : O) ^ n‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ ≤ (2 : ℝ) ^ (2 * n) + 1 := by
        rw [norm_pow, pow_mul, show ‖(1:ℂ)‖ = 1 by simp]
        gcongr
        exact archEval_turn_bound ht i
      _ ≤ (2 : ℝ) ^ (2 * n + 1) := by
        rw [pow_succ]
        have hpow : 1 ≤ (2 : ℝ) ^ (2 * n) := one_le_pow₀ (by norm_num)
        linarith
      _ ≤ (2 : ℝ) ^ (3 * n) :=
        (pow_le_pow_iff_right₀ (by norm_num)).mpr (by omega)
  rw [Fin.prod_univ_three]
  simp [mult]
  calc
    _ ≤ (2:ℝ)^(3*n) * 2^(3*n) * (2^(3*n))^2 := by gcongr <;> apply hi
    _ ≤ _ := by
      rw [← pow_mul,← pow_add,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

def idealPrimeFactors (J : Ideal O) : Finset (Ideal O) :=
  (UniqueFactorizationMonoid.normalizedFactors J).toFinset

theorem mem_idealPrimeFactors {I J : Ideal O} (hJ : J ≠ ⊥) :
    I ∈ idealPrimeFactors J ↔ I.IsPrime ∧ J ≤ I := by
  rw [idealPrimeFactors, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff hJ]

theorem prime_absNorm_ge_two {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥) :
    2 ≤ I.absNorm := by
  have hzero := Ideal.absNorm_eq_zero_iff.not.mpr hI₀
  have hone := Ideal.absNorm_eq_one_iff.not.mpr hI.ne_top
  omega

theorem idealPrimeFactors_pow_card_le_absNorm {J : Ideal O} (hJ : J ≠ ⊥) :
    2 ^ (idealPrimeFactors J).card ≤ J.absNorm := by
  have hd : (∏ I ∈ idealPrimeFactors J, I) ∣ J := by
    exact (Multiset.toFinset_prod_dvd_prod
      (UniqueFactorizationMonoid.normalizedFactors J)).trans
        (dvd_of_eq (Ideal.prod_normalizedFactors_eq_self hJ))
  have hnorm : (∏ I ∈ idealPrimeFactors J, I.absNorm) ≤ J.absNorm := by
    rw [← map_prod]
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ))
      (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hd))
  rw [← Finset.prod_const]
  refine (Finset.prod_le_prod fun I hI => ?_).trans hnorm
  obtain ⟨hp, hle⟩ := (mem_idealPrimeFactors hJ).mp hI
  exact prime_absNorm_ge_two hp (by intro h; exact hJ (le_bot_iff.mp (h ▸ hle)))

def primeDivisors (x : O) : Finset (Ideal O) := idealPrimeFactors (Ideal.span {x})

theorem mem_primeDivisors {x : O} (hx : x ≠ 0) {I : Ideal O} :
    I ∈ primeDivisors x ↔ I.IsPrime ∧ x ∈ I := by
  rw [primeDivisors, mem_idealPrimeFactors (Ideal.span_singleton_eq_bot.not.mpr hx),
    Ideal.span_le, Set.singleton_subset_iff]
  rfl

theorem primeDivisors_pow_card_le_norm {x : O} (hx : x ≠ 0) :
    2 ^ (primeDivisors x).card ≤ ((Algebra.norm ℤ x : ℤ)).natAbs := by
  rw [← Ideal.absNorm_span_singleton]
  exact idealPrimeFactors_pow_card_le_absNorm (Ideal.span_singleton_eq_bot.not.mpr hx)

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
  have hval : (residueUnit I turn : O ⧸ I) = Ideal.Quotient.mk I (turnU : O) := by
    rw [residueUnit_val, ← unitVec_eval, unitVec_turn]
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

theorem prime_ideals_crt (s : Finset (Ideal O))
    (hs : ∀ I ∈ s, I.IsPrime ∧ I ≠ ⊥) :
    Function.Surjective (fun x : O => fun I : ↥s => Ideal.Quotient.mk I.1 x) := by
  intro x
  have hc : Pairwise (Function.onFun IsCoprime (fun I : ↥s => I.1)) := by
    intro I J h
    refine Ideal.coprime_of_no_prime_ge fun P hIP hJP hp => ?_
    have hi := hs I.1 I.2
    have hj := hs J.1 J.2
    exact h (Subtype.ext (((hi.1.isMaximal hi.2).eq_of_le hp.ne_top hIP).trans
      ((hj.1.isMaximal hj.2).eq_of_le hp.ne_top hJP).symm))
  obtain ⟨r, hr⟩ := Ideal.pi_quotient_surjective hc x
  exact ⟨r, funext hr⟩

end Quartic3.Orders

end
end

section

/-! Ideal moduli and the number of primes over a rational prime. -/

noncomputable section
open scoped Classical BigOperators

namespace Quartic3.Orders

open Quartic3.Field Quartic3.Fejer

open Quartic3.Supply (modulus modulus_ne idx idx_level scalar_pos)

theorem modulus_absNorm (m : Level) : (modulus m).absNorm = idx m := rfl

theorem modulus_quotient_card (m : Level) : Nat.card (O ⧸ modulus m) = idx m :=
  (Ideal.absNorm_eq_natCard _).symm

def primesAbove (m : Level) : Finset (Ideal O) := idealPrimeFactors (modulus m)

theorem mem_primesAbove {m : Level} (hm : 0 < m) {I : Ideal O} :
    I ∈ primesAbove m ↔ I.IsPrime ∧ m ≤ I :=
  mem_idealPrimeFactors (modulus_ne hm)

lemma mem_primesAbove_level {m : ℕ} (hm : 0 < m) {I : Ideal O} :
    I ∈ primesAbove (Supply.level m) ↔ I.IsPrime ∧ (m : O) ∈ I :=
  mem_primeDivisors (Nat.cast_ne_zero.mpr hm.ne')

theorem prime_absNorm_data {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥) :
    ∃ p f : ℕ, p.Prime ∧ (p : O) ∈ I ∧ 0 < f ∧ f ≤ 4 ∧ I.absNorm = p ^ f := by
  let _ := hI.isMaximal hI₀
  obtain ⟨p, f, hf, hpI, hp, heq⟩ := Ideal.exists_prime_and_absNorm_eq_pow I
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hpI)
  change I.absNorm ∣ (Supply.level p).absNorm at hdvd
  rw [heq, show (Supply.level p).absNorm = p^4 from idx_level p] at hdvd
  exact ⟨p, f, hp, hpI, hf, (Nat.pow_le_pow_iff_right hp.one_lt).mp
    (Nat.le_of_dvd (pow_pos hp.pos _) hdvd), heq⟩

theorem absNorm_primeAbove_pow {p : ℕ} (hp : p.Prime) {I : Ideal O} (hI : I ∈ primesAbove (Supply.level p)) :
    ∃ f : ℕ, 0 < f ∧ f ≤ 4 ∧ I.absNorm = p ^ f := by
  obtain ⟨hi, hpi⟩ := (mem_primesAbove_level hp.pos).mp hI
  have hI₀ : I ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hpi
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hpi
  obtain ⟨q, f, hq, _, hf₀, hf₃, heq⟩ := prime_absNorm_data hi hI₀
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hpi)
  change I.absNorm ∣ (Supply.level p).absNorm at hdvd
  rw [heq, show (Supply.level p).absNorm = p^4 from idx_level p] at hdvd
  have hqp := (Nat.prime_dvd_prime_iff_eq hq hp).mp
    (hq.dvd_of_dvd_pow ((dvd_pow_self q hf₀.ne').trans hdvd))
  exact ⟨f, hf₀, hf₃, hqp ▸ heq⟩

theorem primesAbove_card_le_four {p : ℕ} (hp : p.Prime) : (primesAbove (Supply.level p)).card ≤ 4 := by
  apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
  have hd : (∏ I ∈ primesAbove (Supply.level p), I) ∣ Supply.level p := by
    exact (Multiset.toFinset_prod_dvd_prod
      (UniqueFactorizationMonoid.normalizedFactors (Supply.level p))).trans
        (dvd_of_eq (Ideal.prod_normalizedFactors_eq_self (modulus_ne (scalar_pos hp.pos))))
  have hn := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hd)
  rw [map_prod, show (Supply.level p).absNorm = p^4 from idx_level p] at hn
  rw [← Finset.prod_const]
  refine (Finset.prod_le_prod fun I hI => ?_).trans (Nat.le_of_dvd (pow_pos hp.pos _) hn)
  obtain ⟨f, hf, _, h⟩ := absNorm_primeAbove_pow hp hI
  simpa only [h, pow_one] using (Nat.pow_le_pow_right hp.pos hf)


theorem residueUnit_turn_val (I : Ideal O) :
    (residueUnit I turn : O ⧸ I) = Ideal.Quotient.mk I (turnU : O) := by
  rw [residueUnit_val, ← unitVec_eval, unitVec_turn]
  rfl

end Quartic3.Orders
end
end
section

section
/-!
Finite counting identities used for sampling and for passage to product
residue fields.
-/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Quartic3.Covers

def hit (p : Prop) : ℝ := if p then 1 else 0

lemma hit_yes {p : Prop} (h : p) : hit p = 1 := ite_eq_left h

lemma hit_no {p : Prop} (h : ¬p) : hit p = 0 := ite_eq_right h

lemma hit_nonneg (p : Prop) : 0 ≤ hit p := by unfold hit; split <;> norm_num

lemma hit_le_one (p : Prop) : hit p ≤ 1 := by unfold hit; split <;> norm_num

lemma hit_and (p q : Prop) : hit (p ∧ q) = hit p * hit q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hit,hp,hq]

lemma hit_mul (p : Prop) (r : ℝ) [Decidable p] : hit p * r = if p then r else 0 := by
  by_cases hp : p <;> simp [hit,hp]

lemma hit_mono {p q : Prop} (hpq : p → q) : hit p ≤ hit q := by
  by_cases hp : p
  · rw [hit_yes hp, hit_yes (hpq hp)]
  · rw [hit_no hp]
    exact hit_nonneg _

variable {A B : Type*} [Fintype A] [Fintype B]

lemma mean_prod (f : A × B → ℝ) :
    (𝔼 z, f z) = 𝔼 a, 𝔼 b, f (a,b) := by
  simp only [expect_eq_sum_div_card, card_univ, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, ← sum_div]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

lemma mean_hit_eq [DecidableEq A] (a : A) (f : A → ℝ) :
    (𝔼 x : A, hit (x = a) * f x) = f a / (Fintype.card A : ℝ) := by
  simp only [hit_mul, expect_eq_sum_div_card, card_univ, sum_ite_eq', mem_univ, ite_true]

lemma mean_hit_eq_const (a : A) :
    (𝔼 x : A, hit (x = a)) = (Fintype.card A : ℝ)⁻¹ := by
  simpa using mean_hit_eq a (fun _ => (1:ℝ))

lemma mean_sum (f : A → ℝ) :
    ∑ a, f a = (Fintype.card A : ℝ) * 𝔼 a, f a := by
  rcases isEmpty_or_nonempty A with h|h
  · simp [Fintype.card_eq_zero]
  rw [expect_eq_sum_div_card, card_univ, mul_div_cancel₀ _ (by positivity)]

lemma sum_hit (s : Finset A) :
    (∑ a : A, hit (a ∈ s)) = (s.card : ℝ) := by
  rw [← sum_subset (subset_univ s) (f := fun a => hit (a ∈ s))
    (fun a _ ha => hit_no ha)]
  rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun _ ha => hit_yes ha)]
  simp

lemma mean_hit (s : Finset A) :
    (𝔼 a : A, hit (a ∈ s)) = (s.card : ℝ) / Fintype.card A := by
  rw [expect_eq_sum_div_card, sum_hit, card_univ]

lemma hit_all (p : A → Prop) : hit (∀ a, p a) = ∏ a, hit (p a) := by
  by_cases h : ∀ a, p a
  · rw [hit_yes h, prod_eq_one (fun a _ => hit_yes (h a))]
  rw [hit_no h]
  obtain ⟨a,ha⟩ := not_forall.mp h
  exact (prod_eq_zero (mem_univ a) (hit_no ha)).symm

lemma mean_hit_any (p : A → B → Prop) :
    (𝔼 b, hit (∃ a, p a b)) ≤ ∑ a, 𝔼 b, hit (p a b) := by
  rw [← expect_sum_comm]
  apply expect_le_expect
  intro b _
  by_cases hb : ∃ a, p a b
  · rw [hit_yes hb]
    obtain ⟨a,ha⟩ := hb
    rw [← hit_yes ha]
    exact single_le_sum (f := fun a => hit (p a b)) (fun _ _ => hit_nonneg _) (mem_univ a)
  rw [hit_no hb]
  exact sum_nonneg fun _ _ => hit_nonneg _

end Quartic3.Covers
end
end

section
/-!
Counting admissible translates of finite patterns by reduction to the product
of residue fields. The original finite quotient may have nilpotents.
-/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Quartic3.Covers
open Fejer Quartic3.Field Orders

section Hom
variable {A B : Type} [Fintype A]

lemma mean_add_image [AddGroup A] [AddGroup B] [Fintype B] (f : A →+ B)
    (hf : Function.Surjective f) (g : B → ℝ) :
    (𝔼 a, g (f a)) = 𝔼 b, g b := by
  have h (b : B) : (𝔼 a, g (b + f a)) = 𝔼 a, g (f a) := by
    obtain ⟨x,rfl⟩ := hf b
    exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun a => by simp
  have k (a : A) : (𝔼 b, g (b + f a)) = 𝔼 b, g b :=
    Fintype.expect_equiv (Equiv.addRight (f a)) _ _ fun _ => rfl
  calc
    _ = 𝔼 b, 𝔼 a, g (b + f a) := by simp only [h, Fintype.expect_const]
    _ = _ := by rw [expect_comm]; simp only [k, Fintype.expect_const]

end Hom

def accepts {G I : Type} [AddCommGroup G] (S : Finset G) (x : G) (b : I → G) : Prop :=
  ∀ i, x + b i ∈ S

section Count

variable {P I G : Type} [Fintype P] [DecidableEq P] {F : P → Type}
  [∀ p, Fintype (F p)] [Fintype G] [Fintype I]

lemma mean_pi (f : ∀ p, F p → ℝ) :
    (𝔼 x : ∀ p, F p, ∏ p, f p (x p)) = ∏ p, 𝔼 y, f p y := by
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_pi, Nat.cast_prod,
    prod_div_distrib, Fintype.prod_sum f]

def excluded {V : Type} (b : I → V) : ℕ := Nat.card (Set.range b)

lemma excluded_le {V : Type} (b : I → V) : excluded b ≤ Fintype.card I := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective

omit [Fintype I] in
lemma excluded_le_space (b : I → G) : excluded b ≤ Nat.card G :=
  Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun x => x ∈ Set.range b))

lemma excluded_eq {V : Type} {b : I → V} (h : Function.Injective b) :
    excluded b = Fintype.card I := by
  rw [excluded, Nat.card_range_of_injective h, Nat.card_eq_fintype_card]

lemma avoid_mean [AddCommGroup G] (b : I → G) :
    (𝔼 x : G, hit (∀ i, x + b i ≠ 0)) = 1 - (excluded b : ℝ) / Nat.card G := by
  let s := univ.image b
  have he (x : G) : hit (∀ i, x + b i ≠ 0) = 1 - hit (-x ∈ s) := by
    by_cases hx : -x ∈ s
    · obtain ⟨i,_,hi⟩ := mem_image.mp hx
      rw [hit_yes hx, sub_self, hit_no (fun h => h i (by rw [hi,add_neg_cancel]))]
    rw [hit_no hx, sub_zero]
    apply hit_yes
    exact fun i hi => hx (mem_image.mpr ⟨i,mem_univ i,eq_neg_of_add_eq_zero_right hi⟩)
  have hc : s.card = excluded b := by
    have hr : (s : Set G) = Set.range b := by simp [s]
    rw [excluded, ← hr]
    simp
  simp only [he, expect_sub_distrib, Fintype.expect_const]
  rw [Fintype.expect_equiv (Equiv.neg G) (fun i => hit (-i ∈ s)) (fun x => hit (x ∈ s))
      (fun _ => rfl), mean_hit, hc, Nat.card_eq_fintype_card]

lemma acceptance [AddCommGroup G] [∀ p, AddCommGroup (F p)] (S : Finset G)
    (red : ∀ p, G →+ F p) (onto : Function.Surjective (fun x p => red p x))
    (mem : ∀ x, x ∈ S ↔ ∀ p, red p x ≠ 0) (b : I → G) :
    (𝔼 x, hit (accepts S x b)) =
      ∏ p, (1 - (excluded (fun i => red p (b i)) : ℝ) / Nat.card (F p)) := by
  let proj := AddMonoidHom.pi red
  let f := fun p (y : F p) => hit (∀ i, y + red p (b i) ≠ 0)
  have h (x : G) : hit (accepts S x b) = ∏ p, f p (proj x p) := by
    unfold f
    rw [← hit_all]
    congr 1
    simp only [accepts, mem, map_add, proj, AddMonoidHom.pi_apply]
    exact propext forall_comm
  simp only [h]
  rw [mean_add_image proj onto (fun y => ∏ p, f p (y p)), mean_pi]
  exact prod_congr rfl fun p _ => avoid_mean _

end Count

variable {G H : Type} [AddCommGroup G] [CommGroup H]

structure Frame (A : Finset (Ideal O)) (S : Finset G) (q : Expo →* H) (u : H → G)
    (z : O) where
  prime : ∀ I ∈ A, Prime I
  small : ∀ I ∈ A, I.absNorm = 2 → z ∈ I
  red : ∀ I : Ideal O, G →+ (O ⧸ I)
  onto : Function.Surjective (fun x => fun I : ↥A => red I.1 x)
  mem : ∀ x, x ∈ S ↔ ∀ I ∈ A, red I x ≠ 0
  label : ∀ I : Ideal O, H →* (O ⧸ I)ˣ
  acts : ∀ I ∈ A, ∀ h, red I (u h) = Ideal.Quotient.mk I z * (label I h : O ⧸ I)
  agrees : ∀ I ∈ A, ∀ b, label I (q b) = residueUnit I b
  full : Function.Surjective q

variable {A : Finset (Ideal O)} {S : Finset G} {q : Expo →* H} {u : H → G}
  {z : O} (d : Frame A S q u z)

def prob {J V : Type} (b : J → V) : ℝ := 1 - (excluded b : ℝ) / Nat.card V

lemma quotient_norm (I : Ideal O) : Nat.card (O ⧸ I) = I.absNorm := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

include d in
lemma Frame.prob_nonneg {J : Type} {I : Ideal O} (hI : I ∈ A) (b : J → O ⧸ I) :
    0 ≤ prob b := by
  have hn : (0 : ℝ) < Nat.card (O ⧸ I) := by
    rw [quotient_norm]
    exact_mod_cast (by have := prime_absNorm_ge_two (Ideal.isPrime_of_prime (d.prime I hI)) (d.prime I hI).ne_zero; omega : 0 < I.absNorm)
  let _ := Ideal.finiteQuotientOfFreeOfNeBot I (d.prime I hI).ne_zero
  let _ := Fintype.ofFinite (O ⧸ I)
  have hc := excluded_le_space b
  exact sub_nonneg.mpr ((div_le_one hn).mpr (by exact_mod_cast hc))

lemma Frame.mean [Fintype G] {J : Type} [Fintype J] (b : J → G) :
    (𝔼 x, hit (accepts S x b)) =
      ∏ I ∈ A, prob (fun j => d.red I (b j)) := by
  let _ : ∀ I : ↥A, Finite (O ⧸ I.1) :=
    fun I => Ideal.finiteQuotientOfFreeOfNeBot I.1 (d.prime _ I.2).ne_zero
  let _ : ∀ I : ↥A, Fintype (O ⧸ I.1) := fun I => Fintype.ofFinite _
  rw [← prod_coe_sort]
  exact acceptance (F := fun I : ↥A => O ⧸ I.1) S (fun I => d.red I.1) d.onto
    (fun x => (d.mem x).trans (by simp)) b

def density [Fintype G] (S : Finset G) : ℝ := (S.card : ℝ) / Fintype.card G

def cleanFactor (I : Ideal O) : ℝ := 1 - 1 / (I.absNorm : ℝ)

include d in
lemma Frame.density_eq [Fintype G] :
    density S = ∏ I ∈ A, cleanFactor I := by
  have h := d.mean (fun _ : Unit => (0:G))
  have he (x : G) : accepts S x (fun _ : Unit => (0:G)) ↔ x ∈ S := by simp [accepts]
  simp only [he, mean_hit] at h
  rw [density,h]
  refine prod_congr rfl fun I _ => ?_
  unfold prob cleanFactor
  rw [excluded_eq (fun a b _ => Subsingleton.elim a b), quotient_norm]
  simp

def squareCost : ℝ := 4 * ∑' n : ℕ, 1 / (n : ℝ)^2
def segment (u : H → G) (h : H) : Fin 2 → G := ![0, u h]
variable [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]

omit [DecidableEq H] in
lemma degree_mean (S : Finset G) (u : H → G) :
    Net.degree S u =
      (Fintype.card G:ℝ) * 𝔼 h, 𝔼 x, hit (accepts S x (segment u h)) := by
  have he (c : G × H) : c ∈ Net.edges S u ↔ accepts S c.1 (segment u c.2) := by
    simp [Net.mem_edges, accepts, segment, Fin.forall_fin_two]
  have hm := mean_hit (Net.edges S u)
  rw [mean_prod, expect_comm] at hm
  simp only [he] at hm
  rw [hm, Net.degree, Fintype.card_prod, Nat.cast_mul]
  field_simp

lemma lower_two {P e : ℝ} (hP : 3 ≤ P) (he : e ≤ 2) :
    (1 - 1 / P)^2 ≤ (1 - e/P) * Real.exp (3 * (1/P^2)) := by
  have hp : 0 < P := by linarith
  have h : 1/3 ≤ 1 - e/P := by field_simp; linarith
  have h' : 1 - 2/P ≤ 1 - e/P := by gcongr
  calc
    _ = 1 - 2/P + 1/P^2 := by ring
    _ ≤ (1 - e/P) + (1 - e/P)*(3*(1/P^2)) := by
      have h₁ := mul_le_mul_of_nonneg_right h (show 0 ≤ 3*(1/P^2) by positivity)
      exact add_le_add h' (by linarith only [h₁])
    _ = (1 - e/P)*(3*(1/P^2)+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)

omit [Fintype H] [DecidableEq G] [DecidableEq H] in
include d in
lemma Frame.two_points (h : H) :
    (density S)^2 / Real.exp (3 * squareCost) ≤ 𝔼 x, hit (accepts S x (segment u h)) := by
  rw [d.mean, d.density_eq, ← prod_pow, div_le_iff₀ (Real.exp_pos _)]
  have he : Real.exp (∑ I ∈ A, 3 * (1/(I.absNorm:ℝ)^2)) ≤
      Real.exp (3 * squareCost) := by
    rw [← mul_sum]
    exact Real.exp_monotone (mul_le_mul_of_nonneg_left (Sieve.prime_weight_inv_sq d.prime)
      (by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he
    (prod_nonneg fun _ hI => d.prob_nonneg hI _))
  rw [Real.exp_sum, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => sq_nonneg _) ?_
  intro I hI
  unfold cleanFactor prob
  rw [quotient_norm]
  by_cases h2 : I.absNorm = 2
  · have hz : d.red I (u h) = 0 := by
      rw [d.acts I hI,Ideal.Quotient.eq_zero_iff_mem.mpr (d.small I hI h2),zero_mul]
    have hconst : (fun k => d.red I (segment u h k)) = (fun _ : Fin 2 => 0) := by
      funext k
      fin_cases k
      · exact map_zero _
      exact hz
    rw [hconst,h2]
    have h1 : excluded (fun _ : Fin 2 => (0 : O ⧸ I)) = 1 := by
      simp [excluded, Set.range_const]
    rw [h1]
    norm_num
    linarith [Real.one_le_exp_iff.mpr (show (0:ℝ) ≤ 3 * (1/2^2) by norm_num)]
  have htwo := prime_absNorm_ge_two (Ideal.isPrime_of_prime (d.prime _ hI)) (d.prime _ hI).ne_zero
  apply lower_two (by exact_mod_cast (show 3 ≤ I.absNorm by omega))
  exact_mod_cast (show excluded (fun k => d.red I (segment u h k)) ≤ 2 by
    simpa using excluded_le (fun k => d.red I (segment u h k)))

include d in
omit [DecidableEq H] in
theorem Frame.degree_ge :
    (Real.exp (3 * squareCost))⁻¹ * Fintype.card G * (density S)^2 ≤ Net.degree S u := by
  rw [degree_mean]
  have hh := expect_le_expect (s := (univ : Finset H)) (fun h _ => d.two_points h)
  rw [Fintype.expect_const] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (Fintype.card G)))
  exact le_of_eq (by ring)

end Quartic3.Covers
end
end

section
/-!
Units mod `M` can be tested in one copy of each residue field over `M`,
even at ramified primes and without assuming `M` squarefree.
-/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Quartic3.Covers
open Fejer Quartic3.Field Orders
open Supply (modulus phiK idx)

variable {M : Level} {I : Ideal O}

lemma above_le (hM : 0 < M) (hI : I ∈ primesAbove M) : modulus M ≤ I :=
  ((mem_primesAbove hM).mp hI).2

lemma above_prime (hM : 0 < M) (hI : I ∈ primesAbove M) : Prime I := by
  have h₀ : I ≠ ⊥ := fun h => Supply.modulus_ne hM (le_bot_iff.mp (h ▸ above_le hM hI))
  exact Ideal.prime_of_isPrime h₀ ((mem_primesAbove hM).mp hI).1

def project (M : Level) (I : Ideal O) : Residue.Ring M →+ (O ⧸ I) :=
  if h : modulus M ≤ I then (Ideal.Quotient.factor h).toAddMonoidHom else 0

lemma project_eq (hM : 0 < M) (hI : I ∈ primesAbove M) (x : Residue.Ring M) :
    project M I x = Ideal.Quotient.factor (above_le hM hI) x := by
  rw [project, dite_eq_left (above_le hM hI)]
  rfl

lemma project_mk (hM : 0 < M) (hI : I ∈ primesAbove M) (x : O) :
    project M I (Ideal.Quotient.mk (modulus M) x) = Ideal.Quotient.mk I x := by
  rw [project_eq hM hI, Ideal.Quotient.factor_mk]

lemma project_onto (hM : 0 < M) :
    Function.Surjective (fun x => fun I : ↥(primesAbove M) => project M I.1 x) := by
  intro t
  obtain ⟨x,hx⟩ := prime_ideals_crt (primesAbove M)
    (fun I hi => ⟨Ideal.isPrime_of_prime (above_prime hM hi), (above_prime hM hi).ne_zero⟩) t
  refine ⟨Ideal.Quotient.mk (modulus M) x, ?_⟩
  funext I
  exact (project_mk hM I.2 x).trans (congrFun hx I)

theorem unit_iff (hM : 0 < M) (x : Residue.Ring M) :
    IsUnit x ↔ ∀ I ∈ primesAbove M, project M I x ≠ 0 := by
  constructor
  · intro h I hI
    let _ := Ideal.isPrime_of_prime (above_prime hM hI)
    rw [project_eq hM hI]
    exact (h.map _).ne_zero
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  intro hx
  have hc : IsCoprime (Ideal.span {a}) (modulus M) := by
    apply Ideal.coprime_of_no_prime_ge
    intro I ha hm hp
    have hi := (mem_primesAbove hM (I := I)).mpr
      ⟨hp,hm⟩
    exact hx I hi ((project_mk hM hi _).trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.span_singleton_le_iff_mem _).mp ha)))

  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Ideal.mem_span_singleton_sup] at hc
  obtain ⟨b,c,hc,he⟩ := hc
  have he' := congrArg (Ideal.Quotient.mk (modulus M)) he
  rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hc, add_zero, map_one] at he'
  exact isUnit_iff_exists_inv.mpr ⟨_, (mul_comm _ _).trans he'⟩

theorem units_card (M : Level) [Fintype (Residue.Ring M)] [DecidableEq (Residue.Ring M)] :
    (univ.filter (IsUnit : Residue.Ring M → Prop)).card = phiK M := by
  let e : (Residue.Ring M)ˣ ≃ {x : Residue.Ring M // IsUnit x} :=
    { toFun := fun u => ⟨u,u.isUnit⟩
      invFun := fun x => x.2.unit
      left_inv := fun _ => Units.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_congr e]
  rfl

theorem units_density (M : Level) [NeZero M] [Fintype (Residue.Ring M)]
    [DecidableEq (Residue.Ring M)] :
    density (univ.filter (IsUnit : Residue.Ring M → Prop)) =
      (phiK M : ℝ) / (idx M:ℝ) := by
  rw [density, units_card, ← Nat.card_eq_fintype_card, Residue.ring_card]

theorem phi_product {M : Level} (hM : 0 < M) :
    (phiK M : ℝ) / (idx M:ℝ) =
      ∏ I ∈ primesAbove M, (1 - 1 / (I.absNorm:ℝ)) := by
  let _ : NeZero M := ⟨hM.ne'⟩
  let _ := Residue.finite M
  let _ := Fintype.ofFinite (Residue.Ring M)
  let _ : ∀ I : ↥(primesAbove M), Finite (O ⧸ I.1) :=
    fun I => Ideal.finiteQuotientOfFreeOfNeBot I.1 (above_prime hM I.2).ne_zero
  let _ : ∀ I : ↥(primesAbove M), Fintype (O ⧸ I.1) := fun I => Fintype.ofFinite _
  let S := univ.filter (IsUnit : Residue.Ring M → Prop)
  have hmem (x : Residue.Ring M) :
      x ∈ S ↔ ∀ I : ↥(primesAbove M), project M I.1 x ≠ 0 := by
    simp [S,unit_iff hM]
  have h := acceptance (F := fun I : ↥(primesAbove M) => O ⧸ I.1) S
    (fun I => project M I.1) (project_onto hM) hmem (fun _ : Unit => 0)
  have he (x : Residue.Ring M) : accepts S x (fun _ : Unit => 0) ↔ x ∈ S := by simp [accepts]
  simp only [he, mean_hit] at h
  rw [← units_density M, density, h]
  rw [← prod_coe_sort (primesAbove M) (fun I => 1 - 1 / (I.absNorm:ℝ))]
  refine prod_congr rfl fun I _ => ?_
  rw [excluded_eq (fun a b _ => Subsingleton.elim a b), quotient_norm]
  simp

end Quartic3.Covers
end
end

section
/-!
Specialization to the finite labels and the quartic ring. The quotient of
the unit lattice only needs to act through the reduction modulo M.
-/

open Finset
open scoped Classical BigOperators
noncomputable section
namespace Quartic3.Covers
open Fejer Quartic3.Field Orders
open Supply (modulus level_pos)

variable {M : Level} {E : ℕ} (he : 2 ∣ E)
    (hM : ∀ a : Expo, residueUnit (modulus M) (a ^ E) = 1)

def downLabel (I : Ideal O) : Label E →* (O ⧸ I)ˣ :=
  if hi : modulus M ≤ I then
    (Units.map (Ideal.Quotient.factor hi).toMonoidHom).comp
      (labelUnit E he (modulus M) hM)
  else 1

lemma downLabel_apply {I : Ideal O} (hi : modulus M ≤ I) (a : Expo) :
    downLabel he hM I (labelMap E a) = residueUnit I a := by
  rw [downLabel, dite_eq_left hi, MonoidHom.comp_apply, labelUnit_apply]
  apply Units.ext
  exact Ideal.Quotient.factor_mk hi (unitMap a : O)

def displace (z : Quad) (h : Label E) : Residue.Ring M :=
  Residue.res M z * (labelUnit E he (modulus M) hM h : Residue.Ring M)

lemma displace_label (z : Quad) (a : Expo) :
    displace he hM z (labelMap E a) = Residue.res M (prod (unitVec a) z) := by
  rw [displace, labelUnit_apply, Residue.res_mul, mul_comm, residueUnit_val, ← unitVec_eval]
  rfl

lemma residue_flip (I : Ideal O) : (residueUnit I Fejer.flip : O ⧸ I) = -1 := by
  rw [residueUnit_val, ← unitVec_eval, unitVec_flip, map_neg, ofQuad_one, map_neg, map_one]

def ringFrame [NeZero M] [Fintype (Residue.Ring M)] [DecidableEq (Residue.Ring M)] (z : Quad) (hz : Admissible z) :
    Frame (primesAbove M) (univ.filter (IsUnit : Residue.Ring M → Prop))
      (labelMap E) (displace he hM z) (ofQuad z) where
  prime := fun _ hi => above_prime (level_pos _) hi

  small := fun _ hi h2 => even_mem (Ideal.isPrime_of_prime (above_prime (level_pos _) hi)) h2 z hz
  red := project M
  onto := project_onto (level_pos _)
  mem := fun x => by simp only [mem_filter, mem_univ, true_and, unit_iff (level_pos M) x]
  label := downLabel he hM
  acts := by
    intro I hi h
    rw [project_eq (level_pos M) hi, displace, map_mul, downLabel,
      dite_eq_left (above_le (level_pos M) hi)]
    rfl
  agrees := fun _ hi => downLabel_apply he hM (above_le (level_pos M) hi)
  full := labelMap_surjective E

/-- A uniform positive lower bound for the mass of admissible edges. -/
theorem uniform_cover {z : Quad} (hz : Admissible z) :
    ∃ s : ℝ, 0 < s ∧
      ∀ (M : Level) (E : ℕ) [NeZero M] [NeZero E] [Fintype (Residue.Ring M)]
        [DecidableEq (Residue.Ring M)] (he : 2 ∣ E)
        (hM : ∀ a : Expo, residueUnit (modulus M) (a ^ E) = 1),
      let S := univ.filter (IsUnit : Residue.Ring M → Prop)
      let u := fun h => Residue.res M z * (labelUnit E he (modulus M) hM h : Residue.Ring M)
      let ρ := density S
      let n := (Fintype.card (Residue.Ring M) : ℝ)
      s * n * ρ^2 ≤ Net.degree S u := by
  refine ⟨(Real.exp (3 * squareCost))⁻¹, by positivity, ?_⟩
  intro M E _ _ _ _ he hM
  exact (ringFrame he hM z hz).degree_ge

end Quartic3.Covers
end
end

end
