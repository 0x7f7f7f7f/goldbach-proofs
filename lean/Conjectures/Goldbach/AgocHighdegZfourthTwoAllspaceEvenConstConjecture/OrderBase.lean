import Conjectures.Goldbach.AgocHighdegZfourthTwoAllspaceEvenConstConjecture.Levels

-- SPDX-License-Identifier: Apache-2.0
/- Adapted for a quartic field of signature (2,1) from UnitPrimes in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/


section

/-! Unit residue maps and the finite quotient of the exponent lattice. -/

noncomputable section
open scoped Classical

namespace Qrt2.Orders

open Qrt2.Field Qrt2.Fejer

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

end Qrt2.Orders

end
end

section

/-! Norm bounds for small-order units and finite ideal reduction. -/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Qrt2.Orders

open Qrt2.Field Qrt2.Fejer

theorem coords_ofTriple (x : Triple) : coords.symm (ofTriple x) = x :=
  coords.symm_apply_apply x


open NumberField CMGold
def turnDifference (n : ℕ) : O := (unitMap turn : O)^n - 1

lemma diff_eq (n : ℕ) : turnDifference n = Supply.displacement n turn := by
  rw [turnDifference,Supply.displacement,map_pow,Units.val_pow_eq_pow_val]

theorem turnDifference_ne_zero {n : ℕ} (hn : 0 < n) : turnDifference n ≠ 0 := by
  rw [diff_eq]
  exact Supply.turn_ne hn

theorem turn_bound (ψ : O →+* ℂ) : ‖ψ (unitMap turn : O)‖ ≤ 11 := by
  have hr : ‖ψ root‖ ≤ 2 := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by norm_num)
    rw [← norm_pow,← map_pow, root_fourth,map_ofNat]
    norm_num
  rw [← unitVec_eval,unitVec_turn,ofTriple_def]
  simp only [Int.cast_one,Int.cast_zero,zero_mul,one_mul,add_zero,map_add,map_one]
  refine (norm_add_le _ _).trans ?_
  rw [show ‖(1:ℂ)‖ = 1 by simp]
  linarith

theorem absNorm_turnDifference_le {n : ℕ} (hn : 0 < n) :
    (Ideal.span {turnDifference n}).absNorm ≤ 2 ^ (18 * n) := by
  have h (v : InfinitePlace K) :
      ‖emb (turnDifference n) v‖ ≤ (2:ℝ)^(4*n) := by
    let ψ : O →+* ℂ := v.embedding.comp (algebraMap O K)
    change ‖ψ (turnDifference n)‖ ≤ _
    rw [turnDifference,map_sub,map_one,map_pow]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,show ‖(1:ℂ)‖ = 1 by simp,pow_mul]
    have h₁ : (11:ℕ)^n+1 ≤ (2^4)^n :=
      Nat.succ_le_iff.mpr (Nat.pow_lt_pow_left (by decide) hn.ne')
    exact (add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (turn_bound ψ) n) 1).trans
      (by exact_mod_cast h₁)
  have he := nrm_upper_of_emb_le (by positivity) h
  rw [deg_eq,rank,← pow_mul] at he
  rw [Ideal.absNorm_span_singleton]
  exact (show (Algebra.norm ℤ (turnDifference n)).natAbs ≤ 2^(4*n*4) by
    exact_mod_cast (show (nrm (turnDifference n):ℝ) ≤ 2^(4*n*4) from he)).trans
      (Nat.pow_le_pow_right (by decide) (by omega))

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

end Qrt2.Orders

end
end
