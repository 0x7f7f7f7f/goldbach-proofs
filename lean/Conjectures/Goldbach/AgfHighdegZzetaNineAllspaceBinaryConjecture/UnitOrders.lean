import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.CubicLink
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.LocalWave
import Conjectures.Goldbach.AgfHighdegZzetaNineAllspaceBinaryConjecture.SievePrelim
import Conjectures.Goldbach.AntoCubicCosTwoPiNineAllspaceUniversalConjecture.OrderSummation

-- SPDX-License-Identifier: Apache-2.0
/- Adapted to the ninth cyclotomic ring from UnitPrimes and GraphTransfer in
dhw1225's cubic discriminant 81 proof (Goldbach-Proofs, 2e79e8c715).
Apache License, Version 2.0, https://www.apache.org/licenses/LICENSE-2.0 -/

section

/-! Unit residue maps and the finite quotient of the exponent lattice. -/

noncomputable section
open scoped Classical

namespace NineCM.Orders

open NineCM.Field NineCM.Fejer

export Cubic81.Orders (Label labelMap labelMap_expo labelMap_surjective label_card
  labelMap_eq_one_iff expo_decomp parity_pow_eq_one exponent exponent_pos exponent_even
  dvd_exponent exponent_log_linear exponent_log_quadratic mainModulus mainModulus_pos
  three_dvd_mainModulus)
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

end NineCM.Orders

end
end

section

/-! Norm bounds for small-order units and finite ideal reduction. -/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace NineCM.Orders

open NineCM.Field NineCM.Fejer

theorem coords_ofTriple (x : Triple) : coords.symm (ofTriple x) = x :=
  coords.symm_apply_apply x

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

end NineCM.Orders

end
end

section

/-! Prime ideals over rational primes in the degree-six field. -/

noncomputable section
open scoped Classical BigOperators

namespace NineCM.Orders

open NineCM.Field NineCM.Fejer
open NineCM.Supply (modulus modulus_ne)


theorem modulus_absNorm (m : ℕ) : (modulus m).absNorm = m ^ 6 := by
  rw [modulus, Ideal.absNorm_span_natCast,NumberField.RingOfIntegers.rank,rank]

theorem modulus_quotient_card (m : ℕ) : Nat.card (O ⧸ modulus m) = m ^ 6 :=
  (Ideal.absNorm_eq_natCard _).symm.trans (modulus_absNorm m)

def primesAbove (m : ℕ) : Finset (Ideal O) := idealPrimeFactors (modulus m)

theorem mem_primesAbove {m : ℕ} (hm : 0 < m) {I : Ideal O} :
    I ∈ primesAbove m ↔ I.IsPrime ∧ (m : O) ∈ I :=
  mem_primeDivisors (Nat.cast_ne_zero.mpr hm.ne')

theorem prime_absNorm_data {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥) :
    ∃ p f : ℕ, p.Prime ∧ (p : O) ∈ I ∧ 0 < f ∧ f ≤ 6 ∧ I.absNorm = p ^ f := by
  let _ := hI.isMaximal hI₀
  obtain ⟨p, f, hf, hpI, hp, heq⟩ := Ideal.exists_prime_and_absNorm_eq_pow I
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hpI)
  change I.absNorm ∣ (modulus p).absNorm at hdvd
  rw [heq, modulus_absNorm] at hdvd
  exact ⟨p, f, hp, hpI, hf, (Nat.pow_le_pow_iff_right hp.one_lt).mp
    (Nat.le_of_dvd (pow_pos hp.pos _) hdvd), heq⟩

theorem absNorm_primeAbove_pow {p : ℕ} (hp : p.Prime) {I : Ideal O} (hI : I ∈ primesAbove p) :
    ∃ f : ℕ, 0 < f ∧ f ≤ 6 ∧ I.absNorm = p ^ f := by
  obtain ⟨hi, hpi⟩ := (mem_primesAbove hp.pos).mp hI
  have hI₀ : I ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hpi
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hpi
  obtain ⟨q, f, hq, _, hf₀, hf₃, heq⟩ := prime_absNorm_data hi hI₀
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hpi)
  change I.absNorm ∣ (modulus p).absNorm at hdvd
  rw [heq, modulus_absNorm] at hdvd
  have hqp := (Nat.prime_dvd_prime_iff_eq hq hp).mp
    (hq.dvd_of_dvd_pow ((dvd_pow_self q hf₀.ne').trans hdvd))
  exact ⟨f, hf₀, hf₃, hqp ▸ heq⟩

theorem primesAbove_card_le_six {p : ℕ} (hp : p.Prime) : (primesAbove p).card ≤ 6 := by
  apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
  have hd : (∏ I ∈ primesAbove p, I) ∣ modulus p := by
    exact (Multiset.toFinset_prod_dvd_prod
      (UniqueFactorizationMonoid.normalizedFactors (modulus p))).trans
        (dvd_of_eq (Ideal.prod_normalizedFactors_eq_self (modulus_ne hp.pos)))
  have hn := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hd)
  rw [map_prod, modulus_absNorm] at hn
  rw [← Finset.prod_const]
  refine (Finset.prod_le_prod fun I hI => ?_).trans (Nat.le_of_dvd (pow_pos hp.pos _) hn)
  obtain ⟨f, hf, _, h⟩ := absNorm_primeAbove_pow hp hI
  simpa only [h, pow_one] using (Nat.pow_le_pow_right hp.pos hf)


theorem prime_absNorm_ge_three {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥) : 3 ≤ I.absNorm := by
  have h₂ := absNorm_ne_two I hI
  have h₂' := prime_absNorm_ge_two hI hI₀
  omega

/-- Pull the residue map back to the totally real cubic field. -/
abbrev below (I : Ideal O) := I.comap into
def up (I : Ideal O) : (Cubic81.Field.O ⧸ below I) →+* (O ⧸ I) :=
  Ideal.quotientMap I into le_rfl

lemma up_injective (I : Ideal O) : Function.Injective (up I) := Ideal.quotientMap_injective

theorem below_ne {I : Ideal O} (hI : I ≠ ⊥) : below I ≠ ⊥ := by
  have h : (I.absNorm : Cubic81.Field.O) ∈ below I := by
    rw [below,Ideal.mem_comap,map_natCast]
    exact Ideal.absNorm_mem I
  intro he
  rw [he,Ideal.mem_bot] at h
  exact Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI) h

theorem below_le {I : Ideal O} (hI : I ≠ ⊥) : (below I).absNorm ≤ I.absNorm := by
  let _ := Ideal.finiteQuotientOfFreeOfNeBot I hI
  rw [Ideal.absNorm_eq_natCard,Ideal.absNorm_eq_natCard]
  exact Nat.card_le_card_of_injective _ (up_injective I)

theorem below_prime {I : Ideal O} (hI : I.IsPrime) : (below I).IsPrime :=
  Ideal.comap_isPrime _ _

lemma below_degreeOne {I : Ideal O} (hp : I.absNorm.Prime) :
    (below I).absNorm = I.absNorm := by
  have hI : I.IsPrime := Ideal.isPrime_of_irreducible_absNorm (Nat.irreducible_iff_prime.mpr
    (Nat.prime_iff.mp hp))
  have hI₀ := Ideal.absNorm_eq_zero_iff.not.mp hp.ne_zero
  have hm : (I.absNorm : Cubic81.Field.O) ∈ below I := by
    rw [below,Ideal.mem_comap,map_natCast]
    exact Ideal.absNorm_mem I
  obtain ⟨f,hf,_,he⟩ := Cubic81.Orders.absNorm_primeAbove_pow hp
    ((Cubic81.Orders.mem_primesAbove hp.pos).mpr ⟨below_prime hI,hm⟩)
  exact le_antisymm (below_le hI₀) (he.symm ▸ Nat.le_self_pow hf.ne' _)

def upUnit (I : Ideal O) := Units.map (up I).toMonoidHom
lemma upUnit_injective (I : Ideal O) : Function.Injective (upUnit I) :=
  fun _ _ h => Units.ext (up_injective I (congrArg Units.val h))
lemma up_residue (I : Ideal O) (g : Expo) :
    upUnit I (Cubic81.Orders.residueUnit (below I) g) = residueUnit I g := rfl

lemma poweredOrder_below (E : ℕ) (I : Ideal O) :
    poweredOrder E I = Cubic81.Orders.poweredOrder E (below I) := by
  have hr (x : Expo) : upUnit I (Cubic81.Orders.poweredResidue E (below I) x) =
      poweredResidue E I x := by
    rw [poweredResidue_apply,Cubic81.Orders.poweredResidue_apply,up_residue]
  have h : (poweredResidue E I).range =
      (Cubic81.Orders.poweredResidue E (below I)).range.map (upUnit I) := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,⟨x,rfl⟩,hr x⟩
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,(hr x).symm⟩
  rw [poweredOrder,h,Subgroup.card_map_of_injective (upUnit_injective I)]
  rfl

theorem poweredOrder_mainModulus (R : ℕ) :
    poweredOrder (exponent R) (modulus (mainModulus R)) = 1 := by
  rw [poweredOrder_below,Cubic81.Orders.poweredOrder_eq_one_iff]
  intro u
  have hu := (Cubic81.Orders.poweredOrder_eq_one_iff _ _).mp
    (Cubic81.Orders.poweredOrder_mainModulus R) u
  have hl : Cubic81.Supply.modulus (mainModulus R) ≤ below (modulus (mainModulus R)) := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [below,Ideal.mem_comap,map_natCast]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact congrArg (Units.map (Ideal.Quotient.factor hl).toMonoidHom) hu

theorem small_mem_primesAbove_mainModulus {R : ℕ} {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥)
    (hP : I.absNorm ≤ R + 1) : I ∈ primesAbove (mainModulus R) := by
  have h := Cubic81.Orders.small_mem_primesAbove_mainModulus (below_prime hI)
    (below_ne hI₀) ((below_le hI₀).trans hP)
  have he := ((Cubic81.Orders.mem_primesAbove (mainModulus_pos R)).mp h).2
  rw [below,Ideal.mem_comap,map_natCast] at he
  exact (mem_primesAbove (mainModulus_pos R)).mpr ⟨hI,he⟩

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

end NineCM.Orders

end
end
