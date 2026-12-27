import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.Separation
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.FieldSupply
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.LocalWave
import Conjectures.Goldbach.AntoCubicOnesixnineAllspaceUniversalConjecture.SievePrelim

section

/-! Unit residue maps and the finite quotient of the exponent lattice. -/

noncomputable section
open scoped Classical

namespace Cubic169.Orders

open Cubic169.Field Cubic169.Fejer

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

end Cubic169.Orders

end
end

section

/-! Norm bounds for small-order units and finite ideal reduction. -/

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Cubic169.Orders

open Cubic169.Field Cubic169.Fejer

theorem coords_ofTriple (x : Triple) : coords.symm (ofTriple x) = x :=
  coords.symm_apply_apply x

def archEval {t : ℝ} (ht : Root t) (i : Fin 3) : O →+* ℝ where
  toFun x := realPlaces t i (coords.symm x)
  map_zero' := by simp
  map_one' := by
    rw [← ofTriple_one]
    simpa only [coords_ofTriple] using places_one t i
  map_add' := by simp
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := ofTriple_onto x
    obtain ⟨b, rfl⟩ := ofTriple_onto y
    rw [← ofTriple_mul]
    simpa only [coords_ofTriple] using places_mul ht.cubic i a b

theorem archEval_turn {t : ℝ} (ht : Root t) (i : Fin 3) :
    archEval ht i (turnU : O) = realPlaces t i (0, 1, 0) := by
  change realPlaces t i (coords.symm (ofTriple (0, 1, 0))) = _
  rw [coords_ofTriple]

theorem archEval_turn_bound {t : ℝ} (ht : Root t) (i : Fin 3) :
    |archEval ht i (turnU : O)| ≤ (2 : ℝ) ^ 5 := by
  have ha := ht.lo
  have hb := ht.hi
  have hsq : t ^ 2 ≤ 9 := by nlinarith
  rw [archEval_turn]
  fin_cases i <;> norm_num [realPlaces, ev, rotation, rotate, abs_le] <;> constructor <;>
    nlinarith [sq_nonneg t]

theorem archEval_norm {t : ℝ} (ht : Root t) (x : O) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ i : Fin 3, |archEval ht i x| := by
  obtain ⟨v, rfl⟩ := ofTriple_onto x
  rw [norm_eq, ← places_prod ht.cubic, Finset.abs_prod]
  simp only [archEval, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, coords_ofTriple]

def turnDifference (n : ℕ) : O := (turnU : O) ^ n - 1

theorem turnDifference_ne_zero {n : ℕ} (hn : 0 < n) : turnDifference n ≠ 0 := by
  obtain ⟨t, ht⟩ := root_exists
  intro h
  have he := congrArg (archEval ht 0) h
  simp only [turnDifference, map_sub, map_pow, map_one, map_zero, archEval_turn] at he
  have he' : t ^ n - 1 = 0 := by simpa [realPlaces, ev] using he
  exact (one_lt_pow₀ (by linarith [ht.lo] : 1 < t) hn.ne').ne' (sub_eq_zero.mp he')

theorem absNorm_turnDifference_le {n : ℕ} (hn : 0 < n) :
    (Ideal.span {turnDifference n}).absNorm ≤ 2 ^ (18 * n) := by
  obtain ⟨t, ht⟩ := root_exists
  rw [Ideal.absNorm_span_singleton]
  suffices h : |((Algebra.norm ℤ (turnDifference n) : ℤ) : ℝ)| ≤ (2 : ℝ) ^ (18 * n) by
    apply (Nat.cast_le (α := ℝ)).mp
    simpa only [Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow, Nat.cast_ofNat] using h
  rw [archEval_norm ht]
  have hi (i : Fin 3) : |archEval ht i (turnDifference n)| ≤ (2 : ℝ) ^ (6 * n) := by
    rw [turnDifference, map_sub, map_pow, map_one]
    calc
      _ ≤ |archEval ht i (turnU : O) ^ n| + 1 := by simpa only [abs_one] using
        (abs_sub (archEval ht i (turnU : O) ^ n) (1 : ℝ))
      _ ≤ (2 : ℝ) ^ (5 * n) + 1 := by
        rw [abs_pow, pow_mul]
        gcongr
        exact archEval_turn_bound ht i
      _ ≤ (2 : ℝ) ^ (5 * n + 1) := by
        rw [pow_succ]
        have hpow : 1 ≤ (2 : ℝ) ^ (5 * n) := one_le_pow₀ (by norm_num)
        linarith
      _ ≤ (2 : ℝ) ^ (6 * n) :=
        (pow_le_pow_iff_right₀ (by norm_num)).mpr (by omega)
  calc
    _ ≤ ∏ _i : Fin 3, (2 : ℝ) ^ (6 * n) :=
      prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hi i)
    _ = _ := by simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul]; congr 1; omega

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

end Cubic169.Orders

end
end

section

/-! Prime ideals over rational primes in the discriminant 169 field. -/

noncomputable section
open scoped Classical BigOperators

namespace Cubic169.Orders

open Cubic169.Field Cubic169.Fejer
open Cubic169.Supply (modulus modulus_ne)

theorem modulus_absNorm (m : ℕ) : (modulus m).absNorm = m ^ 3 := by
  rw [modulus, Ideal.absNorm_span_natCast, Module.finrank_eq_card_basis integral,
    Fintype.card_fin]

theorem modulus_quotient_card (m : ℕ) : Nat.card (O ⧸ modulus m) = m ^ 3 :=
  (Ideal.absNorm_eq_natCard _).symm.trans (modulus_absNorm m)

def primesAbove (m : ℕ) : Finset (Ideal O) := idealPrimeFactors (modulus m)

theorem mem_primesAbove {m : ℕ} (hm : 0 < m) {I : Ideal O} :
    I ∈ primesAbove m ↔ I.IsPrime ∧ (m : O) ∈ I :=
  mem_primeDivisors (Nat.cast_ne_zero.mpr hm.ne')

theorem prime_absNorm_data {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥) :
    ∃ p f : ℕ, p.Prime ∧ (p : O) ∈ I ∧ 0 < f ∧ f ≤ 3 ∧ I.absNorm = p ^ f := by
  let _ := hI.isMaximal hI₀
  obtain ⟨p, f, hf, hpI, hp, heq⟩ := Ideal.exists_prime_and_absNorm_eq_pow I
  have hdvd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hpI)
  change I.absNorm ∣ (modulus p).absNorm at hdvd
  rw [heq, modulus_absNorm] at hdvd
  exact ⟨p, f, hp, hpI, hf, (Nat.pow_le_pow_iff_right hp.one_lt).mp
    (Nat.le_of_dvd (pow_pos hp.pos _) hdvd), heq⟩

theorem absNorm_primeAbove_pow {p : ℕ} (hp : p.Prime) {I : Ideal O} (hI : I ∈ primesAbove p) :
    ∃ f : ℕ, 0 < f ∧ f ≤ 3 ∧ I.absNorm = p ^ f := by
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

theorem primesAbove_card_le_three {p : ℕ} (hp : p.Prime) : (primesAbove p).card ≤ 3 := by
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

theorem normalizedFactors_modulus_nodup {p : ℕ} (hp : p.Prime) (h₁₃ : p ≠ 13) :
    (UniqueFactorizationMonoid.normalizedFactors (modulus p)).Nodup := by
  let J : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hJ : J.map (algebraMap ℤ O) = modulus p := by
    simp [J, modulus, Ideal.map_span]
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hndvd : ¬ (p : ℤ) ∣ NumberField.discr K := by
    rw [discr, show (169 : ℤ) = ((169 : ℕ) : ℤ) from rfl, Int.natCast_dvd_natCast]
    intro h
    refine h₁₃ ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp ?_)
    exact hp.dvd_of_dvd_pow (show p ∣ 13 ^ 2 from h)
  have hur := (NumberField.not_dvd_discr_iff_forall_mem K O hprime).mp hndvd
  rw [Multiset.nodup_iff_count_le_one]
  intro I
  by_cases hI : I ∈ primesAbove p
  · obtain ⟨hIp, hIm⟩ := (mem_primesAbove hp.pos).mp hI
    let _ : I.IsPrime := hIp
    let _ : I.LiesOver J := (Ideal.liesOver_span_iff hIp.ne_top hprime).mpr (by simpa using hIm)
    let _ : Algebra.IsUnramifiedAt ℤ I := hur I hIp (by simpa using hIm)
    have hne : J.map (algebraMap ℤ O) ≠ ⊥ := by rw [hJ]; exact modulus_ne hp.pos
    have hc := Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count J I hne
    rw [hJ, Ideal.ramificationIdx_eq_one I ℤ] at hc
    exact hc.symm.le
  · have hc : I ∉ UniqueFactorizationMonoid.normalizedFactors (modulus p) :=
      fun h => hI (Multiset.mem_toFinset.mpr h)
    rw [Multiset.count_eq_zero.mpr hc]
    decide

theorem modulus_eq_prime_prod {p : ℕ} (hp : p.Prime) (h₁₃ : p ≠ 13) :
    modulus p = ∏ I ∈ primesAbove p, I := by
  change modulus p = ((UniqueFactorizationMonoid.normalizedFactors (modulus p)).toFinset).prod id
  rw [← Finset.prod_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr
    (normalizedFactors_modulus_nodup hp h₁₃), Ideal.prod_normalizedFactors_eq_self (modulus_ne hp.pos)]

theorem turnU_val : (turnU : O) = root := by
  change ofTriple (0, 1, 0) = root
  simp [ofTriple_def]

theorem growU_val : (growU : O) = root + 1 := by
  change ofTriple (1, 1, 0) = root + 1
  simp [ofTriple_def, add_comm]

theorem residueUnit_turn_val (I : Ideal O) :
    (residueUnit I turn : O ⧸ I) = Ideal.Quotient.mk I root := by
  rw [residueUnit_val, ← unitVec_eval, unitVec_turn]
  exact congrArg (Ideal.Quotient.mk I) turnU_val

theorem residueUnit_grow_val (I : Ideal O) :
    (residueUnit I grow : O ⧸ I) = Ideal.Quotient.mk I (root + 1) := by
  rw [residueUnit_val, ← unitVec_eval, unitVec_grow]
  exact congrArg (Ideal.Quotient.mk I) growU_val

theorem absNorm_ne_three {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥) : I.absNorm ≠ 3 := by
  intro hn
  obtain ⟨p, f, hp, hpI, hf, _, heq⟩ := prime_absNorm_data hI hI₀
  have hp₃ := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp
    (heq.symm.trans hn ▸ dvd_pow_self p hf.ne')
  subst p
  let _ : I.IsPrime := hI
  let R := O ⧸ I
  let u : Rˣ := residueUnit I turn
  have h3 : (3 : R) = 0 := by
    change (3 : O ⧸ I) = 0
    simpa only [map_ofNat] using (Ideal.Quotient.eq_zero_iff_mem.mpr hpI :
      Ideal.Quotient.mk I (3 : O) = 0)
  have h4 : (4 : R) = 1 := by
    rw [show (4 : R) = 3 + 1 by ring, h3, zero_add]
  have hpow : u ^ 2 = 1 := by
    have hc : Nat.card Rˣ = 2 := by rw [local_unit_card I hI hI₀, hn]
    exact hc ▸ pow_card_eq_one'
  have hpow' : (u : R) ^ 2 = 1 := by
    exact congrArg (fun v : Rˣ => (v : R)) hpow
  have heqp := congrArg (Ideal.Quotient.mk I) root_cube
  simp only [map_pow, map_add, map_mul, map_ofNat, map_one, ← residueUnit_turn_val I] at heqp
  change (u : R) ^ 3 = (u : R) ^ 2 + 4 * (u : R) + 1 at heqp
  rw [pow_succ _ 2, hpow', one_mul, h4, one_mul] at heqp
  have h2 : (2 : R) = 0 := by linear_combination -heqp
  have h1 : (1 : R) = 0 := by linear_combination h3 - h2
  exact one_ne_zero h1

theorem absNorm_ne_four {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥) : I.absNorm ≠ 4 := by
  intro hn
  obtain ⟨p, f, hp, hpI, hf, _, heq⟩ := prime_absNorm_data hI hI₀
  have hd : p ∣ 2 ^ 2 := by
    rw [show 2 ^ 2 = 4 by decide, ← hn, heq]
    exact dvd_pow_self p hf.ne'
  have hp₂ := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2)).mp
    (hp.dvd_of_dvd_pow hd)
  subst p
  let _ : I.IsPrime := hI
  let R := O ⧸ I
  let u : Rˣ := residueUnit I turn
  have h2 : (2 : R) = 0 := by
    change (2 : O ⧸ I) = 0
    simpa only [map_ofNat] using (Ideal.Quotient.eq_zero_iff_mem.mpr hpI :
      Ideal.Quotient.mk I (2 : O) = 0)
  have h4 : (4 : R) = 0 := by
    rw [show (4 : R) = 2 + 2 by ring, h2, add_zero]
  have hpow : u ^ 3 = 1 := by
    have hc : Nat.card Rˣ = 3 := by rw [local_unit_card I hI hI₀, hn]
    exact hc ▸ pow_card_eq_one'
  have hpow' : (u : R) ^ 3 = 1 := by
    exact congrArg (fun v : Rˣ => (v : R)) hpow
  have heqp := congrArg (Ideal.Quotient.mk I) root_cube
  simp only [map_pow, map_add, map_mul, map_ofNat, map_one, ← residueUnit_turn_val I] at heqp
  change (u : R) ^ 3 = (u : R) ^ 2 + 4 * (u : R) + 1 at heqp
  rw [hpow', h4, zero_mul, add_zero] at heqp
  have hz : (u : R) ^ 2 = 0 := by linear_combination -heqp
  exact (pow_ne_zero _ u.ne_zero) hz

theorem prime_absNorm_ge_five {I : Ideal O} (hI : I.IsPrime) (hI₀ : I ≠ ⊥) : 5 ≤ I.absNorm := by
  have h₂ := absNorm_ne_two I hI
  have h₃ := absNorm_ne_three hI hI₀
  have h₄ := absNorm_ne_four hI hI₀
  have h₂' := prime_absNorm_ge_two hI hI₀
  omega

end Cubic169.Orders

end
end

section

/-! The cyclic conjugation preserves the group generated by the two explicit units and `-1`. -/

noncomputable section
open scoped Classical BigOperators
open Finset

namespace Cubic169.Orders

open Cubic169.Field Cubic169.Fejer

def ringRotate : O →+* O where
  toFun x := ofTriple (rotate (coords.symm x))
  map_zero' := by
    simp only [map_zero]
    rw [show rotate 0 = 0 by decide, map_zero]
  map_one' := by
    rw [← ofTriple_one, coords_ofTriple]
    exact congrArg ofTriple (by decide : rotate one = one)
  map_add' := by simp [rotate_add]
  map_mul' x y := by
    obtain ⟨a, rfl⟩ := ofTriple_onto x
    obtain ⟨b, rfl⟩ := ofTriple_onto y
    simp only [← ofTriple_mul, coords_ofTriple, rotate_prod]

theorem ringRotate_apply_ofTriple (x : Triple) : ringRotate (ofTriple x) = ofTriple (rotate x) := by
  change ofTriple (rotate (coords.symm (ofTriple x))) = _
  rw [coords_ofTriple]

theorem ringRotate_cube (x : O) : ringRotate (ringRotate (ringRotate x)) = x := by
  obtain ⟨v, rfl⟩ := ofTriple_onto x
  rw [ringRotate_apply_ofTriple, ringRotate_apply_ofTriple, ringRotate_apply_ofTriple]
  apply congrArg ofTriple
  obtain ⟨a, b, c⟩ := v
  ext <;> simp only [rotate] <;> ring

theorem ringRotate_norm (x : O) :
    x * (ringRotate x * ringRotate (ringRotate x)) =
      (normForm (coords.symm x) : O) := by
  obtain ⟨v, rfl⟩ := ofTriple_onto x
  simp only [ringRotate_apply_ofTriple, coords_ofTriple, ← ofTriple_mul, norm_identity,
    ofTriple_def, Int.cast_zero, zero_mul, add_zero]

theorem rotate_growU :
    Units.map ringRotate.toMonoidHom growU = turnU * growU⁻¹ := by
  apply Units.ext
  change ringRotate (ofTriple (1, 1, 0)) = ofTriple (0, 1, 0) * ofTriple (2, 2, -1)
  rw [ringRotate_apply_ofTriple, ← ofTriple_mul]
  rfl

theorem rotate_turnU :
    Units.map ringRotate.toMonoidHom turnU = -1 * growU⁻¹ := by
  apply Units.ext
  change ringRotate (ofTriple (0, 1, 0)) = -1 * ofTriple (2, 2, -1)
  rw [ringRotate_apply_ofTriple, neg_one_mul, ← map_neg]
  rfl

theorem rotate_parityU (s : ZMod 2) :
    Units.map ringRotate.toMonoidHom (parityU s) = parityU s := by
  by_cases hs : s = 0 <;> simp [parityU, hs]

theorem rotate_preserves_units (u : Expo) :
    ∃ v : Expo, Units.map ringRotate.toMonoidHom (unitMap u) = unitMap v := by
  let a := u.toAdd.1
  let b := u.toAdd.2.1
  let s := u.toAdd.2.2
  let A := turn * grow⁻¹
  let B := Fejer.flip * grow⁻¹
  have hg : unitMap grow = growU := by simp [unitMap, grow, expo, parityU]
  have ht : unitMap turn = turnU := by simp [unitMap, turn, expo, parityU]
  have hf : unitMap Fejer.flip = -1 := by simp [unitMap, Fejer.flip, expo, parityU]
  have hp (r : ZMod 2) : unitMap (expo 0 0 r) = parityU r := by simp [unitMap, expo]
  refine ⟨A ^ a * B ^ b * expo 0 0 s, ?_⟩
  have hu : u = expo a b s := rfl
  nth_rw 1 [hu]
  rw [expo_decomp]
  simp only [A, B, map_mul, map_zpow, map_inv, hg, ht, hf, hp,
    rotate_growU, rotate_turnU, rotate_parityU]

def rotateIdeal (I : Ideal O) : Ideal O := Ideal.comap ringRotate I

theorem rotateIdeal_mem_primesAbove {p : ℕ} (hp : 0 < p) {I : Ideal O}
    (hI : I ∈ primesAbove p) : rotateIdeal I ∈ primesAbove p := by
  obtain ⟨hIp, hIm⟩ := (mem_primesAbove hp).mp hI
  let _ : I.IsPrime := hIp
  refine (mem_primesAbove hp).mpr ⟨Ideal.IsPrime.comap ringRotate, ?_⟩
  change ringRotate (p : O) ∈ I
  simpa only [map_natCast] using hIm

theorem rotateIdeal_poweredOrder_one {E : ℕ} {I : Ideal O} (hI : poweredOrder E I = 1) :
    poweredOrder E (rotateIdeal I) = 1 := by
  rw [poweredOrder_eq_one_iff] at hI ⊢
  intro u
  apply Units.ext
  change Ideal.Quotient.mk (rotateIdeal I) (unitMap (u ^ E) : O) =
    Ideal.Quotient.mk (rotateIdeal I) 1
  rw [Ideal.Quotient.eq]
  change ringRotate ((unitMap (u ^ E) : O) - 1) ∈ I
  obtain ⟨v, hv⟩ := rotate_preserves_units u
  have hv' := congrArg (fun w : Oˣ => (w : O)) hv
  change ringRotate (unitMap u : O) = (unitMap v : O) at hv'
  rw [map_sub, map_one, map_pow, Units.val_pow_eq_pow_val, map_pow, hv',
    ← Units.val_pow_eq_pow_val, ← map_pow, ← Ideal.Quotient.eq]
  exact congrArg (fun w : (O ⧸ I)ˣ => (w : O ⧸ I)) (hI v)

theorem primesAbove_same_orbit {p : ℕ} (hp : p.Prime) {I J : Ideal O}
    (hI : I ∈ primesAbove p) (hJ : J ∈ primesAbove p) :
    I = J ∨ I = rotateIdeal J ∨ I = rotateIdeal (rotateIdeal J) := by
  by_contra! hn
  let s : Finset (Ideal O) := {I, J, rotateIdeal J, rotateIdeal (rotateIdeal J)}
  have hs : ∀ P ∈ s, P ∈ primesAbove p := by
    intro P hP
    simp only [s, mem_insert, mem_singleton] at hP
    rcases hP with rfl | rfl | rfl | rfl
    · exact hI
    · exact hJ
    · exact rotateIdeal_mem_primesAbove hp.pos hJ
    · exact rotateIdeal_mem_primesAbove hp.pos (rotateIdeal_mem_primesAbove hp.pos hJ)
  have hs' : ∀ P ∈ s, P.IsPrime ∧ P ≠ ⊥ := by
    intro P hP
    obtain ⟨hP', hPm⟩ := (mem_primesAbove hp.pos).mp (hs P hP)
    refine ⟨hP', fun h => ?_⟩
    exact (Nat.cast_ne_zero.mpr hp.ne_zero : (p : O) ≠ 0) (by simpa only [h, Ideal.mem_bot] using hPm)
  let b : ∀ P : ↥s, O ⧸ P.1 := fun P => if P.1 = I then 0 else 1
  obtain ⟨x, hx⟩ := prime_ideals_crt s hs' b
  have h₀ : x ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hh := congrFun hx ⟨I, by simp [s]⟩
    simpa [b] using hh
  have h₁ (L : Ideal O) (hL : L ∈ s) (hLI : I ≠ L) :
      Ideal.Quotient.mk L x = 1 := by
    have hh := congrFun hx ⟨L, hL⟩
    simpa [b, Ne.symm hLI] using hh
  have h₁a : Ideal.Quotient.mk J x = 1 := h₁ J (by simp [s]) hn.1
  have h₁b : Ideal.Quotient.mk J (ringRotate x) = 1 := by
    rw [← (Ideal.Quotient.mk J).map_one, Ideal.Quotient.eq, ← ringRotate.map_one,
      ← ringRotate.map_sub]
    change x - 1 ∈ rotateIdeal J
    exact Ideal.Quotient.eq.mp (by simpa using h₁ (rotateIdeal J) (by simp [s]) hn.2.1)
  have h₁c : Ideal.Quotient.mk J (ringRotate (ringRotate x)) = 1 := by
    rw [← (Ideal.Quotient.mk J).map_one, Ideal.Quotient.eq, ← ringRotate.map_one,
      ← ringRotate.map_sub, ← ringRotate.map_one, ← ringRotate.map_sub]
    change x - 1 ∈ rotateIdeal (rotateIdeal J)
    exact Ideal.Quotient.eq.mp (by simpa using h₁ _ (by simp [s]) hn.2.2)
  let n := normForm (coords.symm x)
  have hprod : x * (ringRotate x * ringRotate (ringRotate x)) = (n : O) :=
    ringRotate_norm x
  have hnI : (n : O) ∈ I := hprod ▸ I.mul_mem_right _ h₀
  have hnJ : Ideal.Quotient.mk J (n : O) = 1 := by
    rw [← hprod, map_mul, map_mul, h₁a, h₁b, h₁c, one_mul, one_mul]
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨hIp, hi⟩ := (mem_primesAbove hp.pos).mp hI
  obtain ⟨hJp, hj⟩ := (mem_primesAbove hp.pos).mp hJ
  let _ : I.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff hIp.ne_top hp_int).mpr (by simpa using hi)
  let _ : J.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff hJp.ne_top hp_int).mpr (by simpa using hj)
  have hnJ₀ : (n : O) ∈ J := by
    change n ∈ I.under ℤ at hnI
    change n ∈ J.under ℤ
    rw [← J.over_def (Ideal.span {(p : ℤ)})]
    rwa [← I.over_def (Ideal.span {(p : ℤ)})] at hnI
  let _ : J.IsPrime := hJp
  exact one_ne_zero (hnJ.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hnJ₀))

theorem poweredOrder_one_all_primeAbove {p E : ℕ} (hp : p.Prime) {I : Ideal O}
    (hI : I ∈ primesAbove p) (hpow : poweredOrder E I = 1) :
    ∀ J ∈ primesAbove p, poweredOrder E J = 1 := by
  intro J hJ
  rcases primesAbove_same_orbit hp hJ hI with rfl | rfl | rfl
  · exact hpow
  · exact rotateIdeal_poweredOrder_one hpow
  · exact rotateIdeal_poweredOrder_one (rotateIdeal_poweredOrder_one hpow)

end Cubic169.Orders

end
end

section

/-!
The three-generator seven-step walk, with the second and third occurrences
of a generator using the same label up to a prescribed multiplier.
-/

open Finset
open scoped Classical BigOperators
noncomputable section
namespace Cubic169.Covers

open Fejer

variable {G H : Type} [AddCommGroup G] [CommGroup H]

abbrev Draw (H : Type) := Fin 3 → H

def allow (q : Expo →* H) (f : Fin 7 → H) : Prop :=
  ∃ u v w : H,
    f = ![u, v, q turn * u, w, q (Fejer.flip * grow) * u, q Fejer.flip * v, q Fejer.flip * w]

def axis : Fin 7 → Fin 3 := ![0,1,0,2,0,1,2]

def twist (q : Expo →* H) : Fin 7 → H :=
  ![1,1,q turn,1,q (Fejer.flip * grow),q Fejer.flip,q Fejer.flip]

def index (q : Expo →* H) (a : Draw H) (j : Fin 7) : H := twist q j * a (axis j)

lemma index_allow (q : Expo →* H) (a : Draw H) : allow q (index q a) := by
  refine ⟨a 0, a 1, a 2, ?_⟩
  funext j
  fin_cases j <;> simp [index, twist, axis]

/-- A walk started at zero. For the cubic unit lattice, the step indexed by
`grow` is the sum of the unit step and the step indexed by `turn`. -/
def offset (q : Expo →* H) (u : H → G) (a : Draw H) : Fin 7 → G :=
  ![0, u (a 0), u (a 0) + u (a 1), u (q grow * a 0) + u (a 1),
    u (q grow * a 0) + u (a 1) + u (a 2), u (a 1) + u (a 2), u (a 2)]

structure Step (q : Expo →* H) (u : H → G) : Prop where
  grow_add : ∀ h, u (q grow * h) = u h + u (q turn * h)
  flip_neg : ∀ h, u (q Fejer.flip * h) = -u h

def path (q : Expo →* H) (u : H → G) (c : G × Draw H) (j : Fin 7) : G × H :=
  (c.1 + offset q u c.2 j, index q c.2 j)

lemma Step.move {q : Expo →* H} {u : H → G} (h : Step q u)
    (c : G × Draw H) (j : Fin 7) :
    (path q u c j).1 + u (path q u c j).2 = (path q u c (j+1)).1 := by
  fin_cases j <;>
    norm_num [path, offset, index, axis, twist, map_mul, mul_assoc, h.flip_neg, h.grow_add] <;>
    abel

end Cubic169.Covers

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
namespace Cubic169.Covers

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

lemma mean_reshuffle {I : Type*} [Fintype I] [DecidableEq I] [Nonempty A]
    (i : I) (f : (I → A) → ℝ) :
    (𝔼 a, f a) = 𝔼 h, 𝔼 b, f (Function.update b i h) := by
  let T : A × (I → A) → A × (I → A) := fun y => (y.2 i, Function.update y.2 i y.1)
  have hT : Function.Involutive T := by
    rintro ⟨h,b⟩
    simp [T]
  calc
    _ = 𝔼 y : A × (I → A), f y.2 := by rw [mean_prod]; simp
    _ = 𝔼 y : A × (I → A), f (T y).2 :=
      (Fintype.expect_equiv hT.toPerm _ _ fun _ => rfl).symm
    _ = _ := mean_prod _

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

end Cubic169.Covers
end
end

section
/-!
Delete the walks through overused labelled edges. The two factors in the
second moment share precisely one label and the initial position of its edge.
No independence of the seven edges is used.
-/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Cubic169.Covers
open Fejer

variable {G H : Type} [AddCommGroup G] [CommGroup H]
  (S : Finset G) (q : Expo →* H) (u : H → G)

def accepts {I : Type} (x : G) (b : I → G) : Prop := ∀ i, x + b i ∈ S

def goodWalk (c : G × Draw H) : Prop := ∀ j, (path q u c j).1 ∈ S

def relative (j : Fin 7) (a : Draw H) (k : Fin 7) : G :=
  offset q u a k - offset q u a j

lemma goodWalk_at (x : G) (a : Draw H) (j : Fin 7) :
    goodWalk S q u (x,a) ↔ accepts S (x + offset q u a j) (relative q u j a) := by
  simp only [goodWalk, accepts, path, relative, add_assoc, add_sub_cancel]

variable [Fintype H]

def load (j : Fin 7) (x : G) (h : H) : ℝ :=
  𝔼 b : Draw H, hit (accepts S x (relative q u j (Function.update b (axis j) h)))

lemma load_nonneg (j : Fin 7) (x : G) (h : H) : 0 ≤ load S q u j x h :=
  expect_nonneg (fun _ _ => hit_nonneg _)

variable [Fintype G]

lemma center_mean (j : Fin 7) (F : G → Draw H → ℝ) :
    (𝔼 c : G × Draw H, hit (goodWalk S q u c) * F (path q u c j).1 c.2) =
    𝔼 a : Draw H, 𝔼 x : G, hit (accepts S x (relative q u j a)) * F x a := by
  rw [mean_prod, expect_comm]
  apply expect_congr rfl
  intro a _
  apply Fintype.expect_equiv (Equiv.addRight (offset q u a j))
  intro x
  rw [goodWalk_at S q u x a j]
  rfl

lemma condition_mean (j : Fin 7) (F : G → H → ℝ) :
    (𝔼 c : G × Draw H, hit (goodWalk S q u c) * F (path q u c j).1 (c.2 (axis j))) =
    𝔼 x, 𝔼 h, load S q u j x h * F x h := by
  rw [center_mean S q u j (fun x a => F x (a (axis j))), expect_comm]
  apply expect_congr rfl
  intro x _
  rw [mean_reshuffle (axis j)]
  simp only [Function.update_self, load, expect_mul]

def share (j : Fin 7) (ab : Draw H × Draw H) : Draw H :=
  Function.update ab.2 (axis j) (ab.1 (axis j))

def joint (j : Fin 7) (ab : Draw H × Draw H) (x : G) : Prop :=
  accepts S x (relative q u j ab.1) ∧ accepts S x (relative q u j (share j ab))

lemma load_moment (j : Fin 7) :
    (𝔼 c : G × Draw H,
      hit (goodWalk S q u c) * load S q u j (path q u c j).1 (c.2 (axis j))) =
    𝔼 ab : Draw H × Draw H, 𝔼 x : G, hit (joint S q u j ab x) := by
  rw [center_mean S q u j (fun x a => load S q u j x (a (axis j))), mean_prod]
  apply expect_congr rfl
  intro a _
  simp only [joint, share, hit_and, load, mul_expect]
  rw [expect_comm]

def kept (r : ℝ) (c : G × Draw H) : Prop :=
  goodWalk S q u c ∧ ∀ j, load S q u j (path q u c j).1 (c.2 (axis j)) ≤ r

omit [Fintype G] in
lemma loss_le (r : ℝ) (c : G × Draw H) :
    (hit (goodWalk S q u c) - hit (kept S q u r c)) * r ≤
      ∑ j, hit (goodWalk S q u c) * load S q u j (path q u c j).1 (c.2 (axis j)) := by
  by_cases hc : goodWalk S q u c
  · simp only [hit_yes hc, one_mul]
    by_cases hk : kept S q u r c
    · rw [hit_yes hk, sub_self, zero_mul]
      exact sum_nonneg (fun _ _ => load_nonneg ..)
    rw [hit_no hk, sub_zero, one_mul]
    obtain ⟨j,hj⟩ := not_forall.mp (fun h => hk ⟨hc,h⟩)
    exact (le_of_not_ge hj).trans (single_le_sum
      (f := fun j => load S q u j (path q u c j).1 (c.2 (axis j)))
      (fun _ _ => load_nonneg ..) (mem_univ j))
  have hk : ¬kept S q u r c := fun h => hc h.1
  simp [hit_no hc, hit_no hk]

lemma loss_mean_le {B : ℝ}
    (h : ∀ j, (𝔼 ab, 𝔼 x, hit (joint S q u j ab x)) ≤ B) (r : ℝ) :
    ((𝔼 c, hit (goodWalk S q u c)) - (𝔼 c, hit (kept S q u r c))) * r ≤ 7 * B := by
  rw [← expect_sub_distrib, expect_mul]
  refine (expect_le_expect (fun c _ => loss_le S q u r c)).trans ?_
  rw [expect_sum_comm]
  calc
    _ ≤ ∑ _ : Fin 7, B := sum_le_sum (fun j _ => (load_moment S q u j).le.trans (h j))
    _ = 7 * B := by simp

lemma edge_mean_le (e : G × H) (j : Fin 7) {r : ℝ} (hr : 0 ≤ r) :
    (𝔼 c, hit (kept S q u r c ∧ path q u c j = e)) ≤
      r / Fintype.card G / Fintype.card H := by
  let t := (twist q j)⁻¹ * e.2
  let F := fun x h => hit (x = e.1 ∧ h = t ∧ load S q u j x h ≤ r)
  have hF (x : G) (h : H) :
      load S q u j x h * F x h ≤ hit (x = e.1) * hit (h = t) * r := by
    by_cases hx : x = e.1 ∧ h = t ∧ load S q u j x h ≤ r
    · simp only [F, hit_yes hx, hit_yes hx.1, hit_yes hx.2.1, one_mul, mul_one]
      exact hx.2.2
    rw [show F x h = 0 from hit_no hx, mul_zero]
    exact mul_nonneg (mul_nonneg (hit_nonneg _) (hit_nonneg _)) hr
  calc
    _ ≤ 𝔼 c, hit (goodWalk S q u c) * F (path q u c j).1 (c.2 (axis j)) := by
      apply expect_le_expect
      intro c _
      unfold F
      rw [← hit_and]
      apply hit_mono
      rintro ⟨hc,he⟩
      refine ⟨hc.1, congrArg Prod.fst he, ?_, hc.2 j⟩
      have hi : twist q j * c.2 (axis j) = e.2 := congrArg Prod.snd he
      exact (eq_inv_mul_iff_mul_eq).mpr hi
    _ = 𝔼 x, 𝔼 h, load S q u j x h * F x h := condition_mean S q u j F
    _ ≤ 𝔼 x, 𝔼 h, hit (x = e.1) * hit (h = t) * r :=
      expect_le_expect (fun x _ => expect_le_expect (fun h _ => hF x h))
    _ = _ := by
      simp only [← expect_mul, ← mul_expect, mean_hit_eq_const, div_eq_mul_inv]
      ring

lemma kept_mean_ge {ρ K A B : ℝ} (hρ : 0 < ρ) (hK : 0 < K)
    (hk : 14 * B ≤ A * K)
    (h₁ : A * ρ ^ 7 ≤ 𝔼 c, hit (goodWalk S q u c))
    (h₂ : ∀ j, (𝔼 ab, 𝔼 x, hit (joint S q u j ab x)) ≤ B * ρ ^ 12) :
    A * ρ ^ 7 / 2 ≤ 𝔼 c, hit (kept S q u (K * ρ ^ 5) c) := by
  have hl := loss_mean_le S q u h₂ (K * ρ ^ 5)
  have h₃ := mul_le_mul_of_nonneg_right hk (pow_nonneg hρ.le 12)
  apply le_of_mul_le_mul_right _ (show 0 < K * ρ ^ 5 by positivity)
  linarith only [hl, h₃, mul_le_mul_of_nonneg_right h₁ (show 0 ≤ K * ρ ^ 5 by positivity)]

def perWalk (G H : Type) [Fintype G] [Fintype H] (r : ℝ) : ℝ :=
  (Fintype.card G : ℝ) / (7 * r * Fintype.card (G × Draw H))

def walks (r : ℝ) : Finset (G × Draw H) :=
  univ.filter (kept S q u r)

lemma sum_walks (r : ℝ) (F : G × Draw H → ℝ) :
    (∑ c ∈ walks S q u r, F c) =
    (Fintype.card (G × Draw H) : ℝ) * 𝔼 c, hit (kept S q u r c) * F c := by
  rw [← mean_sum, walks, sum_filter]
  exact sum_congr rfl fun _ _ => (hit_mul ..).symm

variable [DecidableEq G] [DecidableEq H]

lemma walk_budget (e : G × H) {r : ℝ} (hr : 0 < r) :
    (∑ c ∈ walks S q u r, ∑ j, if path q u c j = e then perWalk G H r else 0)
      ≤ (Fintype.card H : ℝ)⁻¹ := by
  rw [sum_comm]
  have hw : 0 ≤ perWalk G H r := by unfold perWalk; positivity
  calc
    _ ≤ ∑ _ : Fin 7, (Fintype.card H : ℝ)⁻¹ / 7 := by
      apply sum_le_sum
      intro j _
      rw [sum_walks]
      simp only [← hit_mul, ← mul_assoc, ← hit_and, ← expect_mul]
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (edge_mean_le S q u e j hr.le) hw)
        (Nat.cast_nonneg _)).trans (le_of_eq ?_)
      unfold perWalk
      field_simp
    _ = _ := by norm_num; ring

def thinPacking (step : Step q u) (r : ℝ) (hr : 0 < r) :
    Net.Packing S u (allow q) (G × Draw H) where
  C := walks S q u r
  path := path q u
  wt := fun _ => perWalk G H r
  mem := fun _ hc => (mem_filter.mp hc).2.1
  move := fun c _ j => step.move c j
  labels := fun c _ => index_allow q c.2
  pos := fun _ _ => by unfold perWalk; positivity
  budget := fun e _ => walk_budget S q u e hr

omit [Fintype G] in
lemma mass_upper {Q : Type} (P : Net.Packing S u (allow q) Q) :
    7 * ∑ c ∈ P.C, P.wt c ≤ Net.degree S u := by
  have h := sum_le_sum P.budget
  rw [show (∑ _ ∈ Net.edges S u, (Fintype.card H : ℝ)⁻¹) = Net.degree S u by
    simp [Net.degree, div_eq_mul_inv]] at h
  refine le_trans (le_of_eq ?_) h
  rw [mul_sum, sum_comm (s := Net.edges S u)]
  apply sum_congr rfl
  intro c hc
  rw [sum_comm]
  have hm (j : Fin 7) : P.path c j ∈ Net.edges S u :=
    Net.mem_edges.mpr ⟨P.mem c hc j, by rw [P.move c hc j]; exact P.mem c hc _⟩
  simp [hm]

theorem packing_of_counts (step : Step q u) {ρ K A B : ℝ} (hρ : 0 < ρ) (hK : 0 < K)
    (hk : 14 * B ≤ A * K)
    (h₁ : A * ρ ^ 7 ≤ 𝔼 c, hit (goodWalk S q u c))
    (h₂ : ∀ j, (𝔼 ab, 𝔼 x, hit (joint S q u j ab x)) ≤ B * ρ ^ 12) :
    ∃ P : Net.Packing S u (allow q) (G × Draw H),
      A / (14 * K) * Fintype.card G * ρ ^ 2 ≤ ∑ c ∈ P.C, P.wt c := by
  let r := K * ρ ^ 5
  have hr : 0 < r := by unfold r; positivity
  refine ⟨thinPacking S q u step r hr, ?_⟩
  change _ ≤ ∑ _ ∈ walks S q u r, perWalk G H r
  rw [sum_walks, ← expect_mul]
  have hw : 0 ≤ perWalk G H r := by unfold perWalk; positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (kept_mean_ge S q u hρ hK hk h₁ h₂) hw) (Nat.cast_nonneg _))
  unfold perWalk r
  field_simp
  ring

end Cubic169.Covers
end
end

section
/-!
Uniform pushforwards, explicit coefficients, and the linear forms for two
seven-step walks tied on a single labelled edge.
-/

open Finset
open scoped Classical BigOperators
noncomputable section
namespace Cubic169.Covers
open Fejer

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

lemma mean_mul_image [Group A] [Group B] [Fintype B] (f : A →* B)
    (hf : Function.Surjective f) (g : B → ℝ) :
    (𝔼 a, g (f a)) = 𝔼 b, g b := by
  have h (b : B) : (𝔼 a, g (b * f a)) = 𝔼 a, g (f a) := by
    obtain ⟨x,rfl⟩ := hf b
    exact Fintype.expect_equiv (Equiv.mulLeft x) _ _ fun a => by simp
  have k (a : A) : (𝔼 b, g (b * f a)) = 𝔼 b, g b :=
    Fintype.expect_equiv (Equiv.mulRight (f a)) _ _ fun _ => rfl
  calc
    _ = 𝔼 b, 𝔼 a, g (b * f a) := by simp only [h, Fintype.expect_const]
    _ = _ := by rw [expect_comm]; simp only [k, Fintype.expect_const]

lemma mean_fibre [Group A] [Group B] (f : A →* B) (p : A → Prop)
    (hp : ∀ a b, p a → p b → f a = f b) :
    (𝔼 a, hit (p a)) ≤ 1 / (Nat.card f.range : ℝ) := by
  by_cases h : ∃ x, p x
  · obtain ⟨x,hx⟩ := h
    let _ : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
    let _ : Fintype f.range := Fintype.ofFinite _
    refine le_trans (b := 𝔼 a, hit (f.rangeRestrict a = f.rangeRestrict x))
      (expect_le_expect fun a _ => hit_mono fun ha => Subtype.ext (hp a x ha hx)) ?_
    rw [mean_mul_image f.rangeRestrict f.rangeRestrict_surjective
      (fun b => hit (b = f.rangeRestrict x)), mean_hit_eq_const, Nat.card_eq_fintype_card,
      one_div]
  have he : ∀ a, hit (p a) = 0 := fun a => hit_no fun ha => h ⟨a,ha⟩
  simp only [he, Fintype.expect_const]
  positivity

end Hom

/-- Codes `0,1,2` represent `0,1,1+t` in each coordinate. -/
def row : Fin 7 → Fin 3 → Fin 3 :=
  ![![0,0,0], ![1,0,0], ![1,1,0], ![2,1,0], ![2,1,1], ![0,1,1], ![0,0,1]]

lemma row_sep : ∀ k l : Fin 7, k ≠ l → ∃ i, row k i ≠ row l i := by decide

abbrev Other (j : Fin 7) := {k : Fin 7 // k ≠ j ∧ k ≠ j+1}
abbrev Together (j : Fin 7) := Fin 7 ⊕ Other j

lemma row_project : ∀ j k : Fin 7, k ≠ j → k ≠ j+1 →
    ∃ i, i ≠ axis j ∧ row k i ≠ row j i := by decide

lemma card_together (j : Fin 7) : Fintype.card (Together j) = 12 := by
  rw [Fintype.card_sum, Fintype.card_fin]
  fin_cases j <;> decide

def both {G : Type} (j : Fin 7) (a b : Fin 7 → G) : Together j → G
  | .inl k => a k
  | .inr k => b k.val

section Combined
variable {G H : Type} [AddCommGroup G] [CommGroup H]
    (q : Expo →* H) (u : H → G)

def layout (j : Fin 7) (ab : Draw H × Draw H) :=
  both j (relative q u j ab.1) (relative q u j (share j ab))

lemma joint_layout (S : Finset G) (step : Step q u) (j : Fin 7) (ab : Draw H × Draw H)
    (x : G) :
    joint S q u j ab x ↔ accepts S x (layout q u j ab) := by
  constructor
  · rintro ⟨h₁,h₂⟩ (k|k)
    · exact h₁ k
    · exact h₂ k
  · intro h
    refine ⟨fun k => h (.inl k), ?_⟩
    intro k
    by_cases hk : k = j
    · subst k
      simpa [layout,both,relative] using h (.inl j)
    by_cases hk' : k = j+1
    · subst k
      have hk (a : Draw H) : relative q u j a (j+1) = u (index q a j) := by
        have hl := step.move (0,a) j
        simp only [path, zero_add] at hl
        rw [relative, ← hl, add_sub_cancel_left]
      rw [hk]
      have hl := h (.inl (j+1))
      rw [layout, both, hk] at hl
      simpa only [index, share, Function.update_self] using hl
    exact h (.inr ⟨k,hk,hk'⟩)

end Combined

section Coefficients
variable {H F : Type} [CommGroup H] [CommRing F] (g z : F) (r : H →* Fˣ)

def colour : Fin 3 → F := ![0,1,g]

lemma colour_inj (h₀ : g ≠ 0) (h₁ : g ≠ 1) [Nontrivial F] :
    Function.Injective (colour g) := by
  intro i j he
  fin_cases i <;> fin_cases j <;>
    simp [colour,h₀,h₁,Ne.symm h₀,Ne.symm h₁] at he ⊢

def line (a : Draw H) (k : Fin 7) : F :=
  ∑ i, colour g (row k i) * (z * (r (a i) : F))

def diff (j : Fin 7) (a : Draw H) (k : Fin 7) : F :=
  line g z r a k - line g z r a j

def pair (j : Fin 7) (ab : Draw H × Draw H) :=
  both j (diff g z r j ab.1) (diff g z r j (share j ab))

lemma line_change (a : Draw H) (i : Fin 3) (h h' : H) (k : Fin 7) :
    line g z r (Function.update a i h) k - line g z r (Function.update a i h') k =
      colour g (row k i) * (z * ((r h : F) - (r h' : F))) := by
  rw [line, line, ← sum_sub_distrib, sum_eq_single i]
  · simp only [Function.update_self]
    ring
  · intro b _ hb
    simp [Function.update_of_ne hb]
  · simp

lemma line_sep [IsDomain F] (h₀ : g ≠ 0) (h₁ : g ≠ 1) (hz : z ≠ 0)
    (a : Draw H) {i : Fin 3} {k l : Fin 7} (hkl : row k i ≠ row l i) {h h' : H}
    (he : line g z r (Function.update a i h) k - line g z r (Function.update a i h) l =
      line g z r (Function.update a i h') k - line g z r (Function.update a i h') l) :
    r h = r h' := by
  have hp : line g z r (Function.update a i h) k - line g z r (Function.update a i h') k =
      line g z r (Function.update a i h) l - line g z r (Function.update a i h') l := by
    linear_combination he
  rw [line_change, line_change] at hp
  have hn := sub_ne_zero.mpr ((colour_inj g h₀ h₁).ne hkl)
  have hx : (colour g (row k i) - colour g (row l i)) *
      (z * ((r h : F) - (r h' : F))) = 0 := by rw [sub_mul, hp, sub_self]
  exact Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp hx).resolve_left hn)).resolve_left hz))

end Coefficients

section Collision
variable {H F : Type} [CommGroup H] [Fintype H] [CommRing F] [IsDomain F]
    {g z : F} (h₀ : g ≠ 0) (h₁ : g ≠ 1) (hz : z ≠ 0) (r : H →* Fˣ)

lemma mean_share (j : Fin 7) (P : Draw H → ℝ) :
    (𝔼 ab : Draw H × Draw H, P (share j ab)) = 𝔼 a, P a := by
  rw [mean_prod, mean_reshuffle (axis j) (fun a => 𝔼 b : Draw H, P (share j (a,b)))]
  simp only [share, Function.update_self, Fintype.expect_const]
  exact (mean_reshuffle (axis j) P).symm

include h₀ h₁ hz

lemma one_collision (j : Fin 7) {k l : Fin 7} (hkl : k ≠ l) :
    (𝔼 a, hit (diff g z r j a k = diff g z r j a l)) ≤ 1 / (Nat.card r.range : ℝ) := by
  obtain ⟨i,hi⟩ := row_sep k l hkl
  rw [mean_reshuffle i, expect_comm]
  apply expect_le univ_nonempty
  intro a _
  apply mean_fibre r
  intro h h' hh hh'
  simp only [diff, sub_left_inj] at hh hh'
  apply line_sep g z r h₀ h₁ hz a hi
  rw [hh,hh', sub_self, sub_self]

lemma cross_collision (j k : Fin 7) (l : Other j) :
    (𝔼 ab, hit (pair g z r j ab (.inl k) = pair g z r j ab (.inr l))) ≤
      1 / (Nat.card r.range : ℝ) := by
  obtain ⟨i,hi,hij⟩ := row_project j l l.2.1 l.2.2
  rw [mean_prod]
  apply expect_le univ_nonempty
  intro a _
  rw [mean_reshuffle i, expect_comm]
  apply expect_le univ_nonempty
  intro b _
  apply mean_fibre r
  intro h h' hh hh'
  have hs (t : H) : share j (a, Function.update b i t) =
      Function.update (share j (a,b)) i t := by
    funext v
    by_cases hx : v = i
    · subst v
      simp [share, Function.update_of_ne hi]
    by_cases hy : v = axis j
    · subst v
      simp [share, Function.update_of_ne hi.symm]
    simp [share, Function.update_of_ne hx, Function.update_of_ne hy]
  simp only [pair, both, hs, diff] at hh hh'
  exact line_sep g z r h₀ h₁ hz _ hij (hh.symm.trans hh')

lemma two_collision (j : Fin 7) {k l : Together j} (hkl : k ≠ l) :
    (𝔼 ab, hit (pair g z r j ab k = pair g z r j ab l)) ≤ 1 / (Nat.card r.range : ℝ) := by
  rcases k with k|k <;> rcases l with l|l
  · rw [mean_prod]
    simp only [pair,both,Fintype.expect_const]
    exact one_collision h₀ h₁ hz r j (fun h => hkl (by rw [h]))
  · exact cross_collision h₀ h₁ hz r j k l
  · simpa only [eq_comm] using cross_collision h₀ h₁ hz r j l k
  · simp only [pair,both]
    rw [mean_share j (fun a => hit (diff g z r j a k = diff g z r j a l))]
    exact one_collision h₀ h₁ hz r j (fun h => hkl (congrArg Sum.inr (Subtype.ext h)))

theorem any_collision (j : Fin 7) :
    (𝔼 ab, hit (¬Function.Injective (pair g z r j ab))) ≤ 144 / (Nat.card r.range : ℝ) := by
  let P := fun (kl : Together j × Together j) ab =>
    kl.1 ≠ kl.2 ∧ pair g z r j ab kl.1 = pair g z r j ab kl.2
  calc
    _ ≤ 𝔼 ab, hit (∃ kl, P kl ab) := by
      refine expect_le_expect fun ab _ => hit_mono ?_
      intro h
      by_contra hn
      exact h (fun a b he => by_contra fun hab => hn ⟨(a,b),hab,he⟩)
    _ ≤ ∑ kl, 𝔼 ab, hit (P kl ab) := mean_hit_any P
    _ ≤ ∑ _ : Together j × Together j, 1 / (Nat.card r.range : ℝ) := by
      refine sum_le_sum fun kl _ => ?_
      by_cases hk : kl.1 = kl.2
      · simp only [P,hk,ne_eq, not_true_eq_false, false_and, hit_no not_false,
          Fintype.expect_const]
        positivity
      exact (expect_le_expect fun i _ => hit_mono (fun h : P kl i => h.2)).trans
        (two_collision h₀ h₁ hz r j hk)
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_prod, card_together, nsmul_eq_mul]
      norm_num
      ring

end Collision
end Cubic169.Covers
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
namespace Cubic169.Covers
open Fejer Cubic169.Field Orders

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
  size : ∀ I ∈ A, 5 ≤ I.absNorm
  red : ∀ I : Ideal O, G →+ (O ⧸ I)
  onto : Function.Surjective (fun x => fun I : ↥A => red I.1 x)
  mem : ∀ x, x ∈ S ↔ ∀ I ∈ A, red I x ≠ 0
  label : ∀ I : Ideal O, H →* (O ⧸ I)ˣ
  acts : ∀ I ∈ A, ∀ h, red I (u h) = Ideal.Quotient.mk I z * (label I h : O ⧸ I)
  agrees : ∀ I ∈ A, ∀ b, label I (q b) = residueUnit I b
  full : Function.Surjective q
  step : Step q u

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
    exact_mod_cast (by have := d.size _ hI; omega : 0 < I.absNorm)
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

end Cubic169.Covers
end
end

section
/-!
A fixed positive fraction of label triples is suitable at every small
residue field simultaneously. Once this restriction is met, the local
loss relative to the seventh power of the density has summable logarithm.
-/

open Finset
open scoped Classical BigOperators
noncomputable section
namespace Cubic169.Covers
open Fejer Cubic169.Field Orders

section Match
variable {H L : Type} [CommGroup H] [Group L] [Fintype H] (r : H →* L)

def matched (f : H) (a : Draw H) : Prop := r (a 1) = r (f * a 0) ∧ r (a 2) = r (a 0)

lemma mean_eq_image (h : H) :
    (𝔼 x, hit (r x = r h)) = (Nat.card r.range : ℝ)⁻¹ := by
  let _ : Finite r.range := Finite.of_surjective _ r.rangeRestrict_surjective
  let _ : Fintype r.range := Fintype.ofFinite _
  have he (x : H) : r x = r h ↔ r.rangeRestrict x = r.rangeRestrict h :=
    ⟨fun a => Subtype.ext a, fun a => congrArg Subtype.val a⟩
  simp only [he]
  rw [mean_mul_image r.rangeRestrict r.rangeRestrict_surjective
    (fun y => hit (y = r.rangeRestrict h)), mean_hit_eq_const, Nat.card_eq_fintype_card]

lemma mean_matched (f : H) :
    (𝔼 a, hit (matched r f a)) = ((Nat.card r.range : ℝ)⁻¹)^2 := by
  rw [mean_reshuffle (1 : Fin 3), expect_comm]
  have he (a : Draw H) (h : H) :
      hit (matched r f (Function.update a 1 h)) =
        hit (r h = r (f * a 0)) * hit (r (a 2) = r (a 0)) := by
    simp [matched, hit_and]
  simp only [he, ← expect_mul, mean_eq_image, ← mul_expect]
  rw [mean_reshuffle (2 : Fin 3), expect_comm]
  simp [mean_eq_image, sq]

end Match

def squareCost : ℝ := 3 * ∑' n : ℕ, 1 / (n : ℝ)^2

def smallCount : ℕ := ⌈196 * squareCost⌉₊

def initialCost : ℝ := ((14:ℝ) ^ smallCount)⁻¹ ^ 2

def singleCost : ℝ := initialCost / Real.exp (245 * squareCost)

lemma singleCost_pos : 0 < singleCost := by unfold singleCost initialCost; positivity

def small (A : Finset (Ideal O)) := A.filter (fun I => I.absNorm ≤ 14)

lemma small_card {A : Finset (Ideal O)} (hp : ∀ I ∈ A, Prime I) :
    (small A).card ≤ smallCount := by
  have h (I : Ideal O) (hI : I ∈ small A) :
      (1:ℝ) ≤ 196 * (1 / (I.absNorm : ℝ)^2) := by
    obtain ⟨ha,hb⟩ := mem_filter.mp hI
    have hh : (0:ℝ) < I.absNorm := by
      exact_mod_cast CMGold.absNorm_pos (hp _ ha).ne_zero
    have hl : (I.absNorm:ℝ) ≤ 14 := by exact_mod_cast hb
    field_simp
    nlinarith
  apply (Nat.cast_le (α := ℝ)).mp
  refine le_trans ?_ (Nat.le_ceil _)
  have hsum := sum_le_sum h
  rw [sum_const, nsmul_eq_mul, mul_one, ← mul_sum] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_left
    (Sieve.prime_weight_inv_sq (fun I hI => hp I (mem_filter.mp hI).1)) (by norm_num))

lemma quadratic_loss {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (n : ℕ) :
    (1 - t)^n ≤ 1 - n*t + (n:ℝ)^2*t^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr ht')).trans ?_
    push_cast
    linarith only [show 0 ≤ (n:ℝ)^2 * t^3 by positivity,
      show 0 ≤ (n:ℝ) * t^2 by positivity, sq_nonneg t]

lemma lower_factor {P d : ℝ} (hP : 5 ≤ P) (hd : d ≤ 7) (hs : P ≤ 14 → d ≤ 4) :
    (1 - 1 / P)^7 ≤ (1 - d/P) * Real.exp (245 * (1/P^2)) := by
  have hp : 0 < P := by linarith
  have hd' : 1/5 ≤ 1 - d/P := by
    field_simp
    by_cases h : P ≤ 14
    · linarith [hs h]
    linarith
  have h₁ := quadratic_loss (t := 1/P) (by positivity) ((div_le_one hp).mpr (by linarith)) 7
  norm_num only [Nat.cast_ofNat, show (7:ℝ)^2 = 49 by norm_num] at h₁
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp _) (by linarith : 0 ≤ 1 - d/P))
  have h₂ := mul_le_mul_of_nonneg_right hd' (show 0 ≤ 245 * (1 / P^2) by positivity)
  have h₃ := mul_le_mul_of_nonneg_right hd (show 0 ≤ 1/P by positivity)
  rw [div_pow,one_pow] at h₁
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

variable {G H : Type} [AddCommGroup G] [CommGroup H]
    {A : Finset (Ideal O)} {S : Finset G} {q : Expo →* H} {u : H → G}
    {z : O} (d : Frame A S q u z)

def Frame.smallMap : H →* (∀ I : ↥(small A), (O ⧸ I.1)ˣ) :=
  MonoidHom.pi (fun I => d.label I.1)

lemma Frame.small_card_le :
    Nat.card d.smallMap.range ≤ 14 ^ smallCount := by
  let _ : ∀ I : ↥(small A), Finite (O ⧸ I.1) :=
    fun I => Ideal.finiteQuotientOfFreeOfNeBot I.1 (d.prime I.1 (mem_filter.mp I.2).1).ne_zero
  calc
    _ ≤ Nat.card (∀ I : ↥(small A), (O ⧸ I.1)ˣ) :=
      Nat.card_le_card_of_injective _ d.smallMap.range.subtype_injective
    _ = ∏ I : ↥(small A), Nat.card (O ⧸ I.1)ˣ := Nat.card_pi
    _ ≤ ∏ _ : ↥(small A), 14 := by
      refine prod_le_prod fun I _ => ?_
      refine (Nat.card_le_card_of_injective Units.val Units.val_injective).trans ?_
      rw [quotient_norm]
      exact (mem_filter.mp I.2).2
    _ ≤ _ := by
      rw [prod_const, card_univ, Fintype.card_coe]
      exact Nat.pow_le_pow_right (by decide) (small_card d.prime)

lemma Frame.match_mean [Fintype H] :
    initialCost ≤ 𝔼 a, hit (matched d.smallMap (q Fejer.flip) a) := by
  rw [mean_matched, initialCost]
  let _ : Finite d.smallMap.range := Finite.of_surjective _ d.smallMap.rangeRestrict_surjective
  have hp : (0:ℝ) < Nat.card d.smallMap.range := by exact_mod_cast Nat.card_pos
  apply pow_le_pow_left₀ (by positivity)
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le hp (by exact_mod_cast d.small_card_le)

lemma Frame.four_points {a : Draw H} (ha : matched d.smallMap (q Fejer.flip) a)
    {I : Ideal O} (hI : I ∈ small A) :
    excluded (fun k => d.red I (offset q u a k)) ≤ 4 := by
  have hI' : I ∈ A := (mem_filter.mp hI).1
  have h₁ : d.label I (a 1) = d.label I (q Fejer.flip * a 0) :=
    congrFun ha.1 ⟨I,hI⟩
  have h₂ : d.label I (a 2) = d.label I (a 0) := congrFun ha.2 ⟨I,hI⟩
  have hv : d.red I (u (a 1)) = -d.red I (u (a 0)) := by
    rw [← map_neg, ← d.step.flip_neg, d.acts I hI', d.acts I hI', h₁]
  have hw : d.red I (u (a 2)) = d.red I (u (a 0)) := by
    rw [d.acts I hI', d.acts I hI', h₂]
  let T : Fin 4 → O ⧸ I := ![0, d.red I (u (a 0)), d.red I (u (q grow * a 0)) -
    d.red I (u (a 0)), d.red I (u (q grow * a 0))]
  let loc : Fin 7 → Fin 4 := ![0,1,0,2,3,0,1]
  have he (k : Fin 7) : d.red I (offset q u a k) = T (loc k) := by
    fin_cases k <;> simp [offset, loc, T, map_add, hv, hw, sub_eq_add_neg]
  have hs : Set.range (fun k => d.red I (offset q u a k)) ⊆ Set.range T := by
    rintro _ ⟨k,rfl⟩
    exact ⟨loc k, (he k).symm⟩
  have ht : excluded T ≤ 4 := by simpa using excluded_le T
  rw [excluded,Nat.card_coe_set_eq] at ht ⊢
  exact (Set.ncard_le_ncard hs).trans ht

include d

lemma Frame.clean_pos {I : Ideal O} (hI : I ∈ A) : 0 < cleanFactor I := by
  have hn : 5 ≤ (I.absNorm:ℝ) := by exact_mod_cast d.size I hI
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < I.absNorm)).mpr (by linarith))

lemma Frame.density_pos [Fintype G] : 0 < density S := by
  rw [d.density_eq]
  exact prod_pos fun _ hI => d.clean_pos hI

lemma Frame.matched_lower [Fintype G] {a : Draw H}
    (ha : matched d.smallMap (q Fejer.flip) a) :
    (density S)^7 / Real.exp (245 * squareCost) ≤
      𝔼 x, hit (accepts S x (offset q u a)) := by
  rw [d.mean, d.density_eq, ← prod_pow, div_le_iff₀ (Real.exp_pos _)]
  have he : Real.exp (∑ I ∈ A, 245 * (1/(I.absNorm:ℝ)^2)) ≤
      Real.exp (245 * squareCost) := by
    rw [← mul_sum]
    exact Real.exp_monotone (mul_le_mul_of_nonneg_left (Sieve.prime_weight_inv_sq d.prime)
      (by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he
    (prod_nonneg fun _ hI => d.prob_nonneg hI _))
  rw [Real.exp_sum, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ hI => pow_nonneg (d.clean_pos hI).le _) ?_
  intro I hI
  unfold cleanFactor prob
  rw [quotient_norm]
  apply lower_factor (by exact_mod_cast d.size I hI)
  · exact_mod_cast (show excluded (fun k => d.red I (offset q u a k)) ≤ 7 by
      simpa using excluded_le (fun k => d.red I (offset q u a k)))
  intro h
  exact_mod_cast d.four_points ha (mem_filter.mpr ⟨hI,by exact_mod_cast h⟩)

theorem Frame.single [Fintype G] [Fintype H] :
    singleCost * (density S)^7 ≤ 𝔼 c, hit (goodWalk S q u c) := by
  rw [mean_prod, expect_comm]
  have hn : 0 ≤ (density S)^7 / Real.exp (245 * squareCost) :=
    div_nonneg (pow_nonneg d.density_pos.le _) (Real.exp_pos _).le
  calc
    _ = initialCost * ((density S)^7 / Real.exp (245 * squareCost)) := by
      unfold singleCost
      ring
    _ ≤ (𝔼 a, hit (matched d.smallMap (q Fejer.flip) a)) *
        ((density S)^7 / Real.exp (245 * squareCost)) :=
      mul_le_mul_of_nonneg_right d.match_mean hn
    _ ≤ _ := by
      rw [expect_mul]
      apply expect_le_expect
      intro a _
      by_cases ha : matched d.smallMap (q Fejer.flip) a
      · rw [hit_yes ha, one_mul]
        exact d.matched_lower ha
      rw [hit_no ha, zero_mul]
      exact expect_nonneg fun _ _ => hit_nonneg _

end Cubic169.Covers
end
end

section
/-!
Summable exceptional primes. If the period is smaller than the fourth
root of the norm, grouping by the exact order of the second generator
costs at most `18/k²` at order `k`.
-/

open Finset
open scoped Classical BigOperators
noncomputable section
namespace Cubic169.Covers
open Fejer Cubic169.Field Orders

def rare (A : Finset (Ideal O)) :=
  A.filter fun I => (residueOrder I : ℝ) < (I.absNorm : ℝ) ^ (1/4 : ℝ)

def period (I : Ideal O) := orderOf (residueUnit I turn)

lemma rare_fibre {A : Finset (Ideal O)} (hp : ∀ I ∈ A, Prime I) (k : ℕ) :
    (∑ I ∈ (rare A).filter (fun I => period I = k), 1 / (I.absNorm : ℝ)) ≤
      18 * (1 / (k:ℝ)^2) := by
  let s := (rare A).filter (fun I => period I = k)
  have h (I : Ideal O) (hI : I ∈ s) :
      I ∈ smallOrderPrimes k ∧ 1 / (I.absNorm : ℝ) ≤ 1 / (k:ℝ)^4 := by
    obtain ⟨hI,hk⟩ := mem_filter.mp hI
    obtain ⟨hA,hr⟩ := mem_filter.mp hI
    have h₀ := (hp I hA).ne_zero
    have hP := Ideal.isPrime_of_prime (hp I hA)
    let _ := Ideal.finiteQuotientOfFreeOfNeBot I h₀
    have hperiod : 0 < period I := orderOf_pos _
    refine ⟨mem_smallOrderPrimes hP h₀ hk.le, ?_⟩
    have hd : period I ≤ residueOrder I :=
      Nat.le_of_dvd (show 0 < residueOrder I from Nat.card_pos) (orderOf_residue_dvd I turn)
    rw [hk] at hperiod hd
    apply one_div_le_one_div_of_le (by positivity)
    calc
      _ ≤ ((I.absNorm:ℝ) ^ (1/4:ℝ))^4 :=
        pow_le_pow_left₀ (by positivity) ((show (k:ℝ) ≤ residueOrder I by
          exact_mod_cast hd).trans hr.le) _
      _ = (I.absNorm:ℝ) := by rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  have hs : s ⊆ smallOrderPrimes k := fun I hI => (h I hI).1
  have hc : (s.card:ℝ) ≤ 18 * (k:ℝ)^2 := by
    exact_mod_cast (card_le_card hs).trans (smallOrderPrimes_card k)
  calc
    _ ≤ ∑ _ ∈ s, 1 / (k:ℝ)^4 := sum_le_sum fun I hI => (h I hI).2
    _ = (s.card:ℝ) * (1 / (k:ℝ)^4) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ 18 * (k:ℝ)^2 * (1 / (k:ℝ)^4) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      by_cases hk : k = 0
      · simp [hk]
      field_simp

lemma rare_weight {A : Finset (Ideal O)} (hp : ∀ I ∈ A, Prime I) :
    (∑ I ∈ rare A, 1 / (I.absNorm : ℝ)) ≤ 18 * ∑' k : ℕ, 1 / (k:ℝ)^2 := by
  let T := (rare A).image period
  rw [← sum_fiberwise_of_maps_to (g := period) (t := T)
    (fun I hI => mem_image_of_mem _ hI)]
  refine (sum_le_sum (fun k _ => rare_fibre hp k)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).sum_le_tsum
      T (fun _ _ => by positivity)) (by norm_num)

def exceptional (A : Finset (Ideal O)) (z : O) := rare A ∪ primeDivisors z

def exceptionCost (z : O) : ℝ :=
  18 * (∑' k : ℕ, 1 / (k:ℝ)^2) + ((primeDivisors z).card : ℝ)

lemma exception_weight {A : Finset (Ideal O)} (hp : ∀ I ∈ A, Prime I) (z : O) :
    (∑ I ∈ exceptional A z, 1 / (I.absNorm : ℝ)) ≤ exceptionCost z := by
  have hx : (∑ I ∈ primeDivisors z, 1 / (I.absNorm : ℝ)) ≤ (primeDivisors z).card := by
    calc
      _ ≤ ∑ _ ∈ primeDivisors z, (1:ℝ) := by
        apply sum_le_sum
        intro I _
        by_cases hi : I.absNorm = 0
        · simp [hi]
        have hh : (1:ℝ) ≤ I.absNorm := by exact_mod_cast Nat.pos_of_ne_zero hi
        exact (div_le_one (by linarith : (0:ℝ) < I.absNorm)).mpr hh
      _ = _ := by simp
  have hu := sum_union_inter (s₁ := rare A) (s₂ := primeDivisors z)
    (f := fun I : Ideal O => 1 / (I.absNorm : ℝ))
  have h₀ : 0 ≤ ∑ I ∈ rare A ∩ primeDivisors z, 1 / (I.absNorm : ℝ) :=
    sum_nonneg fun _ _ => by positivity
  unfold exceptional exceptionCost
  linarith only [hu,h₀,hx,rare_weight hp]

lemma not_exceptional {A : Finset (Ideal O)} {I : Ideal O} {z : O} (hz : z ≠ 0)
    (hp : Prime I) (hA : I ∈ A) (he : I ∉ exceptional A z) :
    Ideal.Quotient.mk I z ≠ 0 ∧ (I.absNorm : ℝ) ^ (1/4:ℝ) ≤ residueOrder I := by
  have hr : I ∉ rare A := fun h => he (mem_union_left _ h)
  have hd : I ∉ primeDivisors z := fun h => he (mem_union_right _ h)
  refine ⟨fun h => hd ((mem_primeDivisors hz).mpr
    ⟨Ideal.isPrime_of_prime hp, Ideal.Quotient.eq_zero_iff_mem.mp h⟩), ?_⟩
  exact le_of_not_gt fun h => hr (mem_filter.mpr ⟨hA,h⟩)

end Cubic169.Covers
end
end

section
/-!
Uniform upper bounds for two-point and double-cycle counts. Charge just
one factor at a residue field where any two of the listed forms collide.
After averaging, exceptional fields have bounded total reciprocal norm.
-/
open Finset
open scoped Classical BigOperators
noncomputable section
namespace Cubic169.Covers
open Fejer Cubic169.Field Orders

def penalty : ℝ := (1+2)^12 - 1

lemma penalty_nonneg : 0 ≤ penalty := by unfold penalty; norm_num

lemma factor_bound {J : Type} [Fintype J] (I : Ideal O) (hI : 5 ≤ I.absNorm)
    (b : J → O ⧸ I) (hJ : Fintype.card J ≤ 12) (bad : Prop)
    (hb : bad ↔ ¬Function.Injective b) :
    prob b ≤ cleanFactor I ^ Fintype.card J *
      (1 + (if bad then penalty / (I.absNorm : ℝ) else 0)) := by
  have hn : 5 ≤ (I.absNorm:ℝ) := by exact_mod_cast hI
  have hp : 0 < (I.absNorm:ℝ) := by linarith
  have hle : 1 / (I.absNorm:ℝ) ≤ 1 := (div_le_one hp).mpr (by linarith)
  unfold prob cleanFactor
  rw [quotient_norm]
  split
  · have h₁ : 1 ≤ (1-1/(I.absNorm:ℝ)) * (1 + 2/(I.absNorm:ℝ)) := by
      field_simp
      linarith
    have h₂ : (1 + 2/(I.absNorm:ℝ)) ^ Fintype.card J ≤ 1 + penalty / (I.absNorm:ℝ) := by
      refine (pow_le_pow_right₀ (by linarith [show 0 ≤ 2/(I.absNorm:ℝ) by positivity] :
        1 ≤ 1 + 2/(I.absNorm:ℝ)) hJ).trans ?_
      exact Sieve.singular_pow_factor (by linarith) (by norm_num) 12
    refine (sub_le_self _ (by positivity)).trans ?_
    have hh := one_le_pow₀ h₁ (n := Fintype.card J)
    rw [mul_pow] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left h₂ (pow_nonneg (sub_nonneg.mpr hle) _))
  next h =>
    rw [excluded_eq (not_not.mp (mt hb.mpr h)), add_zero, mul_one, sub_eq_add_neg]
    simpa only [mul_neg, mul_one_div, sub_eq_add_neg] using
      one_add_mul_le_pow (show -2 ≤ -(1/(I.absNorm:ℝ)) by linarith) (Fintype.card J)

def Averaged (z : O) (K : ℝ) : Prop :=
  ∀ {W : Type} [Fintype W] [Nonempty W] (bad : Ideal O → W → Prop) (A : Finset (Ideal O)),
    (∀ I ∈ A, Prime I) →
    (∀ I ∈ A, I ∉ exceptional A z →
      (𝔼 w : W, hit (bad I w)) ≤ 144 / (residueOrder I : ℝ)) →
    (𝔼 w, ∏ I ∈ A, (1 + (if bad I w then penalty / (I.absNorm:ℝ) else 0))) ≤ K

theorem averaged_exists {z : O} (hz : z ≠ 0) : ∃ K : ℝ, 0 < K ∧ Averaged z K := by
  obtain ⟨K,hK,h⟩ := Sieve.singular_mean_exception (B := exceptionCost z)
    penalty_nonneg (show (0:ℝ) ≤ 144 by norm_num) (show (0:ℝ) < 1/4 by norm_num)
  refine ⟨K,hK,?_⟩
  intro W _ _ bad A hp hb
  apply h bad A (exceptional A z) hp (exception_weight hp z)
  intro I hI he
  have hn : (0:ℝ) < I.absNorm := by exact_mod_cast CMGold.absNorm_pos (hp I hI).ne_zero
  rw [Real.rpow_neg hn.le, ← div_eq_mul_inv]
  exact (hb I hI he).trans (div_le_div_of_nonneg_left (by norm_num)
    (Real.rpow_pos_of_pos hn _) (not_exceptional hz (hp I hI) hI he).2)

variable {G H : Type} [AddCommGroup G] [CommGroup H]
    {A : Finset (Ideal O)} {S : Finset G} {q : Expo →* H} {u : H → G}
    {z : O} (d : Frame A S q u z)

def Frame.collision {W J : Type} (b : W → J → G) (I : Ideal O) (w : W) : Prop :=
  ¬Function.Injective (fun j => d.red I (b w j))

lemma Frame.mean_bound [Fintype G] {W J : Type} [Fintype W] [Nonempty W] [Fintype J]
    {K : ℝ} (hK : Averaged z K) (b : W → J → G) (hJ : Fintype.card J ≤ 12)
    (hb : ∀ I ∈ A, I ∉ exceptional A z →
      (𝔼 w, hit (d.collision b I w)) ≤ 144 / (residueOrder I:ℝ)) :
    (𝔼 w, 𝔼 x, hit (accepts S x (b w))) ≤ K * density S ^ Fintype.card J := by
  have he := hK (d.collision b) A d.prime hb
  rw [mul_comm K]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (pow_nonneg d.density_pos.le _))
  rw [mul_expect]
  refine expect_le_expect fun w _ => ?_
  rw [d.mean, d.density_eq, ← prod_pow, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun I hI => d.prob_nonneg hI _)
    (fun I hI => factor_bound I (d.size I hI) _ hJ _ Iff.rfl)

lemma Frame.label_range {I : Ideal O} (hI : I ∈ A) :
    (d.label I).range = (residueUnit I).range := by
  ext x
  constructor
  · rintro ⟨h,rfl⟩
    obtain ⟨b,rfl⟩ := d.full h
    exact ⟨b, (d.agrees I hI b).symm⟩
  rintro ⟨b,rfl⟩
  exact ⟨q b, d.agrees I hI b⟩

lemma label_relation (I : Ideal O) :
    (residueUnit I grow : O ⧸ I) = 1 + (residueUnit I turn : O ⧸ I) := by
  rw [residueUnit_val,residueUnit_val,← unitVec_eval,← unitVec_eval,
    unitVec_grow,unitVec_turn]
  rw [show ((1,1,0) : Triple) = one + (0,1,0) by decide, map_add, ofTriple_one,
    map_add, map_one]

lemma Frame.project_line {I : Ideal O} (hI : I ∈ A) (a : Draw H) (k : Fin 7) :
    d.red I (offset q u a k) =
      line (d.label I (q grow) : O ⧸ I) (Ideal.Quotient.mk I z) (d.label I) a k := by
  fin_cases k <;>
    simp [offset, d.acts I hI, line, colour, row, Fin.sum_univ_succ] <;> ring

lemma Frame.project_layout {I : Ideal O} (hI : I ∈ A) (j : Fin 7)
    (ab : Draw H × Draw H) :
    (fun k => d.red I (layout q u j ab k)) =
      pair (d.label I (q grow) : O ⧸ I) (Ideal.Quotient.mk I z) (d.label I) j ab := by
  funext k
  rcases k with k|k <;> simp [layout, both, relative, pair, diff, d.project_line hI]

lemma Frame.layout_bad [Fintype H] (hz : z ≠ 0) (j : Fin 7)
    (I : Ideal O) (hI : I ∈ A) (he : I ∉ exceptional A z) :
    (𝔼 ab, hit (d.collision (layout q u j) I ab)) ≤ 144 / (residueOrder I : ℝ) := by
  let _ := Ideal.isPrime_of_prime (d.prime I hI)
  have hg₀ := Units.ne_zero (d.label I (q grow))
  have hg₁ : (d.label I (q grow) : O ⧸ I) ≠ 1 := by
    rw [d.agrees I hI, label_relation]
    simp
  have hn := (not_exceptional hz (d.prime I hI) hI he).1
  simp only [Frame.collision, d.project_layout hI]
  rw [residueOrder, ← d.label_range hI]
  exact any_collision hg₀ hg₁ hn _ j

include d in
theorem Frame.double [Fintype H] [Fintype G] (hz : z ≠ 0) {K : ℝ}
    (hK : Averaged z K) (j : Fin 7) :
    (𝔼 ab, 𝔼 x, hit (joint S q u j ab x)) ≤ K * density S ^ 12 := by
  have hh := d.mean_bound hK (layout q u j) (card_together j).le (d.layout_bad hz j)
  simpa only [joint_layout q u S d.step, card_together] using hh

def segment (u : H → G) (h : H) : Fin 2 → G := ![0, u h]

lemma Frame.segment_bad [Fintype H] (hz : z ≠ 0)
    (I : Ideal O) (hI : I ∈ A) (he : I ∉ exceptional A z) :
    (𝔼 h, hit (d.collision (segment u) I h)) ≤ 144 / (residueOrder I : ℝ) := by
  let _ := Ideal.isPrime_of_prime (d.prime I hI)
  have hn := (not_exceptional hz (d.prime I hI) hI he).1
  have hu (h : H) : d.red I (u h) ≠ 0 := by
    rw [d.acts I hI]
    exact mul_ne_zero hn (Units.ne_zero _)
  have hm (h : H) : Function.Injective (fun j => d.red I (segment u h j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [segment,hu,(hu h).symm] at hij ⊢
  have hb (h : H) : hit (d.collision (segment u) I h) = 0 :=
    hit_no fun hh => hh (hm h)
  simp only [hb, Fintype.expect_const]
  positivity

variable [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]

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

include d in
theorem Frame.degree_le (hz : z ≠ 0) {K : ℝ} (hK : Averaged z K) :
    Net.degree S u ≤ K * Fintype.card G * (density S)^2 := by
  have hh := d.mean_bound hK (segment u) (by simp) (d.segment_bad hz)
  rw [degree_mean, mul_comm K, mul_assoc]
  simp only [Fintype.card_fin] at hh
  exact mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)

/-- Quantitative degree and packing estimates simultaneous for every allowed
finite quotient. The constants only depend on the fixed displacement. -/
theorem uniform_frame {z : O} (hz : z ≠ 0) :
    ∃ s U ε : ℝ, 0 < s ∧ 0 < U ∧ 0 < ε ∧
      ∀ {G H : Type} [AddCommGroup G] [CommGroup H] [Fintype G] [Fintype H]
        [DecidableEq G] [DecidableEq H] {A : Finset (Ideal O)} {S : Finset G}
        {q : Expo →* H} {u : H → G}, Frame A S q u z →
      s * Fintype.card G * (density S)^2 ≤ Net.degree S u ∧
      Net.degree S u ≤ U * Fintype.card G * (density S)^2 ∧
      ∃ P : Net.Packing S u (allow q) (G × Draw H),
        ε * Net.degree S u ≤ ∑ c ∈ P.C, P.wt c := by
  obtain ⟨U,hU,havg⟩ := averaged_exists hz
  have hs := singleCost_pos
  let K := 14 * U / singleCost
  let s := singleCost / (14 * K)
  have hK : 0 < K := by unfold K; positivity
  have hpos : 0 < s := by unfold s; positivity
  have hk : 14 * U ≤ singleCost * K := by unfold K; field_simp; exact le_rfl
  refine ⟨s,U,s/U,hpos,hU,by positivity,?_⟩
  intro G H _ _ _ _ _ _ A S q u d
  obtain ⟨P,hP⟩ := packing_of_counts S q u d.step d.density_pos hK hk d.single (d.double hz havg)
  change s * _ * _ ≤ _ at hP
  have h0 : 0 ≤ ∑ c ∈ P.C, P.wt c := sum_nonneg P.pos
  have hm := mass_upper S q u P
  have hu := d.degree_le hz havg
  refine ⟨by linarith only [h0,hP,hm], hu, P, ?_⟩
  refine (mul_le_mul_of_nonneg_left hu (show 0 ≤ s/U by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) hP
  field_simp

end Cubic169.Covers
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
namespace Cubic169.Covers
open Fejer Cubic169.Field Orders
open Supply (modulus phiK)

variable {M : ℕ} {I : Ideal O}

lemma above_le (hM : 0 < M) (hI : I ∈ primesAbove M) : modulus M ≤ I :=
  (Ideal.span_singleton_le_iff_mem I).mpr ((mem_primesAbove hM).mp hI).2

lemma above_prime (hM : 0 < M) (hI : I ∈ primesAbove M) : Prime I := by
  have h₀ : I ≠ ⊥ := fun h => Supply.modulus_ne hM (le_bot_iff.mp (h ▸ above_le hM hI))
  exact Ideal.prime_of_isPrime h₀ ((mem_primesAbove hM).mp hI).1

def project (M : ℕ) (I : Ideal O) : Residue.Ring M →+ (O ⧸ I) :=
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
  have hc : IsCoprime a (M:O) := by
    apply (Ideal.isCoprime_span_singleton_iff a (M:O)).mp
    apply Ideal.coprime_of_no_prime_ge
    intro I ha hm hp
    have hi := (mem_primesAbove hM (I := I)).mpr
      ⟨hp,(Ideal.span_singleton_le_iff_mem _).mp hm⟩
    exact hx I hi ((project_mk hM hi _).trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.span_singleton_le_iff_mem _).mp ha)))
  have hq := hc.map (Ideal.Quotient.mk (modulus M))
  rw [show Ideal.Quotient.mk (modulus M) (M:O) = 0 from
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))] at hq
  exact isCoprime_zero_right.mp hq

theorem units_card (M : ℕ) [Fintype (Residue.Ring M)] [DecidableEq (Residue.Ring M)] :
    (univ.filter (IsUnit : Residue.Ring M → Prop)).card = phiK M := by
  let e : (Residue.Ring M)ˣ ≃ {x : Residue.Ring M // IsUnit x} :=
    { toFun := fun u => ⟨u,u.isUnit⟩
      invFun := fun x => x.2.unit
      left_inv := fun _ => Units.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_congr e]
  rfl

theorem units_density (M : ℕ) [NeZero M] [Fintype (Residue.Ring M)]
    [DecidableEq (Residue.Ring M)] :
    density (univ.filter (IsUnit : Residue.Ring M → Prop)) =
      (phiK M : ℝ) / (M:ℝ)^3 := by
  rw [density, units_card, ← Nat.card_eq_fintype_card, Residue.ring_card, Nat.cast_pow]

theorem phi_product {M : ℕ} (hM : 0 < M) :
    (phiK M : ℝ) / (M:ℝ)^3 =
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

end Cubic169.Covers
end
end

section
/-!
Specialization to the finite labels and the cubic ring. The quotient of
the unit lattice only needs to act through the reduction modulo M.
-/

open Finset
open scoped Classical BigOperators
noncomputable section
namespace Cubic169.Covers
open Fejer Cubic169.Field Orders
open Supply (modulus)

variable {M E : ℕ} (he : 2 ∣ E)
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

def displace (z : Triple) (h : Label E) : Residue.Ring M :=
  Residue.res M z * (labelUnit E he (modulus M) hM h : Residue.Ring M)

lemma displace_label (z : Triple) (a : Expo) :
    displace he hM z (labelMap E a) = Residue.res M (prod (unitVec a) z) := by
  rw [displace, labelUnit_apply, Residue.res_mul, mul_comm, residueUnit_val, ← unitVec_eval]
  rfl

lemma residue_flip (I : Ideal O) : (residueUnit I Fejer.flip : O ⧸ I) = -1 := by
  rw [residueUnit_val, ← unitVec_eval, unitVec_flip, map_neg, ofTriple_one, map_neg, map_one]

lemma displace_step (z : Triple) : Step (labelMap E) (displace he hM z) := by
  constructor
  · intro h
    simp only [displace, map_mul, Units.val_mul, labelUnit_apply, label_relation]
    ring
  · intro h
    simp only [displace, map_mul, Units.val_mul, labelUnit_apply, residue_flip]
    ring

def ringFrame [NeZero M] [Fintype (Residue.Ring M)] [DecidableEq (Residue.Ring M)] (z : Triple) :
    Frame (primesAbove M) (univ.filter (IsUnit : Residue.Ring M → Prop))
      (labelMap E) (displace he hM z) (ofTriple z) where
  prime := fun _ hi => above_prime (NeZero.pos _) hi
  size := fun _ hi => prime_absNorm_ge_five
    (Ideal.isPrime_of_prime (above_prime (NeZero.pos _) hi))
    (above_prime (NeZero.pos _) hi).ne_zero
  red := project M
  onto := project_onto (NeZero.pos _)
  mem := fun x => by simp only [mem_filter, mem_univ, true_and, unit_iff (NeZero.pos M) x]
  label := downLabel he hM
  acts := by
    intro I hi h
    rw [project_eq (NeZero.pos M) hi, displace, map_mul, downLabel,
      dite_eq_left (above_le (NeZero.pos M) hi)]
    rfl
  agrees := fun _ hi => downLabel_apply he hM (above_le (NeZero.pos M) hi)
  full := labelMap_surjective E
  step := displace_step he hM z

/-- Uniform, positive seven-cycle mass in the directed graph of unit
residue classes. No lower bound on how large the modulus must be is needed. -/
theorem uniform_cover {z : Triple} (hz : z ≠ 0) :
    ∃ s U ε : ℝ, 0 < s ∧ 0 < U ∧ 0 < ε ∧
      ∀ (M E : ℕ) [NeZero M] [NeZero E] [Fintype (Residue.Ring M)]
        [DecidableEq (Residue.Ring M)] (he : 2 ∣ E)
        (hM : ∀ a : Expo, residueUnit (modulus M) (a ^ E) = 1),
      let S := univ.filter (IsUnit : Residue.Ring M → Prop)
      let u := fun h => Residue.res M z * (labelUnit E he (modulus M) hM h : Residue.Ring M)
      let ρ := density S
      let n := (Fintype.card (Residue.Ring M) : ℝ)
      s * n * ρ^2 ≤ Net.degree S u ∧ Net.degree S u ≤ U * n * ρ^2 ∧
      ∃ P : Net.Packing S u (allow (labelMap E)) (Residue.Ring M × Draw (Label E)),
        ε * Net.degree S u ≤ ∑ c ∈ P.C, P.wt c := by
  have hn : ofTriple z ≠ 0 := fun h => hz (ofTriple_inj (h.trans (map_zero _).symm))
  obtain ⟨s,U,ε,hs,hU,hε,h⟩ := uniform_frame hn
  refine ⟨s,U,ε,hs,hU,hε,?_⟩
  intro M E _ _ _ _ he hM
  exact h (ringFrame he hM z)

end Cubic169.Covers
end
end

end
