import Mathlib
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ArtinSymbols
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.PadicPlaces
import Conjectures.EmberEdisonNumberTheory.SawinTotallyRealTowers.Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalArtinCompatibility

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.CyclotomicCharacter in the Goldbach archive (Apache-2.0).

section ArtinProductField

/-! Adjoining roots of unity to a finite abelian quotient over B.
We view the resulting field as the compositum of F and B(ζ) over B. -/

noncomputable section

namespace ArtinProduct

/-- Normality and commutativity over B come from the two intermediate
fields in the compositum, with no normality assumption on B over ℚ. -/
theorem abelian_with_roots (B : Type*) (F : Type*) [Field B] [Field F]
    [Algebra B F] [IsAbelianGalois B F] [CharZero F] (d : ℕ) [NeZero d] :
    IsAbelianGalois B (CyclotomicField d F) := by
  let M := CyclotomicField d F
  let i : F →ₐ[B] M := IsScalarTower.toAlgHom B F M
  let T := i.fieldRange
  let ζ := IsCyclotomicExtension.zeta d F M
  have hζ : IsPrimitiveRoot ζ d := IsCyclotomicExtension.zeta_spec d F M
  let S := IntermediateField.adjoin B ({ζ} : Set M)
  let : IsAbelianGalois B T := IsAbelianGalois.of_algHom i.equivFieldRange.symm.toAlgHom
  let : IsCyclotomicExtension {d} B S := hζ.intermediateField_adjoin_isCyclotomicExtension B
  let : IsAbelianGalois B S := IsCyclotomicExtension.isAbelianGalois {d} B S
  have htop : T ⊔ S = ⊤ := by
    apply top_unique
    intro x hxTop
    clear hxTop
    have hx : x ∈ Algebra.adjoin F ({ζ} : Set M) := by
      rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := F) hζ]
      exact Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      exact (le_sup_right : S ≤ T ⊔ S) (IntermediateField.subset_adjoin B _ hx)
    | algebraMap x =>
      exact (le_sup_left : T ≤ T ⊔ S) (show algebraMap F M x ∈ T from ⟨x, rfl⟩)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  let : IsAbelianGalois B (⊤ : IntermediateField B M) := by
    rw [← htop]
    exact IsAbelianGalois.sup T S
  let e : (⊤ : IntermediateField B M) ≃ₐ[B] M := IntermediateField.topEquiv
  exact IsAbelianGalois.of_algHom e.symm.toAlgHom

/-- A specified primitive root in the common extension. -/
def levelRoot (F : Type*) [Field F] [CharZero F] (p : Nat.Primes) (n : ℕ) :
    CyclotomicField (p.1 ^ n) F := by
  letI : NeZero (p.1 ^ n) := ⟨(pow_pos p.2.pos n).ne'⟩
  exact IsCyclotomicExtension.zeta (p.1 ^ n) F (CyclotomicField (p.1 ^ n) F)

theorem levelRoot_primitive (F : Type*) [Field F] [CharZero F] (p : Nat.Primes) (n : ℕ) :
    IsPrimitiveRoot (levelRoot F p n) (p.1 ^ n) := by
  let : NeZero (p.1 ^ n) := ⟨(pow_pos p.2.pos n).ne'⟩
  exact IsCyclotomicExtension.zeta_spec (p.1 ^ n) F (CyclotomicField (p.1 ^ n) F)

end ArtinProduct

end
end ArtinProductField

section ArtinProductUnit

/-!
Cancellation on principal units for the finite-level norm argument
of Jit Wu Yap, arXiv:2611.39721, §2, equation (2.2).
-/

namespace ArtinProduct

variable {p : ℕ} [Fact p.Prime]

/-- On 1 + pℤₚ the geometric sum for any exponent prime to p is a unit. -/
theorem geomSum_isUnit {x : ℤ_[p]} (hx : PadicInt.toZMod x = 1)
    {e : ℕ} (he : ¬ p ∣ e) :
    IsUnit (∑ i ∈ Finset.range e, x ^ i) := by
  have hred : PadicInt.toZMod (∑ i ∈ Finset.range e, x ^ i) = (e : ZMod p) := by
    simp [map_sum, map_pow, hx]
  by_contra h
  have hz : (∑ i ∈ Finset.range e, x ^ i) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact h
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, hred, ZMod.natCast_eq_zero_iff] at hz
  exact he hz

/-- Remove a prime-to-p exponent from a congruence at arbitrary level n. -/
theorem pow_dvd_sub_one {x : ℤ_[p]} (hx : PadicInt.toZMod x = 1)
    {e n : ℕ} (he : ¬ p ∣ e) (hpow : (PadicInt.toZModPow n x) ^ e = 1) :
    (p : ℤ_[p]) ^ n ∣ x - 1 := by
  have hd : (p : ℤ_[p]) ^ n ∣ x ^ e - 1 := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, map_pow, map_one, hpow, sub_self]
  rwa [← geom_sum_mul, (geomSum_isUnit hx he).dvd_mul_left] at hd

/-- Input in the units of the residue ring, output as a bound in ℚₚ. -/
theorem norm_sub_one_le_of_unit_pow {u : ℤ_[p]ˣ}
    (hu : ‖((u : ℤ_[p]) : ℚ_[p]) - 1‖ < 1) {e n : ℕ} (he : ¬ p ∣ e)
    (hpow : (Units.map (PadicInt.toZModPow n).toMonoidHom u) ^ e = 1) :
    ‖((u : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  have hx : PadicInt.toZMod (u : ℤ_[p]) = 1 := by
    rw [← sub_eq_zero, ← map_one PadicInt.toZMod, ← map_sub, ← RingHom.mem_ker,
      PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits,
      ← PadicInt.norm_coe, PadicInt.coe_sub, PadicInt.coe_one]
    exact hu
  have hval := congrArg (fun z : (ZMod (p ^ n))ˣ => z.val) hpow
  rw [Units.val_pow_eq_pow_val, Units.coe_map] at hval
  have hd := pow_dvd_sub_one hx (n := n) he hval
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow,
    ← PadicInt.norm_coe, PadicInt.coe_sub, PadicInt.coe_one] at hd
  exact hd

end ArtinProduct

end ArtinProductUnit

section ArtinProductCyclotomic

/-! Cyclotomic comparison and the p-adic bound at a rational prime. -/

open scoped NumberField BigOperators IsMulCommutative
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity

noncomputable section

namespace ArtinProduct

/-- The actual rational cyclotomic level of conductor dividing p^n. -/
abbrev C (p : Nat.Primes) (n : ℕ) : Type :=
  KummerTheory.rationalCyclotomicLevel ⟨p.1 ^ n, pow_pos p.2.pos n⟩

scoped instance cyclotomicNumberField (p : Nat.Primes) (n : ℕ) : NumberField (C p n) :=
  KummerTheory.rationalCyclotomicPrimePowerNumberField p n

scoped instance cyclotomicAbelian (p : Nat.Primes) (n : ℕ) : IsAbelianGalois ℚ (C p n) :=
  KummerTheory.rationalCyclotomicPrimePowerIsAbelianGalois p n

/-- Cyclotomic coordinate on Gal(C/ℚ), before any base change. -/
def coordinate (p : Nat.Primes) (n : ℕ) : Gal(C p n/ℚ) →* (ZMod (p.1 ^ n))ˣ := by
  letI : NeZero (p.1 ^ n) := ⟨(pow_pos p.2.pos n).ne'⟩
  exact (IsCyclotomicExtension.Rat.galEquivZMod (p.1 ^ n) (C p n)
    (hK := KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension
      ⟨p.1 ^ n, pow_pos p.2.pos n⟩)).toMonoidHom

/-- Restrict along ℚ → C → M after forgetting the B-linear structure.
The two embeddings into M are supplied by the Algebra instances. -/
def chi (B : Type*) (M : Type*) [Field B] [NumberField B] [Field M] [NumberField M]
    [Algebra B M] (p : Nat.Primes) (n : ℕ) [Algebra (C p n) M] :
    Gal(M/B) →* (ZMod (p.1 ^ n))ˣ :=
  (coordinate p n).comp (restriction B M (C p n))

/-- For a principal unit x, the rational factor at p is the reduction of
x itself. Remove an arbitrary exponent prime to p. -/
theorem rational_bound (p : Nat.Primes) (n : ℕ) (x : ℚˣ) {d : ℕ}
    (hd : ¬ p.1 ∣ d) (hx : ‖((x : ℚ) : ℚ_[p.1]) - 1‖ < 1)
    (hpow : rationalCyclotomicPrincipalFinitePlaceCharacter p n x p ^ d = 1) :
    ‖((x : ℚ) : ℚ_[p.1]) - 1‖ ≤ (p.1 : ℝ) ^ (-(n : ℤ)) := by
  have hp : (1 : ℝ) < p.1 := by exact_mod_cast p.2.one_lt
  have hn : ‖((x : ℚ) : ℚ_[p.1])‖ = 1 := by
    have h : ‖((x : ℚ) : ℚ_[p.1]) - 1‖ < ‖(1 : ℚ_[p.1])‖ := by
      rwa [norm_one]
    exact (Padic.norm_eq_of_norm_sub_lt_right h).trans norm_one
  have hx0 : ((x : ℚ) : ℚ_[p.1]) ≠ 0 := by exact_mod_cast x.ne_zero
  rw [Padic.norm_eq_zpow_neg_valuation hx0, Padic.valuation_ratCast,
    zpow_eq_one_iff_right₀ (zero_le_one.trans hp.le) hp.ne', neg_eq_zero] at hn
  let u := padicIntUnitOfRat p (rationalPrimeUnit x p : ℚ)
    (rationalPrimeUnit x p).ne_zero (padicValRat_rationalPrimeUnit x p)
  have hu : ((u : ℤ_[p.1]) : ℚ_[p.1]) = ((x : ℚ) : ℚ_[p.1]) := by
    dsimp only [u]
    rw [padicIntUnitOfRat_coe, rationalPrimeUnit_val, hn, neg_zero, zpow_zero, one_mul]
  rw [rationalCyclotomicPrincipalFinitePlaceCharacter_at_prime] at hpow
  rw [← hu] at hx ⊢
  exact norm_sub_one_le_of_unit_pow (u := u) (n := n) hx hd hpow

variable {B : Type*} [Field B] [NumberField B]
variable {M : Type*} [Field M] [NumberField M] [Algebra B M] [IsAbelianGalois B M]
variable {p : Nat.Primes} {n : ℕ} [Algebra (C p n) M]

/-- The p-part of the local character comparison on decomposition groups. -/
def OnDecomposition (θ : Gal(M/B) →* (ZMod (p.1 ^ n))ˣ) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 B), Above p v →
    ∀ σ ∈ finitePlaceDecompositionGroup (K := B) (L := M) v,
      θ σ = chi B M p n σ ^ (p.1 - 1)

end ArtinProduct

end
end ArtinProductCyclotomic

section ArtinProductRoot

/-!
The local comparison can also be supplied by the action on a primitive
root in M. This version constructs the embedding of C into M itself.
-/

open scoped NumberField IsMulCommutative
open NumberField IsDedekindDomain

noncomputable section

namespace ArtinProduct

local instance (p : Nat.Primes) (n : ℕ) : IsCyclotomicExtension {p.1 ^ n} ℚ (C p n) :=
  KummerTheory.rationalCyclotomicLevel_isCyclotomicExtension ⟨p.1 ^ n, pow_pos p.2.pos n⟩

variable {M : Type*} [Field M] [NumberField M]

/-- A primitive root in M realizes the rational cyclotomic level in M. -/
def cyclotomicEmbedding (p : Nat.Primes) (n : ℕ) {ζ : M} (hζ : IsPrimitiveRoot ζ (p.1 ^ n)) :
    C p n →ₐ[ℚ] M := by
  letI : NeZero (p.1 ^ n) := ⟨(pow_pos p.2.pos n).ne'⟩
  let h := IsCyclotomicExtension.zeta_spec (p.1 ^ n) ℚ (C p n)
  exact (h.embeddingsEquivPrimitiveRoots (K := ℚ) M
    (Polynomial.cyclotomic.irreducible_rat (pow_pos p.2.pos n))).symm
      ⟨ζ, (mem_primitiveRoots (pow_pos p.2.pos n)).mpr hζ⟩

variable {B : Type*} [Field B] [NumberField B] [Algebra B M]
variable {p : Nat.Primes} {n : ℕ}

section WithEmbedding

variable [Algebra (C p n) M]

/-- The coordinate acts on every p^n-th root, independently of the
embedding used to realize C inside M. -/
theorem chi_action (σ : Gal(M/B)) {z : M} (hz : z ^ (p.1 ^ n) = 1) :
    σ z = z ^ (chi B M p n σ).val.val := by
  letI : NeZero (p.1 ^ n) := ⟨(pow_pos p.2.pos n).ne'⟩
  letI : IsScalarTower ℚ B M := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  letI : IsScalarTower ℚ (C p n) M := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let ζ := IsCyclotomicExtension.zeta (p.1 ^ n) ℚ (C p n)
  have hζ : IsPrimitiveRoot ζ (p.1 ^ n) :=
    IsCyclotomicExtension.zeta_spec (p.1 ^ n) ℚ (C p n)
  let ι := algebraMap (C p n) M
  obtain ⟨i, _, hi⟩ := (hζ.map_of_injective ι.injective).eq_pow_of_pow_eq_one hz
  let y := ζ ^ i
  have hy : ι y = z := (map_pow ι ζ i).trans hi
  have hy' : y ^ (p.1 ^ n) = 1 := by
    apply ι.injective
    rw [map_pow, hy, hz, map_one]
  let τ := restriction B M (C p n) σ
  have hτ : τ y = y ^ (chi B M p n σ).val.val :=
    IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq (p.1 ^ n) (C p n) τ hy'
  have hc : ι (τ y) = σ (ι y) :=
    AlgEquiv.restrictNormal_commutes (σ.restrictScalars ℚ) (C p n) y
  rw [hτ, map_pow, hy] at hc
  exact hc.symm

theorem chi_eq_of_action (σ : Gal(M/B)) {ζ : M} (hζ : IsPrimitiveRoot ζ (p.1 ^ n))
    (u : (ZMod (p.1 ^ n))ˣ) (hu : σ ζ = ζ ^ u.val.val) :
    chi B M p n σ = u := by
  letI : NeZero (p.1 ^ n) := ⟨(pow_pos p.2.pos n).ne'⟩
  apply Units.ext
  apply ZMod.val_injective (p.1 ^ n)
  exact hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    ((chi_action (p := p) (n := n) σ hζ.pow_eq_one).symm.trans hu)

variable [IsAbelianGalois B M]

/-- Compare directly after taking the (p-1)-st power of the automorphism.
The unknown character need only be evaluated on the original σ. -/
theorem onDecomposition_iff_root_action (θ : Gal(M/B) →* (ZMod (p.1 ^ n))ˣ)
    {ζ : M} (hζ : IsPrimitiveRoot ζ (p.1 ^ n)) :
    OnDecomposition (p := p) (n := n) θ ↔
      ∀ v : HeightOneSpectrum (𝓞 B), Above p v →
        ∀ σ ∈ finitePlaceDecompositionGroup (K := B) (L := M) v,
          (σ ^ (p.1 - 1)) ζ = ζ ^ (θ σ).val.val := by
  constructor
  · intro h v hv σ hσ
    rw [h v hv σ hσ, ← map_pow]
    exact chi_action (p := p) (n := n) _ hζ.pow_eq_one
  · intro h v hv σ hσ
    have e := chi_eq_of_action (p := p) (n := n) (σ ^ (p.1 - 1)) hζ (θ σ) (h v hv σ hσ)
    rw [map_pow] at e
    exact e.symm

end WithEmbedding

end ArtinProduct

end
end ArtinProductRoot
