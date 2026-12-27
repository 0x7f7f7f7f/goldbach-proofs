import Conjectures.EmberEdisonNumberTheory.SawinTotallyRealTowers.Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FiniteIdeleArtin
import Conjectures.EmberEdisonNumberTheory.SawinTotallyRealTowers.Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceArtin.NormRestriction
import Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.PadicPlaces
import Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.LocalReciprocity
import Mathlib
import Conjectures.EmberEdisonNumberTheory.SawinTotallyRealTowers.Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.ExtensionIndex

section ArtinProductSymbol

/-! Restriction and local norm compatibility above one rational prime.
We use N. Yamaguchi’s geometric local Artin symbols (Nyll, Apache-2.0). -/

open scoped NumberField BigOperators IsMulCommutative
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open AlgebraicNumberTheory.Valuations

noncomputable section

namespace ArtinProduct

universe u v w

/-- Restrict first the base scalars, then the automorphism to the normal
rational subfield C. The two embeddings in M are the given algebra maps. -/
def restriction (B : Type u) (M : Type v) (C : Type w)
    [Field B] [NumberField B] [Field M] [NumberField M] [Field C] [NumberField C]
    [Algebra B M] [Algebra C M] [IsAbelianGalois ℚ C] :
    Gal(M/B) →* Gal(C/ℚ) := by
  have : IsScalarTower ℚ B M := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : IsScalarTower ℚ C M := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  exact (AlgEquiv.restrictNormalHom C).comp (AlgEquiv.restrictScalarsHom ℚ)

variable {B : Type u} [Field B] [NumberField B]
variable (M : Type v) [Field M] [NumberField M] [Algebra B M] [IsAbelianGalois B M]

/-- The chosen geometric local symbol at v of the principal idele of a. -/
def symbol (a : Bˣ) (v : HeightOneSpectrum (𝓞 B)) : Gal(M/B) :=
  chosenFinitePlaceArtinMonoidHom (K := B) (L := M) v
    (IdeleGroup.finiteComponent v (IdeleGroup.principalIdele B a))

theorem symbol_mem (a : Bˣ) (v : HeightOneSpectrum (𝓞 B)) :
    symbol M a v ∈ finitePlaceDecompositionGroup (K := B) (L := M) v := by
  rw [← chosenFinitePlaceArtinMonoidHom_range]
  exact ⟨IdeleGroup.finiteComponent v (IdeleGroup.principalIdele B a), rfl⟩

variable {M} {A : Type*} [CommMonoid A]

variable {C : Type w} [Field C] [NumberField C] [IsAbelianGalois ℚ C] [Algebra C M]

/-- Local norm--restriction, multiplied above a single place w.
The norm is the field norm, even when B/ℚ is non-normal. -/
theorem character_norm_eq_finprod (χ : Gal(C/ℚ) →* A) (a : Bˣ)
    (w : HeightOneSpectrum (𝓞 ℚ)) :
    χ (symbol C (Units.map (Algebra.norm ℚ) a) w) =
      ∏ᶠ v : {v : HeightOneSpectrum (𝓞 B) // finitePlaceBelow (K := ℚ) v = w},
        χ (restriction B M C (symbol M a v.val)) := by
  have : IsScalarTower ℚ B M := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : IsScalarTower ℚ C M := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let vℚ := HeightOneSpectrum.adicAbv ℚ w
  letI := completionTensorDecomposition_extensionFintype (K := ℚ) (L := B)
    vℚ (RayClass.adicAbv_isNontrivial w)
  letI : Fintype {v : HeightOneSpectrum (𝓞 B) // finitePlaceBelow (K := ℚ) v = w} :=
    Fintype.ofEquiv (AbsoluteValueExtension vℚ B) (finitePlaceExtensionEquivAbove w)
  unfold symbol
  rw [← IdeleGroup.norm_principalIdele, IdeleGroup.finiteComponent_norm_eq_prod,
    map_prod, map_prod, ← finprod_eq_prod_of_fintype]
  apply finprod_congr
  intro v
  apply congrArg χ
  exact (DFunLike.congr_fun
    (chosenFinitePlaceArtinMonoidHom_norm_restriction_of_below_eq
      (K := ℚ) (K' := B) (L := C) (L' := M) w v.val v.property)
    (IdeleGroup.finiteComponent v.val (IdeleGroup.principalIdele B a))).symm

end ArtinProduct

end
end ArtinProductSymbol

section ArtinProductAway

/-! Local inputs for the global product away from p.
A principal unit at a place of residue characteristic q has q-primary
image under the chosen local Artin map, including at ramified places.
-/

open scoped NumberField IsMulCommutative
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity

noncomputable section

namespace ArtinProduct

variable {B : Type*} [Field B] [NumberField B]

/-- The rational residue characteristic is small at every place above it. -/
theorem abv_prime_lt_one {q : Nat.Primes} {v : HeightOneSpectrum (𝓞 B)} (hv : Above q v) :
    HeightOneSpectrum.adicAbv B v (q.1 : B) < 1 := by
  have h := above_rat_lt_one hv (q.1 : ℚ)
  rw [map_natCast, Rat.cast_natCast] at h
  exact h.mpr Padic.norm_p_lt_one

variable (M : Type*) [Field M] [NumberField M] [Algebra B M] [IsAbelianGalois B M]

theorem symbol_pow_of_principal {q : Nat.Primes} {v : HeightOneSpectrum (𝓞 B)}
    (hv : Above q v) (a : Bˣ)
    (ha : HeightOneSpectrum.adicAbv B v ((a : B) - 1) < 1) :
    ∃ k : ℕ, symbol M a v ^ (q.1 ^ k) = 1 := by
  let A := chosenFinitePlaceArtinMonoidHom (K := B) (L := M) v
  have hker : IsOpen (A.ker : Set (v.adicCompletion B)ˣ) := by
    unfold A
    rw [chosenFinitePlaceArtinMonoidHom_ker]
    exact chosenFinitePlaceLocalNormSubgroup_isOpen (K := B) (L := M) v
  obtain ⟨k, hk⟩ := principal_power_mem (u := HeightOneSpectrum.adicAbv B v)
    (FinitePlace.embedding (K := B) v) (FinitePlace.norm_embedding v)
    (HeightOneSpectrum.isNonarchimedean_adicAbv B v) ha (abv_prime_lt_one hv)
    (IdeleGroup.finiteComponent v (IdeleGroup.principalIdele B a)) rfl A.ker hker
  have he := MonoidHom.mem_ker.mp hk
  rw [map_pow] at he
  exact ⟨k, he⟩

/-- An integral unit can be eliminated on an unramified quotient. -/
theorem symbol_eq_one_of_unramified (a : Bˣ) (v : HeightOneSpectrum (𝓞 B))
    (ha : HeightOneSpectrum.adicAbv B v (a : B) = 1)
    (hur : Algebra.IsUnramifiedAt (𝓞 B)
      (finitePlaceExtensionCentre v (chosenFinitePlaceExtension (L := M) v)).asIdeal) :
    symbol M a v = 1 := by
  refine chosenFinitePlaceArtinMonoidHom_eq_one_of_integral_of_unramifiedAt
    (K := B) (L := M) v (IdeleGroup.principalIdele B a) ?_ hur
  rw [HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one,
    IdeleGroup.finiteComponent_principalIdele, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  rw [HeightOneSpectrum.adicAbv_def] at ha
  exact (WithZeroMulInt.toNNReal_eq_one_iff (v.valuation B (a : B))
    (HeightOneSpectrum.absNorm_ne_zero v) (HeightOneSpectrum.one_lt_absNorm_nnreal v).ne').mp
      (NNReal.eq ha)

variable {M}

/-- A p-primary character kills principal units at every place away from p.
Only the value on this particular symbol needs to be p-primary. -/
theorem character_eq_one_of_principal {A : Type*} [Group A] (θ : Gal(M/B) →* A)
    {p : Nat.Primes} {v : HeightOneSpectrum (𝓞 B)} (hv : ¬ Above p v)
    (a : Bˣ) (ha : HeightOneSpectrum.adicAbv B v ((a : B) - 1) < 1)
    {r : ℕ} (hθ : θ (symbol M a v) ^ (p.1 ^ r) = 1) :
    θ (symbol M a v) = 1 := by
  let w := finitePlaceBelow (K := ℚ) v
  let q := Rat.HeightOneSpectrum.primesEquiv w
  have hvq : Above q v :=
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm_apply_apply w).symm
  have hpq : p.1 ≠ q.1 := by
    intro he
    have he' : p = q := Subtype.ext he
    exact hv (he'.symm ▸ hvq)
  obtain ⟨k, hk⟩ := symbol_pow_of_principal M hvq a ha
  have hq := congrArg θ hk
  rw [map_pow, map_one] at hq
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hθ) (orderOf_dvd_of_pow_eq_one hq)
  have hc := Nat.Coprime.pow r k ((Nat.coprime_primes p.2 q.2).mpr hpq)
  rw [hc.gcd_eq_one] at hd
  exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hd)

/-- In particular this applies to the (p-1)-st power of the ratio character. -/
theorem pow_pred_character_eq_one_of_principal (p : Nat.Primes) (r : ℕ)
    (φ : Gal(M/B) →* (ZMod (p.1 ^ (r + 1)))ˣ)
    {v : HeightOneSpectrum (𝓞 B)} (hv : ¬ Above p v) (a : Bˣ)
    (ha : HeightOneSpectrum.adicAbv B v ((a : B) - 1) < 1) :
    (φ ^ (p.1 - 1)) (symbol M a v) = 1 :=
  character_eq_one_of_principal (φ ^ (p.1 - 1)) hv a ha (r := r)
    (pow_pred_primary p.2 r (φ (symbol M a v)))

end ArtinProduct

end
end ArtinProductAway

section ArtinProductResidue

/-!
From the action on lifts of the arithmetic Frobenius to the action on
the entire decomposition group. We use the residue action of Mathlib's
RingTheory.Frobenius and the cyclicity theorem in FieldTheory.Finite.Basic.
-/

open scoped Pointwise

namespace ArtinProduct

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable {G A : Type*} [Group G] [Group A] [MulSemiringAction G S] [SMulCommClass G R S]

/-- Every stabilizer element is a product of a power of a Frobenius lift
and a quotient of two such lifts. This also works at ramified primes. -/
theorem character_on_stabilizer [Finite G] [Algebra.IsInvariant R S G]
    (Q : Ideal S) [Q.IsPrime] [Finite (S ⧸ Q)] (θ : G →* A)
    (hθ : ∀ σ : G, IsArithFrobAt R σ Q → θ σ = 1)
    (g : G) (hg : g ∈ MulAction.stabilizer G Q) : θ g = 1 := by
  let P := Q.under R
  have := Algebra.IsInvariant.isIntegral R S G
  have : Q.IsMaximal := Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain (S ⧸ Q))
  have : Finite (R ⧸ P) := .of_injective _ Ideal.algebraMap_quotient_injective
  letI : Field (S ⧸ Q) := Ideal.Quotient.field Q
  letI : Field (R ⧸ P) := Ideal.Quotient.field P
  letI := Fintype.ofFinite (R ⧸ P)
  let ρ := Ideal.Quotient.stabilizerHom Q P G
  let ψ := θ.comp (MulAction.stabilizer G Q).subtype
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic (R ⧸ P) (S ⧸ Q)
  have kill (δ : MulAction.stabilizer G Q) (hδ : ρ δ = F) : ψ δ = 1 := by
    change θ (δ : G) = 1
    apply hθ
    intro x
    rw [← Ideal.Quotient.eq, Nat.card_eq_fintype_card, map_pow]
    exact DFunLike.congr_fun hδ (Ideal.Quotient.mk Q x)
  obtain ⟨τ, hτ⟩ := Ideal.Quotient.stabilizerHom_surjective G P Q F
  change ρ τ = F at hτ
  let s : MulAction.stabilizer G Q := ⟨g, hg⟩
  obtain ⟨i, hi⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
    (R ⧸ P) (S ⧸ Q)).2 (ρ s)
  change F ^ i.val = ρ s at hi
  have hk := kill (s * (τ ^ i.val)⁻¹ * τ) (by
    rw [map_mul, map_mul, map_inv, map_pow, hτ, hi, mul_inv_cancel, one_mul])
  rw [map_mul, map_mul, map_inv, map_pow, kill τ hτ, one_pow, inv_one, mul_one, mul_one] at hk
  exact hk

/-- On a faithful unramified action a single lift suffices. -/
theorem character_on_unramified_stabilizer [Finite G] [Algebra.IsInvariant R S G]
    [FaithfulSMul G S] [IsDomain S] [IsNoetherianRing S]
    (Q : Ideal S) [Q.IsPrime] [Finite (S ⧸ Q)] [Algebra.IsUnramifiedAt R Q]
    (θ : G →* A) {τ : G} (hτ : IsArithFrobAt R τ Q) (hθ : θ τ = 1)
    (g : G) (hg : g ∈ MulAction.stabilizer G Q) : θ g = 1 := by
  refine character_on_stabilizer (R := R) Q θ ?_ g hg
  intro σ hσ
  have he := AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt hσ hτ Q.primeCompl_le_nonZeroDivisors
  have hf : FaithfulSMul G S := inferInstance
  have : σ = τ := hf.eq_of_smul_eq_smul fun x => DFunLike.congr_fun he x
  rwa [this]

end ArtinProduct

end ArtinProductResidue

section ArtinProductFrobenius

/-!
A residue-field input at a nonunit of the principal idele. Killing
arithmetic Frobenius lifts kills the whole decomposition group, hence
also the geometric local symbol, for either sign of the valuation.
-/

open scoped NumberField Pointwise
open NumberField IsDedekindDomain

noncomputable section

namespace ArtinProduct

variable {B : Type*} [Field B] [NumberField B]

/-- Prime ideal of M selected by the same extension as the local symbol. -/
abbrev centreIdeal (M : Type*) [Field M] [NumberField M] [Algebra B M] [IsAbelianGalois B M]
    (v : HeightOneSpectrum (𝓞 B)) : Ideal (𝓞 M) :=
  (finitePlaceExtensionCentre v (chosenFinitePlaceExtension (L := M) v)).asIdeal

variable {M : Type*} [Field M] [NumberField M] [Algebra B M] [IsAbelianGalois B M]

theorem stabilizes_centre (v : HeightOneSpectrum (𝓞 B)) {σ : Gal(M/B)}
    (hσ : σ ∈ finitePlaceDecompositionGroup (K := B) (L := M) v) :
    σ ∈ MulAction.stabilizer Gal(M/B) (centreIdeal M v) := by
  have h := (mem_finitePlaceDecompositionGroup_iff v σ⁻¹).mp
    ((finitePlaceDecompositionGroup (K := B) (L := M) v).inv_mem hσ)
  have he := congrArg (finitePlaceExtensionCentre (K := B) (L := M) v) h
  rw [finitePlaceExtensionCentre_conjugate, inv_inv] at he
  have hi := congrArg HeightOneSpectrum.asIdeal he
  rw [finitePlaceEquiv_asIdeal] at hi
  rw [MulAction.mem_stabilizer_iff]
  exact hi

local instance centreFinite (v : HeightOneSpectrum (𝓞 B)) : Finite (𝓞 M ⧸ centreIdeal M v) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (finitePlaceExtensionCentre v
    (chosenFinitePlaceExtension (L := M) v)).ne_bot

/-- Arithmetic Frobenius at the chosen prime, expressed on integers of M. -/
abbrev FrobeniusAt (v : HeightOneSpectrum (𝓞 B)) (σ : Gal(M/B)) : Prop :=
  IsArithFrobAt (𝓞 B) σ (centreIdeal M v)

theorem frobeniusAt_iff (v : HeightOneSpectrum (𝓞 B)) (σ : Gal(M/B)) :
    FrobeniusAt v σ ↔
      ∀ x : 𝓞 M, σ • x - x ^ Nat.card (𝓞 B ⧸ v.asIdeal) ∈ centreIdeal M v := by
  have he : (centreIdeal M v).under (𝓞 B) = v.asIdeal :=
    finitePlaceExtensionCentreIdeal_under v (chosenFinitePlaceExtension (L := M) v)
  change (∀ x : 𝓞 M, σ • x - x ^ Nat.card (𝓞 B ⧸ (centreIdeal M v).under (𝓞 B)) ∈
    centreIdeal M v) ↔ _
  rw [he]

variable {A : Type*} [Group A]

theorem character_eq_one_of_frobenius (θ : Gal(M/B) →* A) (a : Bˣ)
    (v : HeightOneSpectrum (𝓞 B)) (hθ : ∀ σ : Gal(M/B), FrobeniusAt v σ → θ σ = 1) :
    θ (symbol M a v) = 1 := by
  letI : Finite Gal(M/B) := IsGaloisGroup.finite Gal(M/B) B M
  exact character_on_stabilizer (R := 𝓞 B) (centreIdeal M v) θ hθ _
    (stabilizes_centre v (symbol_mem M a v))

theorem character_eq_one_of_unramified_frobenius (θ : Gal(M/B) →* A) (a : Bˣ)
    (v : HeightOneSpectrum (𝓞 B)) (hur : Algebra.IsUnramifiedAt (𝓞 B) (centreIdeal M v))
    {τ : Gal(M/B)} (hτ : FrobeniusAt v τ) (hθ : θ τ = 1) : θ (symbol M a v) = 1 := by
  letI : Finite Gal(M/B) := IsGaloisGroup.finite Gal(M/B) B M
  letI : FaithfulSMul Gal(M/B) (𝓞 M) := IsGaloisGroup.faithful (𝓞 B)
  letI := hur
  exact character_on_unramified_stabilizer (R := 𝓞 B) (centreIdeal M v) θ hτ hθ _
    (stabilizes_centre v (symbol_mem M a v))

end ArtinProduct

end
end ArtinProductFrobenius
