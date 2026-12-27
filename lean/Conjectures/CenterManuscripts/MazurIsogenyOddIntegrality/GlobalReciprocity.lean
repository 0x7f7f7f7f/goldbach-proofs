import Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.ArtinSymbols
import Conjectures.EmberEdisonNumberTheory.SawinTotallyRealTowers.Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalArtinCompatibility
import Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.CyclotomicCharacter
import Conjectures.EmberEdisonNumberTheory.SawinTotallyRealTowers.Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.FinitePlaceArtin.TowerRestriction
import Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.LocalReciprocity
import Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.PadicPlaces
import Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.ArtinAssembly

section ArtinProductGlobal

/-!
Principal ideles and the fibre of a rational finite place.

The local Artin maps, their normalization and their norm compatibility are
those of N. Yamaguchi's Nyll modules in goldbach-proofs (Apache-2.0).
We square the product to remove the archimedean factors before evaluating
any character. No restriction on the order of its image is needed.
-/

open scoped NumberField BigOperators IsMulCommutative
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity

noncomputable section

namespace ArtinProduct

universe u v w

variable {B : Type u} [Field B] [NumberField B]
variable (M : Type v) [Field M] [NumberField M] [Algebra B M] [IsAbelianGalois B M]

variable {M} {A : Type*} [CommMonoid A]

/-- The finite part of the principal product has order dividing two,
including after applying a possibly non-injective character. -/
theorem principal_finite_sq (θ : Gal(M/B) →* A) (a : Bˣ) :
    (∏ᶠ v : HeightOneSpectrum (𝓞 B), θ (symbol M a v)) ^ 2 = 1 := by
  have h := congrArg (fun σ : Gal(M/B) => σ ^ 2)
    (chosenLocalArtin_product_principalIdele (K := B) (L := M) a)
  simp only [mul_pow, ← Finset.prod_pow, chosenInfinitePlaceArtinMonoidHom_sq,
    Finset.prod_const_one, one_mul, one_pow] at h
  have hθ := congrArg θ h
  rw [map_pow, MonoidHom.map_finprod θ
    (finitePlaceArtinFactors_hasFiniteMulSupport (K := B) (L := M)
      (IdeleGroup.principalIdele B a)), map_one] at hθ
  exact hθ

private theorem finprod_on {ι : Type*} (P : ι → Prop) (f : ι → A)
    (hoff : ∀ i, ¬ P i → f i = 1) :
    (∏ᶠ i : Subtype P, f i.val) = ∏ᶠ i, f i := by
  let s : Set ι := {i | P i}
  refine (finprod_set_coe_eq_finprod_mem (f := f) s).trans ?_
  refine (finprod_mem_inter_mulSupport_eq' f s Set.univ ?_).trans (finprod_mem_univ f)
  intro i hi
  exact ⟨fun _ => Set.mem_univ _, fun _ => by
    by_contra h
    exact hi (hoff i h)⟩

variable {C : Type w} [Field C] [NumberField C] [IsAbelianGalois ℚ C] [Algebra C M]

/-- Only the actual symbol at each upper place is needed in this version. -/
theorem principal_norm_sq (θ : Gal(M/B) →* A) (χ : Gal(C/ℚ) →* A) (a : Bˣ)
    (w : HeightOneSpectrum (𝓞 ℚ))
    (hoff : ∀ v : HeightOneSpectrum (𝓞 B), finitePlaceBelow (K := ℚ) v ≠ w →
      θ (symbol M a v) = 1)
    (hon : ∀ v : HeightOneSpectrum (𝓞 B), finitePlaceBelow (K := ℚ) v = w →
      θ (symbol M a v) = χ (restriction B M C (symbol M a v))) :
    χ (symbol C (Units.map (Algebra.norm ℚ) a) w) ^ 2 = 1 := by
  have h := principal_finite_sq θ a
  rw [← finprod_on (fun v : HeightOneSpectrum (𝓞 B) => finitePlaceBelow (K := ℚ) v = w)
    (fun v => θ (symbol M a v)) hoff] at h
  rw [character_norm_eq_finprod (M := M) χ a w]
  refine Eq.trans (congrArg (fun t : A => t ^ 2) ?_) h
  exact finprod_congr fun v => (hon v.val v.property).symm

end ArtinProduct

end
end ArtinProductGlobal

section ArtinProduct

/-!
Finite-level Artin product for the norm congruence of Yap, §2, (2.2).
The character is arbitrary away from the prescribed local evaluations.
All Artin symbols use the geometric convention of the verified Nyll files.
-/

open scoped NumberField BigOperators IsMulCommutative
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity

noncomputable section

namespace ArtinProduct

section Relative

variable {B : Type*} [Field B] [NumberField B]
variable {M : Type*} [Field M] [NumberField M] [Algebra B M] [IsAbelianGalois B M]
variable {p : Nat.Primes} {n : ℕ} [Algebra (C p n) M]

/-- Express the rational factor in the same monoid-hom coordinates as
the local norm formula before applying any powers. -/
private theorem factor_eq_coordinate (p : Nat.Primes) (n : ℕ) (x : ℚˣ) :
    rationalCyclotomicPrincipalFinitePlaceCharacter p n x p =
      coordinate p n (symbol (C p n) x (RayClass.rationalPrime p)) := by
  rw [rationalCyclotomicPrincipalFinitePlaceCharacter_chosenArtin_spec]
  simp only [coordinate, MulEquiv.coe_toMonoidHom, symbol, RayClass.rationalPrime, C]

/-- The signed norm congruence prior to cancelling the exponent.
Only the evaluations of θ on the actual symbols of a enter here. -/
theorem principal_character_pow (θ : Gal(M/B) →* (ZMod (p.1 ^ n))ˣ) (a : Bˣ) {e : ℕ}
    (hoff : ∀ v : HeightOneSpectrum (𝓞 B), ¬ Above p v → θ (symbol M a v) = 1)
    (hon : ∀ v : HeightOneSpectrum (𝓞 B), Above p v →
      θ (symbol M a v) = chi B M p n (symbol M a v) ^ e) :
    rationalCyclotomicPrincipalFinitePlaceCharacter p n (Units.map (Algebra.norm ℚ) a) p ^
      (e * 2) = 1 := by
  have h := principal_norm_sq θ (coordinate p n ^ e) a (RayClass.rationalPrime p) hoff hon
  rw [MonoidHom.pow_apply] at h
  rw [pow_mul, factor_eq_coordinate]
  exact h

/-- Weakest input version. The norm is a principal unit and each local
symbol has the specified image. In particular B/ℚ need not be Galois. -/
theorem norm_bound_of_symbols (θ : Gal(M/B) →* (ZMod (p.1 ^ n))ˣ) (a : Bˣ) {e : ℕ}
    (he : ¬ p.1 ∣ e * 2)
    (ha : ‖(Algebra.norm ℚ (a : B) : ℚ_[p.1]) - 1‖ < 1)
    (hoff : ∀ v : HeightOneSpectrum (𝓞 B), ¬ Above p v → θ (symbol M a v) = 1)
    (hon : ∀ v : HeightOneSpectrum (𝓞 B), Above p v →
      θ (symbol M a v) = chi B M p n (symbol M a v) ^ e) :
    ‖(Algebra.norm ℚ (a : B) : ℚ_[p.1]) - 1‖ ≤ (p.1 : ℝ) ^ (-(n : ℤ)) :=
  rational_bound p n (Units.map (Algebra.norm ℚ) a) he ha
    (principal_character_pow (p := p) (n := n) θ a hoff hon)

/-- Input for the arithmetic applications: odd p, prescribed local
characters, and a principal unit at every prime over p. -/
theorem norm_bound (hp : 2 < p.1) (θ : Gal(M/B) →* (ZMod (p.1 ^ n))ˣ) (a : Bˣ)
    (ha : ∀ v : HeightOneSpectrum (𝓞 B), Above p v →
      HeightOneSpectrum.adicAbv B v ((a : B) - 1) < 1)
    (hoff : ∀ v : HeightOneSpectrum (𝓞 B), ¬ Above p v → θ (symbol M a v) = 1)
    (hon : OnDecomposition (p := p) (n := n) θ) :
    ‖(Algebra.norm ℚ (a : B) : ℚ_[p.1]) - 1‖ ≤ (p.1 : ℝ) ^ (-(n : ℤ)) := by
  have he : ¬ p.1 ∣ (p.1 - 1) * 2 := by
    intro h
    rcases p.2.dvd_mul.mp h with h | h
    · exact Nat.not_dvd_of_pos_of_lt (by omega : 0 < p.1 - 1) (by omega : p.1 - 1 < p.1) h
    · exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hp h
  exact norm_bound_of_symbols (p := p) (n := n) θ a he (norm_principal_of_places p ha)
    hoff (fun v hv => hon v hv (symbol M a v) (symbol_mem M a v))

/-- One orbit in the form needed for the Tate product in (2.2). -/
theorem orbit_bound (hp : 2 < p.1) (θ : Gal(M/B) →* (ZMod (p.1 ^ n))ˣ) (a : Bˣ)
    (ha : ∀ v : HeightOneSpectrum (𝓞 B), Above p v →
      HeightOneSpectrum.adicAbv B v ((a : B) - 1) < 1)
    (hoff : ∀ v : HeightOneSpectrum (𝓞 B), ¬ Above p v → θ (symbol M a v) = 1)
    (hon : OnDecomposition (p := p) (n := n) θ) :
    ‖(∏ σ : B →ₐ[ℚ] ℂ_[p.1], σ (a : B)) - 1‖ ≤ ‖(p.1 : ℂ_[p.1])‖ ^ n := by
  rw [norm_prod_embeddings_sub_one, norm_prime_pow]
  exact norm_bound (p := p) (n := n) hp θ a ha hoff hon

end Relative

variable {M : Type*} [Field M] [NumberField M]

variable {B : Type*} [Field B] [NumberField B] [Algebra B M]
variable {p : Nat.Primes} {n : ℕ}

/-- Orbit bound with the primitive root as the sole cyclotomic input.
The base extension B → M is the only algebra structure to supply. -/
theorem orbit_bound_of_root [IsAbelianGalois B M] (hp : 2 < p.1)
    (θ : Gal(M/B) →* (ZMod (p.1 ^ n))ˣ) (a : Bˣ) {ζ : M} (hζ : IsPrimitiveRoot ζ (p.1 ^ n))
    (ha : ∀ v : HeightOneSpectrum (𝓞 B), Above p v →
      HeightOneSpectrum.adicAbv B v ((a : B) - 1) < 1)
    (hoff : ∀ v : HeightOneSpectrum (𝓞 B), ¬ Above p v → θ (symbol M a v) = 1)
    (hon : ∀ v : HeightOneSpectrum (𝓞 B), Above p v →
      ∀ σ ∈ finitePlaceDecompositionGroup (K := B) (L := M) v,
        (σ ^ (p.1 - 1)) ζ = ζ ^ (θ σ).val.val) :
    ‖(∏ σ : B →ₐ[ℚ] ℂ_[p.1], σ (a : B)) - 1‖ ≤ ‖(p.1 : ℂ_[p.1])‖ ^ n := by
  letI : Algebra (C p n) M := (cyclotomicEmbedding p n hζ).toRingHom.toAlgebra
  exact orbit_bound (p := p) (n := n) hp θ a ha hoff
    ((onDecomposition_iff_root_action (p := p) (n := n) θ hζ).mpr hon)

end ArtinProduct

end
end ArtinProduct

section ArtinProductTower

/-!
Work with a character on a given finite abelian quotient F/B.
Only the p-adic comparison is made on M = F(μ_{p^n}). Off p, work on
the original quotient, where proving that the character is unramified
can be easier.
-/

open scoped NumberField IsMulCommutative
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity

noncomputable section

namespace ArtinProduct

variable {B : Type*} [Field B] [NumberField B]
variable {F : Type*} [Field F] [NumberField F] [Algebra B F] [IsAbelianGalois B F]

/-- The chosen upper symbol restricts to the chosen lower symbol, even
though the two chosen extensions of v need not coincide. -/
theorem restrict_symbol {M : Type*} [Field M] [NumberField M] [Algebra B M]
    [Algebra F M] [IsScalarTower B F M] [IsAbelianGalois B M]
    (a : Bˣ) (v : HeightOneSpectrum (𝓞 B)) :
    AlgEquiv.restrictNormalHom F (symbol M a v) = symbol F a v :=
  DFunLike.congr_fun
    (chosenFinitePlaceArtinMonoidHom_restrict_tower (K := B) (E := F) (L := M) v)
    (IdeleGroup.finiteComponent v (IdeleGroup.principalIdele B a))

/-- Comparison on M, expressed only in terms of the lower character θ
and the action on one primitive root. -/
def OnQuotient (p : Nat.Primes) (n : ℕ) (θ : Gal(F/B) →* (ZMod (p.1 ^ n))ˣ) : Prop :=
  letI : NeZero (p.1 ^ n) := ⟨(pow_pos p.2.pos n).ne'⟩
  letI : IsAbelianGalois B (CyclotomicField (p.1 ^ n) F) := abelian_with_roots B F _
  ∀ v : HeightOneSpectrum (𝓞 B), Above p v →
    ∀ σ ∈ finitePlaceDecompositionGroup (K := B) (L := CyclotomicField (p.1 ^ n) F) v,
      (σ ^ (p.1 - 1)) (levelRoot F p n) =
        levelRoot F p n ^ (θ (σ.restrictNormal F)).val.val

/-- No cyclotomic subfield is required in the supplied quotient F/B. -/
theorem orbit_bound_of_quotient (p : Nat.Primes) (n : ℕ) (hp : 2 < p.1)
    (θ : Gal(F/B) →* (ZMod (p.1 ^ n))ˣ) (a : Bˣ)
    (ha : ∀ v : HeightOneSpectrum (𝓞 B), Above p v →
      HeightOneSpectrum.adicAbv B v ((a : B) - 1) < 1)
    (hoff : ∀ v : HeightOneSpectrum (𝓞 B), ¬ Above p v → θ (symbol F a v) = 1)
    (hon : OnQuotient p n θ) :
    ‖(∏ σ : B →ₐ[ℚ] ℂ_[p.1], σ (a : B)) - 1‖ ≤ ‖(p.1 : ℂ_[p.1])‖ ^ n := by
  letI : NeZero (p.1 ^ n) := ⟨(pow_pos p.2.pos n).ne'⟩
  let M := CyclotomicField (p.1 ^ n) F
  letI : IsAbelianGalois B M := abelian_with_roots B F (p.1 ^ n)
  let θ' : Gal(M/B) →* (ZMod (p.1 ^ n))ˣ := θ.comp (AlgEquiv.restrictNormalHom F)
  refine orbit_bound_of_root (p := p) (n := n) hp θ' a (levelRoot_primitive F p n) ha ?_ hon
  intro v hv
  change θ (AlgEquiv.restrictNormalHom F (symbol M a v)) = 1
  rw [restrict_symbol (F := F)]
  exact hoff v hv

end ArtinProduct

end
end ArtinProductTower

section ArtinProductCriteria

/-!
An input format without local Artin maps. At the places away from p it
uses principal units or unramifiedness and an arithmetic Frobenius test.
-/

open scoped NumberField IsMulCommutative
open NumberField IsDedekindDomain

noncomputable section

namespace ArtinProduct

variable {B F : Type*} [Field B] [NumberField B] [Field F] [NumberField F]
variable [Algebra B F] [IsAbelianGalois B F]

/-- At places away from p, use the principal-unit case even if F/B ramifies.
In the unramified case a Frobenius computation is needed only at a nonunit. -/
def AwayAt {A : Type*} [Group A] (θ : Gal(F/B) →* A) (a : Bˣ)
    (v : HeightOneSpectrum (𝓞 B)) : Prop :=
  HeightOneSpectrum.adicAbv B v ((a : B) - 1) < 1 ∨
    (Algebra.IsUnramifiedAt (𝓞 B) (centreIdeal F v) ∧
      (HeightOneSpectrum.adicAbv B v (a : B) ≠ 1 →
        ∃ τ : Gal(F/B), FrobeniusAt v τ ∧ θ τ = 1))

theorem character_eq_one_of_away {p : Nat.Primes} {A : Type*} [Group A]
    (θ : Gal(F/B) →* A) (a : Bˣ) {v : HeightOneSpectrum (𝓞 B)}
    (hv : ¬ Above p v) (h : AwayAt θ a v) {r : ℕ}
    (hθ : θ (symbol F a v) ^ (p.1 ^ r) = 1) : θ (symbol F a v) = 1 := by
  rcases h with ha | ⟨hur, hf⟩
  · exact character_eq_one_of_principal θ hv a ha hθ
  · by_cases hu : HeightOneSpectrum.adicAbv B v (a : B) = 1
    · rw [symbol_eq_one_of_unramified F a v hu hur, map_one]
    obtain ⟨τ, hτ, hkill⟩ := hf hu
    exact character_eq_one_of_unramified_frobenius θ a v hur hτ hkill

/-- One orbit at level p^(r+1) with the ratio character on F/B.
The comparison at p takes place on F(μ_{p^(r+1)}). -/
theorem orbit_bound_of_ratio (p : Nat.Primes) (r : ℕ) (hp : 2 < p.1)
    (φ : Gal(F/B) →* (ZMod (p.1 ^ (r + 1)))ˣ) (a : Bˣ)
    (ha : ∀ v : HeightOneSpectrum (𝓞 B), Above p v →
      HeightOneSpectrum.adicAbv B v ((a : B) - 1) < 1)
    (hoff : ∀ v : HeightOneSpectrum (𝓞 B), ¬ Above p v → AwayAt (φ ^ (p.1 - 1)) a v)
    (hon : OnQuotient p (r + 1) (φ ^ (p.1 - 1))) :
    ‖(∏ σ : B →ₐ[ℚ] ℂ_[p.1], σ (a : B)) - 1‖ ≤ ‖(p.1 : ℂ_[p.1])‖ ^ (r + 1) := by
  refine orbit_bound_of_quotient p (r + 1) hp (φ ^ (p.1 - 1)) a ha ?_ hon
  intro v hv
  exact character_eq_one_of_away (φ ^ (p.1 - 1)) a hv (hoff v hv) (r := r)
    (pow_pred_primary p.2 r (φ (symbol F a v)))

end ArtinProduct

end
end ArtinProductCriteria

section ArtinProductAbsolute

/-!
One orbit at level p^(r+1) from a character on the absolute Galois group.
The field used off p is the fixed field of the kernel of θ itself.
The extra roots of unity are adjoined only for the comparison at p.
-/

open scoped NumberField IsMulCommutative
open NumberField IsDedekindDomain

namespace ArtinProduct

variable {B Ω : Type*} [Field B] [NumberField B] [Field Ω] [CharZero Ω] [Algebra B Ω]

section Descent

variable {F : Type*} [Field F] [NumberField F] [Algebra B F] [IsAbelianGalois B F]
variable [Algebra F Ω] [IsScalarTower B F Ω]

/-- Only the p-adic comparison needs an embedding of the larger level
M = F(μ_{p^n}) into Ω. The two restrictions to F agree in this tower. -/
theorem onQuotient_of_absolute [IsAlgClosure ℚ Ω] {p : Nat.Primes} {n : ℕ}
    (θ : Gal(Ω/B) →* (ZMod (p.1 ^ n))ˣ) (ψ : Gal(F/B) →* (ZMod (p.1 ^ n))ˣ)
    (hres : ∀ σ : Gal(Ω/B), ψ (σ.restrictNormal F) = θ σ)
    (hon : AbsoluteOn p n θ) : OnQuotient p n ψ := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  have : NeZero (p.1 ^ n) := ⟨(pow_pos p.2.pos n).ne'⟩
  let M := CyclotomicField (p.1 ^ n) F
  have : IsAbelianGalois B M := abelian_with_roots B F _
  let j : M →ₐ[F] Ω := IsAlgClosed.lift
  letI : Algebra M Ω := j.toRingHom.toAlgebra
  have : IsScalarTower F M Ω := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  have : IsScalarTower B M Ω := IsScalarTower.to₁₃₄ B F M Ω
  change ∀ v : HeightOneSpectrum (𝓞 B), Above p v →
    ∀ τ ∈ finitePlaceDecompositionGroup (K := B) (L := M) v,
      (τ ^ (p.1 - 1)) (levelRoot F p n) =
        levelRoot F p n ^ (ψ (τ.restrictNormal F)).val.val
  intro v hv τ hτ
  obtain ⟨σ, he, hact⟩ := absolute_action_on_level (p := p) (n := n) (M := M)
    θ hon hv τ hτ (levelRoot_primitive F p n)
  have h : AlgEquiv.restrictNormalHom F σ = AlgEquiv.restrictNormalHom F τ := by
    rw [IsScalarTower.AlgEquiv.restrictNormalHom_comp_apply F M σ, he]
  have ht : ψ (τ.restrictNormal F) = θ σ := (congrArg ψ h.symm).trans (hres σ)
  rw [ht]
  exact hact

/-- On a faithful quotient, the absolute off-p hypotheses kill the local
symbol even when the larger field used at p is ramified. -/
theorem symbol_eq_one_of_absolute [IsGalois B Ω] {A : Type*} [CommGroup A]
    {p : Nat.Primes} {r : ℕ} (θ : Gal(Ω/B) →* A) (ψ : Gal(F/B) →* A)
    (hinj : Function.Injective ψ) (hres : ∀ σ : Gal(Ω/B), ψ (σ.restrictNormal F) = θ σ)
    (hexp : θ ^ (p.1 ^ r) = 1) (a : Bˣ) {v : HeightOneSpectrum (𝓞 B)}
    (hv : ¬ Above p v) (hoff : AbsoluteAwayAt θ a v) : ψ (symbol F a v) = 1 := by
  have : (centreIdeal F v).LiesOver v.asIdeal :=
    finitePlaceExtensionCentre_liesOver v (chosenFinitePlaceExtension (L := F) v)
  have haway : AwayAt ψ a v :=
    descend_away_at θ ψ hinj hres a v hoff (centreIdeal F v)
  refine character_eq_one_of_away ψ a hv haway (r := r) ?_
  obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (F := B) (K₁ := F) Ω (symbol F a v)
  have hs : ψ (symbol F a v) = θ σ := (congrArg ψ hσ.symm).trans (hres σ)
  rw [hs]
  exact DFunLike.congr_fun hexp σ

end Descent

variable [IsAlgClosure ℚ Ω]

/-- Orbit bound with absolute local hypotheses. B may be any number field
with its specified embedding into Ω, for instance B = F⟮b⟯ inside ℚbar. -/
theorem orbit_bound_of_absolute (p : Nat.Primes) (r : ℕ) (hp : 2 < p.1)
    (θ : Gal(Ω/B) →* (ZMod (p.1 ^ (r + 1)))ˣ)
    (ho : IsOpen (θ.ker : Set Gal(Ω/B))) (hexp : θ ^ (p.1 ^ r) = 1) (a : Bˣ)
    (ha : ∀ v : HeightOneSpectrum (𝓞 B), Above p v →
      HeightOneSpectrum.adicAbv B v ((a : B) - 1) < 1)
    (hoff : ∀ v : HeightOneSpectrum (𝓞 B), ¬ Above p v → AbsoluteAwayAt θ a v)
    (hon : AbsoluteOn p (r + 1) θ) :
    ‖(∏ σ : B →ₐ[ℚ] ℂ_[p.1], σ (a : B)) - 1‖ ≤ ‖(p.1 : ℂ_[p.1])‖ ^ (r + 1) := by
  have : IsScalarTower ℚ B Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : IsGalois B Ω := IsGalois.tower_top_of_isGalois ℚ B Ω
  let F := IntermediateField.fixedField θ.ker
  obtain ⟨hnf, hab, ψ, hinj, hres⟩ := descend_character θ ho
  have : NumberField F := hnf
  have : IsAbelianGalois B F := hab
  refine orbit_bound_of_quotient (F := F) p (r + 1) hp ψ a ha ?_ ?_
  · intro v hv
    exact symbol_eq_one_of_absolute (F := F) (p := p) (r := r) θ ψ hinj hres hexp a hv
      (hoff v hv)
  · exact onQuotient_of_absolute (F := F) (p := p) (n := r + 1) θ ψ hres hon

theorem norm_bound_of_absolute (p : Nat.Primes) (r : ℕ) (hp : 2 < p.1)
    (θ : Gal(Ω/B) →* (ZMod (p.1 ^ (r + 1)))ˣ)
    (ho : IsOpen (θ.ker : Set Gal(Ω/B))) (hexp : θ ^ (p.1 ^ r) = 1) (a : Bˣ)
    (ha : ∀ v : HeightOneSpectrum (𝓞 B), Above p v →
      HeightOneSpectrum.adicAbv B v ((a : B) - 1) < 1)
    (hoff : ∀ v : HeightOneSpectrum (𝓞 B), ¬ Above p v → AbsoluteAwayAt θ a v)
    (hon : AbsoluteOn p (r + 1) θ) :
    ‖(Algebra.norm ℚ (a : B) : ℚ_[p.1]) - 1‖ ≤ (p.1 : ℝ) ^ (-((r + 1 : ℕ) : ℤ)) := by
  rw [← norm_prod_embeddings_sub_one, ← norm_prime_pow]
  exact orbit_bound_of_absolute p r hp θ ho hexp a ha hoff hon

/-- The norm as a number in C_p, in the form used by the product over
orbits of simple extensions. The natural number p carries a primality fact. -/
theorem trace_bound_of_absolute {p : ℕ} [Fact p.Prime] (r : ℕ) (hp : 2 < p)
    [Algebra B (AlgebraicClosure ℚ)]
    (θ : Gal(AlgebraicClosure ℚ/B) →* (ZMod (p ^ (r + 1)))ˣ)
    (ho : IsOpen (θ.ker : Set Gal(AlgebraicClosure ℚ/B))) (hexp : θ ^ (p ^ r) = 1)
    (a : Bˣ)
    (ha : ∀ v : HeightOneSpectrum (𝓞 B), Above ⟨p, Fact.out⟩ v →
      HeightOneSpectrum.adicAbv B v ((a : B) - 1) < 1)
    (hoff : ∀ v : HeightOneSpectrum (𝓞 B), ¬ Above ⟨p, Fact.out⟩ v → AbsoluteAwayAt θ a v)
    (hon : AbsoluteOn ⟨p, Fact.out⟩ (r + 1) θ) :
    ‖algebraMap ℚ ℂ_[p] (Algebra.norm ℚ (a : B)) - 1‖ ≤ ‖(p : ℂ_[p])‖ ^ (r + 1) := by
  rw [Algebra.norm_eq_prod_embeddings ℚ ℂ_[p] (a : B)]
  exact orbit_bound_of_absolute ⟨p, Fact.out⟩ r hp θ ho hexp a ha hoff hon

/-- When θ = φ^(p-1), openness of ker φ and the totient identity supply
the two global assumptions. Only θ is tested on inertia. -/
theorem orbit_bound_of_absolute_ratio (p : Nat.Primes) (r : ℕ) (hp : 2 < p.1)
    (φ : Gal(Ω/B) →* (ZMod (p.1 ^ (r + 1)))ˣ)
    (ho : IsOpen (φ.ker : Set Gal(Ω/B))) (a : Bˣ)
    (ha : ∀ v : HeightOneSpectrum (𝓞 B), Above p v →
      HeightOneSpectrum.adicAbv B v ((a : B) - 1) < 1)
    (hoff : ∀ v : HeightOneSpectrum (𝓞 B), ¬ Above p v →
      AbsoluteAwayAt (φ ^ (p.1 - 1)) a v)
    (hon : AbsoluteOn p (r + 1) (φ ^ (p.1 - 1))) :
    ‖(∏ σ : B →ₐ[ℚ] ℂ_[p.1], σ (a : B)) - 1‖ ≤ ‖(p.1 : ℂ_[p.1])‖ ^ (r + 1) := by
  refine orbit_bound_of_absolute p r hp (φ ^ (p.1 - 1)) ?_ ?_ a ha hoff hon
  · refine Subgroup.isOpen_mono ?_ ho
    intro σ hσ
    change φ σ = 1 at hσ
    change (φ σ) ^ (p.1 - 1) = 1
    rw [hσ, one_pow]
  · apply MonoidHom.ext
    intro σ
    exact pow_pred_primary p.2 r (φ σ)

end ArtinProduct

end ArtinProductAbsolute

section ArtinDischarge

/-! The Artin law specialized to the absolute Galois action. -/

open MazurLine ArtinProduct
open scoped NumberField
namespace MazurQuotient

theorem absoluteLaw (p : ℕ) [hp : Fact p.Prime] : AbsoluteLaw p := by
  intro B _ _ _ r hl θ ho hexp a ha hoff hon
  refine trace_bound_of_absolute r hl θ ho hexp a ?_ ?_ ?_
  · exact principal_of_induced L ⟨p,hp.out⟩ a (fun _ _ i _ => ha i)
  · exact fun v hv => hoff v (residuePrime_ne_of_not_above (p := ⟨p,hp.out⟩) hv)
  · exact fun _ _ i _ => hon i

theorem DiskFamily.test_product {p : ℕ} [Fact p.Prime] {H : Test p}
    {F : Type} [Field F] [NumberField F] [Algebra F L]
    (d : DiskFamily F p) (hl : 11 ≤ p) (h : CMTest H) :
    (∏ σ : F →ₐ[ℚ] ℂ_[p], YapNorm.value (YapNorm.coleman H.series) ((d.s σ).q : ℂ_[p])) = 1 :=
  d.cm_prod_one hl (absoluteLaw p) h

end MazurQuotient

end ArtinDischarge
