import Conjectures.CenterManuscripts.MazurIsogenyOddIntegrality.LocalReciprocity
import Conjectures.EmberEdisonNumberTheory.SawinTotallyRealTowers.Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.Comparison
import Conjectures.EmberEdisonNumberTheory.SawinTotallyRealTowers.Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Rational
import Conjectures.EmberEdisonNumberTheory.SawinTotallyRealTowers.Nyll.ValuedFieldTheory.Valuation.AbsoluteValue.AlgebraicExtension.Core
import Conjectures.EmberEdisonNumberTheory.SawinTotallyRealTowers.Nyll.ClassFieldTheory.AlgebraicNumberTheory.Galois.CyclicPrimeSubextension

section ArtinProductLocal

/-!
From a local principal unit at every v | p to a principal unit after
taking the norm. The positive-power normalization and finite-place centre
use the Nyll absolute value API of N. Yamaguchi (goldbach-proofs).
-/

open scoped NumberField
open NumberField IsDedekindDomain AlgebraicNumberTheory.Valuations

noncomputable section

namespace ArtinProduct

scoped instance primeFact (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

variable {B : Type*} [Field B] [NumberField B]

/-- The fibre used by the idelic norm at the rational prime p. -/
def Above (p : Nat.Primes) (v : HeightOneSpectrum (𝓞 B)) : Prop :=
  finitePlaceBelow (K := ℚ) v = RayClass.rationalPrime p

theorem rational_lt_one_iff (p : Nat.Primes) (x : ℚ) :
    HeightOneSpectrum.adicAbv ℚ (RayClass.rationalPrime p) x < 1 ↔
      ‖(x : ℚ_[p.1])‖ < 1 := by
  let w := RayClass.rationalPrime p
  have hv : Rat.HeightOneSpectrum.primesEquiv w = p :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply p
  have hc : HeightOneSpectrum.adicAbv ℚ w x < 1 ↔ w.valuation ℚ x < 1 := by
    rw [HeightOneSpectrum.adicAbv_def]
    exact_mod_cast WithZeroMulInt.toNNReal_lt_one_iff (m := w.valuation ℚ x)
      (HeightOneSpectrum.one_lt_absNorm_nnreal w)
  have hval : Rat.padicValuation (Rat.HeightOneSpectrum.primesEquiv w).1 x =
      Rat.padicValuation p.1 x :=
    congrArg (fun q : Nat.Primes => Rat.padicValuation q.1 x) hv
  rw [hc, (Rat.HeightOneSpectrum.valuation_equiv_padicValuation w).lt_one_iff_lt_one, hval]
  by_cases hx : x = 0
  · simp [hx]
  have hxp : (x : ℚ_[p.1]) ≠ 0 := by exact_mod_cast hx
  have hp : (1 : ℝ) < p.1 := by exact_mod_cast p.2.one_lt
  change (if x = 0 then 0 else WithZero.exp (-padicValRat p.1 x)) < 1 ↔ _
  rw [if_neg hx, WithZero.exp_lt_one_iff, Padic.norm_eq_zpow_neg_valuation hxp,
    Padic.valuation_ratCast, zpow_lt_one_iff_right₀ hp]

/-- The open ball of any place above p restricts to the p-adic open ball. -/
theorem above_rat_lt_one {p : Nat.Primes} {v : HeightOneSpectrum (𝓞 B)}
    (hv : Above p v) (x : ℚ) :
    HeightOneSpectrum.adicAbv B v (algebraMap ℚ B x) < 1 ↔ ‖(x : ℚ_[p.1])‖ < 1 := by
  let w := RayClass.rationalPrime p
  let e := finitePlaceExtensionEquivAbove (K := ℚ) (L := B) w
  let V : {v : HeightOneSpectrum (𝓞 B) // finitePlaceBelow (K := ℚ) v = w} := ⟨v, hv⟩
  let u := e.symm V
  have he : finitePlaceExtensionCentre w u = v :=
    congrArg Subtype.val (e.apply_symm_apply V)
  have h := (finitePlaceExtension_isEquiv_adicAbv w u).lt_one_iff (x := algebraMap ℚ B x)
  rw [u.2 x, he] at h
  exact h.symm.trans (rational_lt_one_iff p x)

/-- A p-adic embedding determines an actual prime of B above p, with the
same open unit ball. No choice of uniformizers or ramification indices. -/
theorem exists_place_of_embedding (p : Nat.Primes) (σ : B →ₐ[ℚ] ℂ_[p.1]) :
    ∃ v : HeightOneSpectrum (𝓞 B), Above p v ∧
      ∀ x : B, ‖σ x‖ < 1 ↔ HeightOneSpectrum.adicAbv B v x < 1 := by
  let w := RayClass.rationalPrime p
  let u : AbsoluteValue B ℝ :=
    (NormedField.toAbsoluteValue ℂ_[p.1]).comp (f := σ.toRingHom) σ.injective
  let q : AbsoluteValue ℚ ℝ :=
    u.comp (f := algebraMap ℚ B) (algebraMap ℚ B).injective
  have hq : q.IsEquiv (HeightOneSpectrum.adicAbv ℚ w) := by
    apply AbsoluteValue.isEquiv_iff_lt_one_iff.mpr
    intro x
    change ‖σ (algebraMap ℚ B x)‖ < 1 ↔ _
    rw [σ.commutes, norm_rat]
    exact (rational_lt_one_iff p x).symm
  have hu : IsNonarchimedean (u : B → ℝ) := by
    intro x y
    change ‖σ (x + y)‖ ≤ max ‖σ x‖ ‖σ y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  obtain ⟨c, hc, heq⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp hq
  let u' : AbsoluteValueExtension (HeightOneSpectrum.adicAbv ℚ w) B :=
    ⟨u.nonarchimedeanRpow hu c hc, fun x => congrFun heq x⟩
  have he : u.IsEquiv u'.val := AbsoluteValue.isEquiv_nonarchimedeanRpow u hu c hc
  refine ⟨finitePlaceExtensionCentre w u', finitePlaceBelow_finitePlaceExtensionCentre w u', ?_⟩
  exact AbsoluteValue.isEquiv_iff_lt_one_iff.mp
    (he.trans (finitePlaceExtension_isEquiv_adicAbv w u'))

theorem norm_principal_of_places (p : Nat.Primes) {a : B}
    (ha : ∀ v : HeightOneSpectrum (𝓞 B), Above p v →
      HeightOneSpectrum.adicAbv B v (a - 1) < 1) :
    ‖(Algebra.norm ℚ a : ℚ_[p.1]) - 1‖ < 1 := by
  apply norm_principal_of_embeddings
  intro σ
  obtain ⟨v, hv, hσ⟩ := exists_place_of_embedding p σ
  have h := (hσ (a - 1)).mpr (ha v hv)
  rwa [map_sub, map_one] at h

end ArtinProduct

end
end ArtinProductLocal

section ArtinProductEmbedding

/-!
Realise a chosen extension above p by an embedding into C_p. Lift an
entire finite decomposition group using this single embedding. The
absolute-value conjugacy and restriction results are from Nyll.
-/

open scoped NumberField
open NumberField IsDedekindDomain AlgebraicNumberTheory.Valuations HilbertRamification

noncomputable section

namespace ArtinProduct

variable {B : Type*} [Field B] [NumberField B]
variable {Ω : Type*} [Field Ω] [CharZero Ω]

/-- The embedding and the place have the same open unit ball on B. -/
def Induces [Algebra B Ω] (p : Nat.Primes) (v : HeightOneSpectrum (𝓞 B))
    (i : Ω →ₐ[ℚ] ℂ_[p.1]) : Prop :=
  ∀ x : B, ‖i (algebraMap B Ω x)‖ < 1 ↔ HeightOneSpectrum.adicAbv B v x < 1

theorem Induces.on_integers [Algebra B Ω] {p : Nat.Primes} {v : HeightOneSpectrum (𝓞 B)}
    {i : Ω →ₐ[ℚ] ℂ_[p.1]} (hi : Induces p v i) (x : 𝓞 B) :
    ‖i (algebraMap B Ω (x : B))‖ < 1 ↔ x ∈ v.asIdeal := by
  rw [hi (x : B)]
  change HeightOneSpectrum.adicAbv B v (algebraMap (𝓞 B) B x) < 1 ↔ _
  rw [← FinitePlace.norm_embedding]
  exact FinitePlace.norm_lt_one_iff_mem (K := B) v x

variable [IsAlgClosure ℚ Ω]

/-- Normalize the pullback along a first embedding to agree with w on
the rationals, then conjugate the embedding. -/
theorem embedding_realizing (p : Nat.Primes) (w : AbsoluteValue Ω ℝ)
    (hw : ∀ x : ℚ, w (algebraMap ℚ Ω x) < 1 ↔ ‖(x : ℚ_[p.1])‖ < 1) :
    ∃ i : Ω →ₐ[ℚ] ℂ_[p.1],
      ((NormedField.toAbsoluteValue ℂ_[p.1]).comp (f := i.toRingHom) i.injective).IsEquiv w := by
  let j : Ω →ₐ[ℚ] ℂ_[p.1] := IsAlgClosed.lift
  let u := (NormedField.toAbsoluteValue ℂ_[p.1]).comp (f := j.toRingHom) j.injective
  let q := w.comp (f := algebraMap ℚ Ω) (algebraMap ℚ Ω).injective
  have hq : q.IsNontrivial := by
    have h : q (p.1 : ℚ) < 1 := (hw (p.1 : ℚ)).mpr (by
      rw [Rat.cast_natCast]
      exact Padic.norm_p_lt_one)
    exact ⟨p.1, by exact_mod_cast p.2.ne_zero, h.ne⟩
  have he : (u.comp (f := algebraMap ℚ Ω) (algebraMap ℚ Ω).injective).IsEquiv q := by
    apply AbsoluteValue.isEquiv_iff_lt_one_iff.mpr
    intro x
    change ‖j (algebraMap ℚ Ω x)‖ < 1 ↔ w (algebraMap ℚ Ω x) < 1
    rw [j.commutes, norm_rat, hw x]
  have hu : IsNonarchimedean (u : Ω → ℝ) := by
    intro x y
    change ‖j (x + y)‖ ≤ max ‖j x‖ ‖j y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  obtain ⟨c, hc, hpow⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp he
  let u' : AbsoluteValueExtension q Ω :=
    ⟨u.nonarchimedeanRpow hu c hc, fun x => congrFun hpow x⟩
  let w' : AbsoluteValueExtension q Ω := ⟨w, fun _ => rfl⟩
  obtain ⟨τ, hτ⟩ := absoluteValueConjugacy q hq u' w'
  refine ⟨j.comp τ.toAlgHom, AbsoluteValue.isEquiv_iff_exists_rpow_eq.mpr ⟨c, hc, ?_⟩⟩
  funext x
  exact (congrArg (fun t : AbsoluteValueExtension q Ω => t.val x) hτ).symm

variable [Algebra B Ω]

theorem embedding_over {p : Nat.Primes} {v : HeightOneSpectrum (𝓞 B)} (hv : Above p v)
    (w : AbsoluteValueExtension (HeightOneSpectrum.adicAbv B v) Ω) :
    ∃ i : Ω →ₐ[ℚ] ℂ_[p.1], Induces p v i ∧
      ∀ σ ∈ absoluteValueDecompositionGroup B w.val, ∀ x : Ω, ‖i (σ x)‖ = ‖i x‖ := by
  have : IsScalarTower ℚ B Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have hw (x : ℚ) : w.1 (algebraMap ℚ Ω x) < 1 ↔ ‖(x : ℚ_[p.1])‖ < 1 := by
    rw [IsScalarTower.algebraMap_apply ℚ B Ω, w.2]
    exact above_rat_lt_one hv x
  obtain ⟨i, hi⟩ := embedding_realizing p w.1 hw
  refine ⟨i, ?_, ?_⟩
  · intro x
    have h := hi.lt_one_iff (x := algebraMap B Ω x)
    rw [w.2] at h
    exact h
  · intro σ hσ x
    have hs := (mem_absoluteValueDecompositionGroup_iff_extensionConjugate_eq
      (HeightOneSpectrum.adicAbv B v) (RayClass.adicAbv_isNontrivial v) w σ).mp hσ
    exact (hi.eq_iff_eq (x := σ x) (y := x)).mpr
      (congrArg (fun t : AbsoluteValueExtension (HeightOneSpectrum.adicAbv B v) Ω => t.val x) hs)

/-- One i works for every τ in the chosen decomposition group at v.
Only M/B is finite. The lift preserves the actual norm induced by i. -/
theorem lift_decomposition (Ω : Type*) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra B Ω] (M : Type*) [Field M] [NumberField M] [Algebra B M] [IsGalois B M]
    [Algebra M Ω] [IsScalarTower B M Ω]
    {p : Nat.Primes} {v : HeightOneSpectrum (𝓞 B)} (hv : Above p v) :
    ∃ i : Ω →ₐ[ℚ] ℂ_[p.1], Induces p v i ∧
      ∀ τ ∈ finitePlaceDecompositionGroup (K := B) (L := M) v,
        ∃ σ : Gal(Ω/B), AlgEquiv.restrictNormalHom M σ = τ ∧
          ∀ x : Ω, ‖i (σ x)‖ = ‖i x‖ := by
  have : IsScalarTower ℚ B Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : IsGalois B Ω := IsGalois.tower_top_of_isGalois ℚ B Ω
  have : IsGalois M Ω := IsGalois.tower_top_of_isGalois B M Ω
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed ℚ
  let b := HeightOneSpectrum.adicAbv B v
  have hb : b.IsNontrivial := RayClass.adicAbv_isNontrivial v
  let u := chosenFinitePlaceExtension (L := M) v
  let w : AbsoluteValueExtension b Ω :=
    AbsoluteValueExtension.extendToAlgebraicallyClosed b hb u
  have he : w.1.comp (f := algebraMap M Ω) (algebraMap M Ω).injective = u.1 := by
    ext x
    exact AbsoluteValueExtension.extendToAlgebraicallyClosed_algebraMap (Ω := Ω) b hb u x
  obtain ⟨i, hi, hiso⟩ := embedding_over hv w
  refine ⟨i, hi, ?_⟩
  intro τ hτ
  have hmem : τ ∈ (absoluteValueDecompositionGroup B w.1).map
      (AlgEquiv.restrictNormalHom (F := B) (K₁ := Ω) M) := by
    rw [absoluteValueDecompositionGroup_map_restrictNormalHom (M := M) b hb w, he]
    exact hτ
  obtain ⟨σ, hσ, hres⟩ := hmem
  exact ⟨σ, hres, hiso σ hσ⟩

end ArtinProduct

end
end ArtinProductEmbedding

section ArtinProductAbsoluteOn

/-!
The p-adic input on the algebraic closure. The comparison only needs
to be supplied for elements preserving the norm at the given embedding.
-/

open scoped NumberField
open NumberField IsDedekindDomain

namespace ArtinProduct

variable {B Ω : Type*} [Field B] [NumberField B] [Field Ω] [CharZero Ω] [Algebra B Ω]

/-- Action of σ^(p-1) on the p^n-th roots in Ω, expressed by θ σ. -/
def AbsoluteOn (p : Nat.Primes) (n : ℕ) (θ : Gal(Ω/B) →* (ZMod (p.1 ^ n))ˣ) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 B), Above p v →
    ∀ i : Ω →ₐ[ℚ] ℂ_[p.1], Induces p v i →
      ∀ σ : Gal(Ω/B), (∀ x : Ω, ‖i (σ x)‖ = ‖i x‖) →
        ∀ ζ : Ω, IsPrimitiveRoot ζ (p.1 ^ n) →
          (σ ^ (p.1 - 1)) ζ = ζ ^ (θ σ).val.val

/-- One primitive root can be used for the comparison at each embedding.
Its choice can depend on the embedding and on σ. -/
theorem AbsoluteOn.of_one_root {p : Nat.Primes} {n : ℕ}
    {θ : Gal(Ω/B) →* (ZMod (p.1 ^ n))ˣ}
    (h : ∀ v : HeightOneSpectrum (𝓞 B), Above p v →
      ∀ i : Ω →ₐ[ℚ] ℂ_[p.1], Induces p v i →
        ∀ σ : Gal(Ω/B), (∀ x : Ω, ‖i (σ x)‖ = ‖i x‖) →
          ∃ ζ : Ω, IsPrimitiveRoot ζ (p.1 ^ n) ∧
            (σ ^ (p.1 - 1)) ζ = ζ ^ (θ σ).val.val) :
    AbsoluteOn p n θ := by
  have : NeZero (p.1 ^ n) := ⟨(pow_pos p.2.pos n).ne'⟩
  intro v hv i hi σ hσ ξ hξ
  obtain ⟨ζ, hζ, he⟩ := h v hv i hi σ hσ
  obtain ⟨k, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hξ.pow_eq_one
  rw [map_pow, he, pow_right_comm]

variable [IsAlgClosure ℚ Ω]

/-- Convert the principal-unit test on embeddings into the test at
each prime. The existence of an inducing embedding is proved above. -/
theorem principal_of_induced (Ω : Type*) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
    [Algebra B Ω] (p : Nat.Primes) (a : Bˣ)
    (h : ∀ v : HeightOneSpectrum (𝓞 B), Above p v →
      ∀ i : Ω →ₐ[ℚ] ℂ_[p.1], Induces p v i → ‖i (algebraMap B Ω (a : B)) - 1‖ < 1)
    (v : HeightOneSpectrum (𝓞 B)) (hv : Above p v) :
    HeightOneSpectrum.adicAbv B v ((a : B) - 1) < 1 := by
  obtain ⟨i, hi, _⟩ := lift_decomposition Ω B hv
  apply (hi ((a : B) - 1)).mp
  simpa only [map_sub, map_one] using h v hv i hi

/-- The local action on any finite Galois level. The lift σ projects
to τ and evaluates the original absolute character. -/
theorem absolute_action_on_level {p : Nat.Primes} {n : ℕ}
    (θ : Gal(Ω/B) →* (ZMod (p.1 ^ n))ˣ) (hon : AbsoluteOn p n θ)
    {M : Type*} [Field M] [NumberField M] [Algebra B M] [IsGalois B M]
    [Algebra M Ω] [IsScalarTower B M Ω]
    {v : HeightOneSpectrum (𝓞 B)} (hv : Above p v) (τ : Gal(M/B))
    (hτ : τ ∈ finitePlaceDecompositionGroup (K := B) (L := M) v)
    {ζ : M} (hζ : IsPrimitiveRoot ζ (p.1 ^ n)) :
    ∃ σ : Gal(Ω/B), AlgEquiv.restrictNormalHom M σ = τ ∧
      (τ ^ (p.1 - 1)) ζ = ζ ^ (θ σ).val.val := by
  obtain ⟨i, hi, hlift⟩ := lift_decomposition Ω M hv
  obtain ⟨σ, he, hσ⟩ := hlift τ hτ
  refine ⟨σ, he, ?_⟩
  have h := hon v hv i hi σ hσ _ (hζ.map_of_injective (algebraMap M Ω).injective)
  apply (algebraMap M Ω).injective
  rw [← he, ← map_pow (AlgEquiv.restrictNormalHom (F := B) (K₁ := Ω) M),
    map_pow (algebraMap M Ω)]
  exact (AlgEquiv.restrictNormal_commutes (σ ^ (p.1 - 1)) M ζ).trans h

end ArtinProduct

end ArtinProductAbsoluteOn
