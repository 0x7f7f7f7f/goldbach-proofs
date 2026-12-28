import Mathlib
import Conjectures.Goldbach.Bsd386Dispersion.Volume122
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.GraphStart, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed to keep this proof compatible with other developments. -/
open CurveBSD CurveBSD.BSD CurveBSD.BSD.Common

namespace DeltaShadowAngles
-- Adapted from OpenAI math, commit 0364b3e06d1c3b91010358658966a9ae79491f15.
-- Revised for v4.36 and integrated with the community CurveBSD development.
abbrev OgpKind {A : Sort _} (_ : A) := A
-- BSDSpec.Abelian.StatementsAbelianEuler
section
section
noncomputable section
namespace CurveBSD.BSDSpec.Abelian
variable {R S : Type} [CommRing R] [CommRing S] {K : Type} [Field K]
abbrev Galois (K : Type) [Field K] := Gal(AlgebraicClosure K/K)
open NumberField
abbrev FinitePrime (K : Type) [Field K] [NumberField K] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 K)
abbrev EulerProduct (K : Type) [Field K] [NumberField K] := FinitePrime K → Polynomial ℂ
section
variable [NumberField K]
def q (v : FinitePrime K) : ℕ := v.asIdeal.absNorm
structure Prolong (v : FinitePrime K) where
  abs : AbsoluteValue (AlgebraicClosure K) ℝ
  nonarch : IsNonarchimedean abs
  above (x : K) : abs (algebraMap _ _ x) ≤ 1 ↔ (v.valuation K) x ≤ 1
  normalization : ∀ p : Nat.Primes, p.val ∣ q v → abs p.val = (p.val : ℝ)⁻¹
namespace Prolong
variable {v : FinitePrime K} (w : Prolong v)
def Decomposition (σ : Galois K) : Prop := ∀ x, w.abs (σ x) = w.abs x
def Inertia (σ : Galois K) : Prop :=
  w.Decomposition σ ∧ ∀ x, w.abs x ≤ 1 → w.abs (σ x - x) < 1
def Arithmetic (σ : Galois K) : Prop :=
  w.Decomposition σ ∧ ∀ x, w.abs x ≤ 1 → w.abs (σ x - x ^ q v) < 1
end Prolong
def IsFactor (v : FinitePrime K)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Galois K → Module.End ℂ V) (D : Polynomial ℂ) : Prop :=
  ∃ _ : FiniteDimensional ℂ V,
  ∀ (w : Prolong v) (φ : Galois K), w.Arithmetic φ →
    ∃ (W : Submodule ℂ V) (f : Module.End ℂ W),
      (∀ x, x ∈ W ↔ ∀ σ, w.Inertia σ → ρ σ x = x) ∧
      (∀ x : W, (f x : V) = ρ (φ⁻¹) x) ∧
      D = f.charpoly.reverse
end
end CurveBSD.BSDSpec.Abelian
end
end
end
-- BSDSpec.Trace.TraceFrame
section
noncomputable section
namespace CurveBSD.BSDSpec.Trace
open Abelian
structure Frame (K : Type) [Field K] [NumberField K] where
  V : Type
  index : V ≃ FinitePrime K
  q : V → ℕ
  p : V → Nat.Primes
  prolong (v : V) : Prolong (index v)
  frob : V → Galois K
  decomp : V → Subgroup (Galois K)
  inertia : V → Subgroup (Galois K)
  q_eq (v : V) : q v = Abelian.q (index v)
  p_dvd (v : V) : (p v).val ∣ q v
  arithmetic (v : V) : (prolong v).Arithmetic (frob v)
  mem_decomp (v : V) (σ) : σ ∈ decomp v ↔ (prolong v).Decomposition σ
  mem_inertia (v : V) (σ) : σ ∈ inertia v ↔ (prolong v).Inertia σ
abbrev Framing := (K : Type) → [Field K] → [NumberField K] → Frame K
def cyclo (K : Type) [Field K] (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] :
    Galois K →* ℂ :=
  let χ := (cyclotomicCharacter (AlgebraicClosure K) ℓ.val).comp
    (MulSemiringAction.toRingAut (Galois K) (AlgebraicClosure K))
  let i := (algebraMap ℚ_[ℓ] ℂ).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])
  i.toMonoidHom.comp ((Units.coeHom ℤ_[ℓ]).comp χ)
end CurveBSD.BSDSpec.Trace
end
end
-- BSDSpec.Trace.Weak
section
section
namespace CurveBSD.BSDSpec.Trace
open scoped BSDSpec.Abelian
def Weak (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] {X : Type*} [TopologicalSpace X]
    (c : X → ℂ) : Prop :=
  ∀ f : ℂ →ₗ[ℚ_[ℓ]] ℚ_[ℓ], Continuous (fun x => f (c x))
end CurveBSD.BSDSpec.Trace
end
end
-- BSDSpec.Trace.Template
section
noncomputable section
namespace CurveBSD.BSDSpec.Trace
open Abelian NumberField
def translates {Γ : Type} [Group Γ] (c : Γ → ℂ) : Submodule ℂ (Γ → ℂ) :=
  Submodule.span ℂ (Set.range (fun g h => c (g * h)))
structure Template (ℓ : Nat.Primes) (Γ E : Type)
    [Algebra ℚ_[ℓ] ℂ] [Group Γ] [TopologicalSpace Γ] [Field E] [NumberField E] where
  c : Γ → ℂ
  χ : Γ → ℂ
  ι : E →+* ℂ
  ιℓ : E →+* ℂ
  α : InfinitePlace E → ℝ
  bound : ℝ
  central (g h) : c (g * h) = c (h * g)
  weak : Weak ℓ c
  rank_finite : Module.Finite ℂ (translates c)
  excludes (n : ℕ) : χ ^ n ∉ translates c
  nonneg (j) : 0 ≤ α j
  bound_nonneg : 0 ≤ bound
variable {ℓ : Nat.Primes} {Γ E : Type}
    [Algebra ℚ_[ℓ] ℂ] [Group Γ] [TopologicalSpace Γ] [Field E] [NumberField E]
namespace Template
variable (T : Template ℓ Γ E)
def star : InfinitePlace E := InfinitePlace.mk T.ι
def weight : ℝ := T.α T.star
def rank : ℕ := Module.finrank ℂ (translates T.c)
def A : ℝ := ∑ j : InfinitePlace E, j.mult * T.α j
def Z : ℝ := T.rank * T.A
end Template
structure Run (F : Frame ℚ) (T : Template ℓ Γ E) where
  bad : Finset F.V
  π : Galois ℚ →* Γ
  val : F.V → 𝓞 E
  onto : Function.Surjective π
  cont : Continuous π
  cyclo (g) : T.χ (π g) = cyclo ℚ ℓ g
  small : ∀ v ∉ bad, F.p v ≠ ℓ
  unram : ∀ v ∉ bad, ∀ i ∈ F.inertia v, ∀ g, T.c (π (i * g)) = T.c (π g)
  frob : ∀ v ∉ bad, T.ιℓ (val v : E) = T.c (π (F.frob v))
  growth (v) (j : InfinitePlace E) : j (val v : E) ≤ T.bound * (F.q v : ℝ) ^ T.α j
  zero : ∀ v ∈ bad, val v = 0
def Run.atPlace {F : Frame ℚ} {T : Template ℓ Γ E}
    (r : Run F T) (v : F.V) : ℂ :=
  T.ι (r.val v : E)
end CurveBSD.BSDSpec.Trace
end
end
-- BSD.Partition
section
noncomputable section
namespace CurveBSD.BSD
section Lemmas
open UniformSpace
variable {K L F E A : Type*} [Field K] [Field L] [Algebra K L]
  [NormedField F] [NormedField E] [NormedField A] [Algebra K F]
  [NormedAlgebra F E] [NormedAlgebra F A] [IsAlgClosed A] [Algebra.IsAlgebraic F E]
end Lemmas
open scoped LocalNorm PlaceNorm
variable {K : Type} [Field K] [NumberField K] [Places K]
  {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]
namespace Place
variable (v : Place K)
namespace IsCompletionTower
variable {v} {w : Place L} [NormedAlgebra v.Completion w.Completion]
variable (h : v.IsCompletionTower w)
include h
end IsCompletionTower
end Place
namespace FPlace
variable (v : FPlace K)
lemma mem_decomp_iff {σ : GalAbs K} :
    σ ∈ v.decomp ↔ ∀ x, v.absClosure (σ x) = v.absClosure x :=
  (Place.finite v).mem_decomp_iff
end FPlace
namespace IPlace
variable (v : IPlace K)
end IPlace
end CurveBSD.BSD
end
end
-- BSDSpec.Abelian.Factor
section
section
noncomputable section
namespace CurveBSD.BSDSpec.Abelian
open BSD BSD.Common
variable {K : Type} [Field K] [NumberField K] [Places K]
namespace Prolong
variable (v : FPlace K)
lemma q_eq : q v.toPrime = v.q := v.q_eq.symm
lemma dvd_q_iff (ℓ : Nat.Primes) : ℓ.val ∣ q v.toPrime ↔ ℓ = v.p := by
  rw [q_eq, v.q_eq_p_pow]
  constructor
  · intro h
    exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq ℓ.2 v.p.2).mp (ℓ.2.dvd_of_dvd_pow h))
  · rintro rfl
    exact dvd_pow_self _ (v.inertiaDeg_pos ℚ).ne'
open scoped LocalNorm in
def canon : Prolong v.toPrime where
  abs := v.absClosure
  nonarch := by
    intro x y
    simp only [v.absClosure_apply, map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  above x := by
    rw [v.absClosure_algebraMap]
    exact v.norm_le_one_iff x
  normalization p hp := ((dvd_q_iff v p).mp hp).symm ▸ v.absClosure_p
variable (w : Prolong v.toPrime)
lemma conjugate_finite {L : Type} [Field L] [NumberField L] [Places L] [Algebra K L]
    (i : L →ₐ[K] AlgebraicClosure K) :
    ∃ σ : GalAbs K, ∀ x, w.abs (i x) = v.absClosure (σ (i x)) := by
  obtain ⟨u, hu⟩ := FPlace.exists_abs
    (w.abs.comp i.toRingHom.injective)
    (by
      intro x y
      change w.abs (i (x+y)) ≤ _
      rw [map_add]; exact w.nonarch _ _)
    v.p (by
      change w.abs (i _) = _
      rw [map_natCast]; exact w.normalization v.p ((dvd_q_iff _ _).mpr rfl))
  have H (x) : u.abs x = w.abs (i x) := DFunLike.congr_fun hu x
  have Hle (x : K) : (u.below K).abs x ≤ 1 ↔ v.abs x ≤ 1 := by
    rw [← u.abs_algebraMap, H, i.commutes, w.above]
    exact (v.norm_le_one_iff x).symm
  have Hlt (x : K) : (u.below K).abs x < 1 ↔ v.abs x < 1 := by
    by_cases hx : x = 0
    · simp [hx]
    rw [← one_lt_inv₀ ((u.below K).abs.pos hx), ← one_lt_inv₀ (v.abs.pos hx),
      ← map_inv₀, ← map_inv₀, ← not_le, Hle, not_le]
  obtain ⟨j,hj⟩ := v.exists_over (w := u) (by
    apply FPlace.asIdeal_injective
    ext x
    rw [← FPlace.abs_lt_one_iff_mem, ← FPlace.abs_lt_one_iff_mem, Hlt])
  obtain ⟨σ,e⟩ := exists_gal_postcomp i j
  exact ⟨σ, fun x => by rw [e, ← H, ← hj, v.abs_over]⟩
open Set in
lemma conjugate : ∃ σ : GalAbs K, ∀ x, w.abs x = v.absClosure (σ x) := by
  let T (x) := {σ : GalAbs K | w.abs x = v.absClosure (σ x)}
  have hc (x) : IsClosed (T x) := by
    let : TopologicalSpace (AlgebraicClosure K) := ⊥
    have : DiscreteTopology (AlgebraicClosure K) := ⟨rfl⟩
    exact isClosed_eq continuous_const
      ((continuous_of_discreteTopology (f := v.absClosure)).comp (gal_continuous_eval x))
  have hf (s : Finset _) : (univ ∩ ⋂ x ∈ s, T x).Nonempty := by
    let L := IntermediateField.adjoin K (s : Set (AlgebraicClosure K))
    have : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin
      (fun x _ => Algebra.IsIntegral.isIntegral x)
    let := NumberField.of_module_finite K L
    obtain ⟨σ,h⟩ := conjugate_finite v w L.val
    exact ⟨σ,trivial,mem_iInter₂.mpr fun x hx =>
      h ⟨x,IntermediateField.subset_adjoin K _ hx⟩⟩
  obtain ⟨σ,_,h⟩ := isCompact_univ.inter_iInter_nonempty T hc hf
  exact ⟨σ,mem_iInter.mp h⟩
section
variable {σ : GalAbs K} (h : ∀ x, w.abs x = v.absClosure (σ x)) (τ : GalAbs K)
include h
lemma decomposition_iff :
    w.Decomposition τ ↔ σ * τ * σ⁻¹ ∈ v.decomp := by
  conv_rhs => rw [CurveBSD.BSD.FPlace.mem_decomp_iff v, Function.Surjective.forall σ.surjective]
  simp [Decomposition, h]
lemma inertia_iff :
    w.Inertia τ ↔ σ * τ * σ⁻¹ ∈ v.inertia := by
  rw [Inertia, decomposition_iff v w h, v.mem_inertia_iff]
  apply and_congr_right
  intro _
  conv_rhs => rw [Function.Surjective.forall σ.surjective]
  simp [h]
lemma arithmetic_iff :
    w.Arithmetic τ ↔ σ * τ * σ⁻¹ * v.arithFrob⁻¹ ∈ v.inertia := by
  have h' := v.mul_arithFrob_pow_inv_mem_iff (σ * τ * σ⁻¹) 1
  simp only [pow_one] at h'
  rw [Arithmetic, decomposition_iff v w h, h', q_eq]
  apply and_congr_right
  intro _
  conv_rhs => rw [Function.Surjective.forall σ.surjective]
  simp [h]
end
lemma exists_arithmetic : ∃ τ, w.Arithmetic τ := by
  obtain ⟨σ,h⟩ := conjugate v w
  refine ⟨σ⁻¹ * v.arithFrob * σ, (arithmetic_iff v w h _).mpr ?_⟩
  convert v.inertia.one_mem using 1
  group
lemma canon_arithmetic : (canon v).Arithmetic v.arithFrob :=
  (arithmetic_iff v _ (σ := 1) (fun _ => rfl) _).mpr (by simp)
lemma canon_inertia (τ) : (canon v).Inertia τ ↔ τ ∈ v.inertia := by
  rw [inertia_iff v _ (σ := 1) (fun _ => rfl)]
  simp
end Prolong
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (v : FPlace K) (ρ : Representation ℂ (GalAbs K) V)
theorem isFactor_canon :
    IsFactor v.toPrime ρ (frobPoly true ρ v).reverse := by
  refine ⟨inferInstance, ?_⟩
  intro w τ hτ
  obtain ⟨σ,h⟩ := Prolong.conjugate v w
  let W := (inertiaSpace ρ v.inertia).comap (ρ σ)
  let e : V ≃ₗ[ℂ] V :=
    { ρ σ with invFun := ρ (σ⁻¹), left_inv := ρ.inv_self_apply σ, right_inv := ρ.self_inv_apply σ }
  let f : W ≃ₗ[ℂ] inertiaSpace ρ v.inertia := e.ofSubmodule' _
  refine ⟨W, f.symm.conj (frobOp true ρ v), ?_, ?_, ?_⟩
  · intro x
    rw [Submodule.mem_comap, mem_inertiaSpace]
    simp_rw [Prolong.inertia_iff v w h]
    conv_lhs => rw [Function.Surjective.forall (MulAut.conj σ).surjective]
    simp only [MulAut.conj_apply, map_mul, Module.End.mul_apply, Representation.inv_self_apply]
    have hi : Function.Injective (ρ σ) := e.injective
    simp [hi.eq_iff]
  · intro x
    rw [Prolong.arithmetic_iff v w h] at hτ
    have he := (mem_inertiaSpace _ _).mp x.prop _ hτ
    simp only [map_mul, Module.End.mul_apply] at he
    apply e.injective at he
    exact (ρ.inv_self_apply τ _).symm.trans (congrArg (ρ (τ⁻¹)) he)
  · rw [LinearEquiv.charpoly_conj, frobPoly_eq]
theorem isFactor_iff (D : Polynomial ℂ) :
    IsFactor v.toPrime ρ D ↔ D = (frobPoly true ρ v).reverse := by
  refine ⟨fun h => ?_, fun h => h.symm ▸ isFactor_canon v ρ⟩
  obtain ⟨_,h⟩ := h
  obtain ⟨W,f,hW,hf,e⟩ := h _ _ (Prolong.canon_arithmetic v)
  have : W = inertiaSpace ρ v.inertia := by
    ext; simp [hW, Prolong.canon_inertia]
  subst W
  have he : f = frobOp true ρ v := LinearMap.ext fun x => Subtype.ext (hf x)
  rw [e, he, frobPoly_eq]
end CurveBSD.BSDSpec.Abelian
end
end
end
-- BSD.Common.ByPlace
section
section
noncomputable section
namespace CurveBSD.BSD.Common
open scoped BSD.LocalNorm ComplexConjugate
section Restrict
variable {K : Type*} [Field K] [CharZero K]
variable (n : ℕ) [NeZero n]
variable {L : Type*} [Field L] [CharZero L] [Algebra K L]
variable (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L)
end Restrict
variable {K : Type} [Field K] [NumberField K] [Places K]
section Infinite
variable (v : IPlace K)
end Infinite
section Ultra
variable {E : Type*} [NormedField E] [IsUltrametricDist E] {n : ℕ} [NeZero n]
end Ultra
section Local
variable {F : Type*} [NontriviallyNormedField F] [LocalFld F]
variable {n : ℕ} [NeZero n] {g : GalAbs F}
theorem cyc_localInertia {ℓ : Nat.Primes} (hℓ : ‖(ℓ.val : F)‖ = 1) (hg : g ∈ localInertia F) :
    cyc F ℓ g = 1 := by
  apply Units.ext
  simpa using cyc_local_power hℓ 1 (g := g) fun x hx ↦ by rw [pow_one]; exact hg x hx
end Local
section Finite
variable (v : FPlace K)
theorem cyc_inertia {ℓ : Nat.Primes} (hℓ : v.p ≠ ℓ) {g : GalAbs K}
    (hg : g ∈ v.inertia) :
    cyc K ℓ g = 1 := by
  obtain ⟨x,hx,rfl⟩ := hg
  exact (cyc_loc v ℓ x).trans (cyc_localInertia (norm_prime_one v hℓ) hx)
end Finite
end CurveBSD.BSD.Common
end
end
end
-- BSDSpec.Trace.TracePlusFrame
section
noncomputable section
namespace CurveBSD.BSDSpec.Trace
open Abelian BSD BSD.Common
abbrev standard (K : Type) [Field K] [NumberField K] [Places K] : Frame K where
  V := FPlace K
  index := { FPlace.equivPrime with toFun := FPlace.toPrime }
  q := FPlace.q
  p := FPlace.p
  prolong := Prolong.canon
  frob := FPlace.arithFrob
  decomp := FPlace.decomp
  inertia := FPlace.inertia
  q_eq v := v.q_eq
  p_dvd v := v.q_eq.symm ▸ (Prolong.dvd_q_iff v v.p).mpr rfl
  arithmetic := Prolong.canon_arithmetic
  mem_decomp v σ := by
    rw [Prolong.decomposition_iff v (Prolong.canon v) (σ := 1) (fun _ => rfl)]
    simp
  mem_inertia v σ := (Prolong.canon_inertia v σ).symm
private structure NFKey where
  K : Type
  [fieldK : Field K]
  [nf : NumberField K]
private noncomputable def chosen :
    {f : (k : NFKey) → @Places k.K k.fieldK k.nf //
      f ⟨ℚ⟩ = (inferInstance : Places ℚ)} := by
  classical
  refine ⟨Function.update (β := fun t : NFKey => @Places t.K t.fieldK t.nf)
    (fun t => @Places.canonical t.K t.fieldK t.nf) ⟨ℚ⟩
    (show Places ℚ from inferInstance), ?_⟩
  rw [Function.update_self]
abbrev choices (K : Type) [Field K] [NumberField K] : Places K :=
  chosen.1 ⟨K⟩
section
theorem choices_rat : choices ℚ = (inferInstance : Places ℚ) :=
  chosen.2
def canonical : Framing :=
  fun K _ _ => @standard K _ _ (choices K)
theorem canonical_rat : canonical ℚ = standard ℚ :=
  congrArg (@standard ℚ _ _) choices_rat
section
variable {K L : Type} [Field K] [Field L] (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ]
theorem cyclo_apply (σ : Galois K) :
    cyclo K ℓ σ = algebraMap ℚ_[ℓ] ℂ (cyc K ℓ σ).val := rfl
theorem cyclo_restrict [CharZero K] [CharZero L] [Algebra K L]
    (i : AlgebraicClosure K →ₐ[K] AlgebraicClosure L) (σ : Galois L) :
    cyclo K ℓ (GalAbs.restrict i σ) = cyclo L ℓ σ := by
  rw [cyclo_apply, cyclo_apply, cyc_galRestrict]
variable [NumberField K] [Places K] {ℓ}
theorem cyclo_frob (v : FPlace K) (h : v.p ≠ ℓ) :
    cyclo K ℓ v.arithFrob = v.q := by
  rw [cyclo_apply, cyc_arithFrob v h]
  simp
theorem cyclo_inertia (v : FPlace K) (h : v.p ≠ ℓ) {σ} (hσ : σ ∈ v.inertia) :
    cyclo K ℓ σ = 1 := by
  rw [cyclo_apply, cyc_inertia v h hσ]
  simp
end
theorem cyclo_weak (K : Type) [Field K] (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] :
    Weak ℓ (cyclo K ℓ) := by
  intro f
  have h (σ : Galois K) :
      f (cyclo K ℓ σ) = ((cyc K ℓ σ).val : ℚ_[ℓ]) • f 1 := by
    rw [← f.map_smul, Algebra.smul_def, mul_one, cyclo_apply]
  simp_rw [h]
  have hc : Continuous (fun x : ℤ_[ℓ] => (x : ℚ_[ℓ])) := continuous_subtype_val
  exact (hc.comp
    (Units.continuous_val.comp (cyc_continuous K ℓ))).smul continuous_const
end
end CurveBSD.BSDSpec.Trace
end
end
-- BSDSpec.Trace.Setup
section
noncomputable section
namespace CurveBSD.BSDSpec.Trace
open Abelian NumberField
variable {ℓ : Nat.Primes} {Γ E : Type}
    [Algebra ℚ_[ℓ] ℂ] [Group Γ] [TopologicalSpace Γ] [Field E] [NumberField E]
namespace Template
variable (T : Template ℓ Γ E)
def real : Prop := T.star.IsReal
def d : ℝ := T.star.mult
lemma weight_nonneg : 0 ≤ T.weight := T.nonneg _
lemma A_nonneg : 0 ≤ T.A :=
  Finset.sum_nonneg (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (T.nonneg _))
lemma Z_nonneg : 0 ≤ T.Z := mul_nonneg (Nat.cast_nonneg _) T.A_nonneg
lemma d_one (h : T.real) : T.d = 1 := by
  unfold real at h
  rw [d, InfinitePlace.mult, ite_eq_left h, Nat.cast_one]
lemma d_two (h : ¬ T.real) : T.d = 2 := by
  unfold real at h
  rw [d, InfinitePlace.mult, ite_eq_right h, Nat.cast_ofNat]
lemma d_pos : 0 < T.d :=
  Nat.cast_pos.mpr InfinitePlace.mult_pos
lemma rank_pos (h : T.c ≠ 0) : 0 < T.rank := by
  have hc : T.c ∈ translates T.c :=
    Submodule.subset_span ⟨1, funext fun g => congrArg _ (one_mul g)⟩
  let := T.rank_finite
  let : Nontrivial (translates T.c) :=
    ⟨⟨⟨_,hc⟩, 0, fun he => h (congrArg Subtype.val he)⟩⟩
  exact Module.finrank_pos
lemma im (h : T.real) (x : E) : (T.ι x).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← ComplexEmbedding.conjugate_coe_eq]
  rw [ComplexEmbedding.isReal_iff.mp (InfinitePlace.isReal_of_mk_isReal h)]
end Template
namespace Run
variable {F : Frame ℚ} {T : Template ℓ Γ E} (r : Run F T)
def cost : ℝ := ∑ v ∈ r.bad, Real.log (F.q v)
lemma atPlace_bound (v : F.V) :
    ‖r.atPlace v‖ ≤ T.bound * (F.q v : ℝ) ^ T.weight :=
  r.growth v T.star
lemma atPlace_zero (h : T.c = 0) (v : F.V) :
    r.atPlace v = 0 := by
  have : (r.val v : E) = 0 := by
    by_cases hv : v ∈ r.bad
    · simp [r.zero v hv]
    · apply T.ιℓ.injective
      rw [r.frob v hv, h, Pi.zero_apply, map_zero]
  rw [atPlace, this, map_zero]
end Run
end CurveBSD.BSDSpec.Trace
end
end
-- BSDSpec.Trace.Sums.Seq
section
noncomputable section
namespace CurveBSD.BSDSpec.Trace.Sums
open Set Real MeasureTheory
def aggregate {ι : Type*} (q : ι → ℕ) (c : ι → ℂ) (n : ℕ) : ℂ :=
  ∑ᶠ v ∈ {v | q v = n}, c v
def Growth (d : ℕ → ℂ) (α : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ n, 2 ≤ n → ‖d n‖ ≤ C * (n : ℝ) ^ α
def logAt (X : ℝ) (n : ℕ) : ℝ := log ((n : ℝ) / X)
def weight (n : ℕ) : ℝ := log n / (n : ℝ)
def test (d : ℕ → ℂ) (X : ℝ) (ψ : ℝ → ℂ) : ℂ :=
  ∑ᶠ n ∈ Ici 2, (weight n : ℂ) * d n * ψ (logAt X n)
def Mild (d : ℕ → ℂ) (α : ℝ) : Prop :=
  ∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε →
  ∃ k : ℕ, ∃ C > (0 : ℝ), ∀ X : ℝ, 2 ≤ X →
    ∀ ψ : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → Function.support ψ ⊆ K →
      ∀ R : ℝ, 0 ≤ R → (∀ j ≤ k, ∀ t, ‖iteratedDeriv j ψ t‖ ≤ R) →
        ‖test d X ψ‖ ≤ C * X ^ (α - 1/2 + ε) * R
def L (d : ℕ → ℂ) (r : ℝ) (M : ℂ) (X : ℝ) (ψ : ℝ → ℂ) : ℂ :=
  test d X ψ - M * (↑(X ^ r) : ℂ) * ∫ t : ℝ, (Real.exp (r*t) : ℂ) * ψ t
def S (d : ℕ → ℂ) (r : ℝ) (M : ℂ) (X : ℝ) : ℂ :=
  (∑ᶠ n ∈ {n : ℕ | 2 ≤ n ∧ (n : ℝ) ≤ X}, (Real.log n : ℂ) * d n) -
    M * (↑(X ^ (r+1) / (r+1)) : ℂ)
def l2 (g : ℝ → ℂ) (μ : Measure ℝ := volume) : ℝ := √(∫ t, ‖g t‖^2 ∂μ)
def B (Z : ℝ) := (Z+1)/2
def maxBeta (Z : ℝ) := min (Z/2) 1
def Varies (d : ℕ → ℂ) (α r : ℝ) (M : ℂ) (Z : ℝ) : Prop :=
  ∀ K : Set ℝ, IsCompact K → ∀ ε : ℝ, 0 < ε →
  ∃ C > (0 : ℝ), ∀ X : ℝ, 2 ≤ X → ∀ T : ℝ, 1 ≤ T →
    ∀ ψ : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → Function.support ψ ⊆ K →
      ∀ R : ℝ, 0 ≤ R → (∀ j ≤ ⌈B Z⌉₊, l2 (iteratedDeriv j ψ) ≤ T^j * R) →
        ‖L d r M X ψ‖ ≤ C * X ^ (α - 1/2 + ε) * T ^ (B Z) * R
def phase (t ξ : ℝ) : ℂ := Complex.exp (-Complex.I * t * ξ)
def hat (f : ℝ → ℂ) (ξ : ℝ) : ℂ := ∫ t, f t * phase t ξ
def F (d : ℕ → ℂ) (r : ℝ) (M : ℂ) (X : ℝ) (f : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  L d r M X (fun t => f t * phase t ξ)
def H (Y β : ℝ) := Y ^ (1-β)
def Zone (Y : ℝ) (I : Set ℝ) : Prop :=
  I = Icc Y (2*Y) ∨ I = Icc (-2*Y) (-Y) ∨ (Y = 1 ∧ I = Icc (-1) 1)
def Apart {ι : Type*} (a b : ι → ℝ) : Prop :=
  (∀ i, a i ≤ b i) ∧ Pairwise (fun i j => Disjoint (Ioc (a i) (b i)) (Ioc (a j) (b j)))
def Packs (g : ℝ → ℂ) (H M : ℝ) : Prop :=
  ∀ (k : ℕ) (a : Fin k → ℝ), Apart a (fun i => a i + H) →
    ∑ i, l2 g (volume.restrict (Ioc (a i) (a i + H))) ≤ M
def Band (d : ℕ → ℂ) (α r : ℝ) (M : ℂ) (Z β : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ f : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → HasCompactSupport f →
  ∃ C > (0 : ℝ), ∀ X : ℝ, 2 ≤ X → ∀ Y : ℝ, 1 ≤ Y → ∀ I, Zone Y I →
    Packs (I.indicator (F d r M X f)) (H Y β) (C * X ^ (α - 1/2 + ε) * Y ^ (B Z))
structure Rate (d : ℕ → ℂ) (α r : ℝ) (M : ℂ) (Z : ℝ) : Prop where
  r_nonneg : 0 ≤ r
  r_le : r ≤ α
  Z_nonneg : 0 ≤ Z
  growth : Growth d α
  band : Band d α r M Z (maxBeta Z)
def P (Z : ℝ) := Z+2
def U (Z β : ℝ) := P Z - β
def gamma (Z β s : ℝ) :=
  min (1/2) (min ((1+(1-β)/s) / U Z β) (1 / (P Z - 1)))
def delta (Z β s : ℝ) :=
  min ((1-β/s) / U Z β) ((1-1/s) / (P Z - 1))
def cell (X : ℝ) {k : ℕ} (i : Fin k) : Set ℝ :=
  Icc (X + (i.val : ℝ) * X / k) (X + ((i.val : ℝ) + 1) * X / k)
def oscBudget (Z β X k : ℝ) :=
  X ^ (-(1/2 : ℝ)) * k ^ ((P Z - 3) / 2) +
    X ^ (-1 / (P Z - 1)) + (k*X) ^ (-1 / U Z β)
structure Sharp (d : ℕ → ℂ) (α r : ℝ) (M : ℂ) (Z β : ℝ) : Prop where
  point : ∀ ε : ℝ, 0 < ε →
    ∃ C > (0 : ℝ), ∀ X : ℝ, 2 ≤ X →
      ‖S d r M X‖ ≤ C * X ^ (α + 1 - 1 / U Z β + ε)
  moment : ∀ s : ℝ, 2 ≤ s → ∀ ε : ℝ, 0 < ε →
    ∃ C > (0 : ℝ), ∀ X : ℝ, 2 ≤ X →
      ((∫ y in X..(2*X), ‖S d r M y‖^s) / X) ^ (1/s) ≤
        C * X ^ (α + 1 - gamma Z β s + ε)
  variation : ∀ s : ℝ, 1 ≤ s → ∀ ε : ℝ, 0 < ε →
    ∃ C > (0 : ℝ), ∀ X : ℝ, 2 ≤ X →
      ∀ (k : ℕ) (a b : Fin k → ℝ), Apart a b → (∀ i, X ≤ a i) → (∀ i, b i ≤ 2*X) →
        (∑ i, ‖S d r M (b i) - S d r M (a i)‖^s) ^ (1/s) ≤
          C * X ^ (α + 1 - delta Z β s + ε)
  rms : ∀ ε : ℝ, 0 < ε →
    ∃ C > (0 : ℝ), ∀ X : ℝ, 2 ≤ X →
      ∀ k : ℕ, 0 < k → ∀ a b : Fin k → ℝ,
      (∀ i, a i ≤ b i) → (∀ i, a i ∈ cell X i) → (∀ i, b i ∈ cell X i) →
        √((∑ i, ‖S d r M (b i) - S d r M (a i)‖^2) / (k : ℝ)) ≤
          C * X ^ (α + 1 + ε) * oscBudget Z β X k
def SeqGoal : Prop :=
  ∀ (d : ℕ → ℂ) (α r : ℝ) (M : ℂ) (Z β : ℝ),
    0 ≤ r → r ≤ α → 0 ≤ Z → 0 ≤ β → β ≤ maxBeta Z →
    Growth d α → Band d α r M Z β →
    Varies d α r M Z ∧ Sharp d α r M Z β
end CurveBSD.BSDSpec.Trace.Sums
end
end
-- BSDSpec.Trace.Matrix
section
noncomputable section
namespace CurveBSD.BSDSpec.Trace
open MeasureTheory
open scoped Abelian
namespace Sums
def center (g : ℝ → ℂ) (I : Set ℝ) : ℝ :=
  (∫ ξ in I, ξ * ‖g ξ‖ ^ 2) / l2 g (volume.restrict I) ^ 2
def spread (g : ℝ → ℂ) (I : Set ℝ) : ℝ :=
  √(∫ ξ in I, (ξ - center g I) ^ 2 * ‖g ξ‖ ^ 2) / l2 g (volume.restrict I)
def Concentrates (d : ℕ → ℂ) (α Z : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∀ f : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → HasCompactSupport f →
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ Y : ℝ, 1 ≤ Y →
  ∀ I : Set ℝ, Zone Y I →
    let G := F d 0 0 X f
    let β := maxBeta Z
    √(1 + spread G I / H Y β) * l2 G (volume.restrict I)
      ≤ C * X ^ (α - 1/2 + ε) * Y ^ B Z ∧
    (0 ∉ I → ∀ g : ℝ → ℂ, Integrable g → eVariationOn g Set.univ ≤ 1 →
      (∫ ξ in I, ‖G ξ * hat g ξ‖)
        ≤ C * X ^ (α - 1/2 + ε) * Y ^ ((Z - β) / 2))
end Sums
open Sums
def Run.d {ℓ : Nat.Primes} {Γ E : Type}
    [Algebra ℚ_[ℓ] ℂ] [Group Γ] [TopologicalSpace Γ] [Field E] [NumberField E]
    {T : Template ℓ Γ E} {F : Frame ℚ} (r : Run F T) : ℕ → ℂ :=
  aggregate F.q r.atPlace
def MatrixGoal (F : Framing) : Prop :=
  ∀ (ℓ : Nat.Primes) (Γ E : Type)
    [Algebra ℚ_[ℓ] ℂ] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [CompactSpace Γ] [T2Space Γ] [Field E] [NumberField E],
    ∀ (T : Template ℓ Γ E) (r : Run (F ℚ) T),
      Mild r.d T.weight ∧
      Concentrates r.d T.weight T.Z ∧
      Rate r.d T.weight 0 0 T.Z
end CurveBSD.BSDSpec.Trace
end
end

end DeltaShadowAngles
