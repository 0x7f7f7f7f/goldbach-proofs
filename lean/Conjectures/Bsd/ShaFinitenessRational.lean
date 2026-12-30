import Mathlib
import Conjectures.CenterManuscripts.HilbertRationalRankAlgorithm

/-!
Finiteness of the Tate-Shafarevich group for elliptic curves over Q.

Attribution:
The degree-one continuous Galois cohomology comparison and completion
transfer follow Conjectures.Bsd.BridgeShaCohomToRational and
Conjectures.Bsd.PortSha* (goldbach-proofs, Apache-2.0), adapted from
openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaCohomology.lean and
  OAI/NumberTheory/ShaFiniteness/Comparator.lean.
Copyright 2026 The Formal Conjectures Authors; copied Mathlib portions
copyright (c) 2026 Edison Xie (Authors: Edison Xie, David Kurniadi Angdinata).
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
Modified: inlined the six cohomology helper lemmas and bridged directly
to OAI.NumberTheory.RFS.Sha and OAI.NumberTheory.RFS.main.
-/

noncomputable section

namespace ShaFinitenessRationalProof

open CategoryTheory CategoryTheory.Limits ContinuousCohomology Field
open NumberField IsDedekindDomain TopRep
open scoped Classical

private lemma injective_i (C : CochainComplex (TopModuleCat ℤ) ℕ) :
    Function.Injective (C.iCycles 1).hom := by
  let S := C.sc 1
  let e := S.isoCyclesOfIsLimit (TopModuleCat.isLimitKer S.g)
  change Function.Injective S.iCycles.hom
  have he : e.inv ≫ TopModuleCat.kerι S.g = S.iCycles :=
    S.isoCyclesOfIsLimit_inv_ι (TopModuleCat.isLimitKer S.g)
  rw [← he]
  intro x y h
  have eq : e.inv x = e.inv y := Subtype.ext h
  simpa using congrArg (fun z => e.hom z) eq

private lemma pi_properties (C : CochainComplex (TopModuleCat ℤ) ℕ) :
    Function.Surjective (C.homologyπ 1).hom ∧
    ∀ z, (C.homologyπ 1).hom z = 0 ↔ ∃ a, (C.toCycles 0 1).hom a = z := by
  let a := C.homologyIsCokernel 0 1 (by simp)
  let b := TopModuleCat.isColimitCoker (C.toCycles 0 1)
  let e := a.coconePointUniqueUpToIso b
  have h : C.homologyπ 1 ≫ e.hom = TopModuleCat.cokerπ (C.toCycles 0 1) :=
    a.comp_coconePointUniqueUpToIso_hom b WalkingParallelPair.one
  have he : Function.Injective e.hom.hom := (ConcreteCategory.bijective_of_isIso e.hom).1
  constructor
  · intro x
    obtain ⟨z, hz⟩ := TopModuleCat.cokerπ_surjective (C.toCycles 0 1) (e.hom.hom x)
    exact ⟨z, he ((ConcreteCategory.congr_hom h z).trans hz)⟩
  · intro z
    rw [← he.eq_iff, map_zero]
    change (C.homologyπ 1 ≫ e.hom).hom z = 0 ↔ _
    rw [h, TopModuleCat.hom_cokerπ]
    exact Submodule.Quotient.mk_eq_zero _

section One

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {A : TopRep ℤ G}

private abbrev cochain (z : cocycles A 1) : C(G, C(G, A)) :=
  (((homogeneousCochains A).iCycles 1).hom z).val

private def evalCocycle (z : cocycles A 1) : C(G, A) := cochain z 1

private lemma translate_cocycle (z : cocycles A 1) (g h : G) :
    A.ρ g (evalCocycle z h) = cochain z g (g * h) := by
  have e := (((homogeneousCochains A).iCycles 1).hom z).property g
  have H := DFunLike.ext_iff.mp (DFunLike.ext_iff.mp e g) (g * h)
  change A.ρ g (cochain z (g⁻¹ * g) (g⁻¹ * (g * h))) = _ at H
  rw [inv_mul_cancel, inv_mul_cancel_left] at H
  exact H

private lemma diff_cocycle (z : cocycles A 1) (g h : G) :
    cochain z g h = evalCocycle z h - evalCocycle z g := by
  have e := ConcreteCategory.congr_hom ((homogeneousCochains A).iCycles_d 1 2) z
  change ((homogeneousCochains A).d 1 2).hom (((homogeneousCochains A).iCycles 1).hom z) = 0 at e
  rw [Subtype.ext_iff, homogeneousCochains.d_apply A 1] at e
  have H := DFunLike.ext_iff.mp (DFunLike.ext_iff.mp (DFunLike.ext_iff.mp e 1) g) h
  exact sub_eq_zero.mp H

private lemma crossed_cocycle (z : cocycles A 1) (g h : G) :
    evalCocycle z (g * h) = evalCocycle z g + A.ρ g (evalCocycle z h) := by
  rw [translate_cocycle, diff_cocycle, add_sub_cancel]

private lemma zero_iff_cocycle (z : cocycles A 1) :
    (π A 1).hom z = 0 ↔ ∃ P : A, ∀ g, evalCocycle z g = A.ρ g P - P := by
  let C := homogeneousCochains A
  change (C.homologyπ 1).hom z = 0 ↔ _
  rw [(pi_properties C).2]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a.val 1, fun g => ?_⟩
    have h := DFunLike.ext_iff.mp (a.property g) g
    change A.ρ g (a.val (g⁻¹ * g)) = a.val g at h
    rw [inv_mul_cancel] at h
    have e : (C.iCycles 1).hom ((C.toCycles 0 1).hom a) = (C.d 0 1).hom a :=
      ConcreteCategory.congr_hom (C.toCycles_i 0 1) a
    change ((C.iCycles 1).hom ((C.toCycles 0 1).hom a)).val 1 g = _
    rw [e, homogeneousCochains.d_apply A 0, h]
    rfl
  · rintro ⟨P, hP⟩
    let f : C(G, A) := evalCocycle z + ContinuousMap.const G P
    have hf (g : G) : f g = A.ρ g P := by
      change evalCocycle z g + P = _
      rw [hP, sub_add_cancel]
    let a : C.X 0 := ⟨f, by
      intro g
      apply ContinuousMap.ext
      intro x
      change A.ρ g (f (g⁻¹ * x)) = f x
      rw [hf, hf, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]⟩
    refine ⟨a, injective_i C ?_⟩
    change (C.toCycles 0 1 ≫ C.iCycles 1).hom a = _
    rw [C.toCycles_i, Subtype.ext_iff, homogeneousCochains.d_apply A 0]
    apply ContinuousMap.ext
    intro g
    apply ContinuousMap.ext
    intro h
    change f h - f g = cochain z g h
    rw [diff_cocycle]
    exact add_sub_add_right_eq_sub _ _ P

private def representative (x : continuousCohomology 1 A) : cocycles A 1 :=
  ((pi_properties A.homogeneousCochains).1 x).choose

private lemma represents (x : continuousCohomology 1 A) :
    (π A 1).hom (representative x) = x :=
  ((pi_properties A.homogeneousCochains).1 x).choose_spec

private def crossed (x : continuousCohomology 1 A) : C(G, A) :=
  evalCocycle (representative x)

private lemma law (x : continuousCohomology 1 A) (s t : G) :
    crossed x (s * t) = crossed x s + A.ρ s (crossed x t) :=
  crossed_cocycle (representative x) s t

private lemma eq_iff (x y : continuousCohomology 1 A) :
    x = y ↔ ∃ P : A, ∀ g, crossed x g - crossed y g = A.ρ g P - P := by
  have e : (π A 1).hom (representative x - representative y) = 0 ↔ x = y := by
    rw [map_sub, represents, represents, sub_eq_zero]
  refine e.symm.trans ((zero_iff_cocycle _).trans ?_)
  dsimp only [crossed, evalCocycle, cochain]
  rw [map_sub]
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private lemma crossed_conjugate {D : Type} (c : G → A)
    (hc : ∀ g h, c (g * h) = c g + A.ρ g (c h))
    (r s : D → G) (τ : G) (P : A) (he : ∀ h, r h * τ = τ * s h)
    (hp : ∀ h, c (s h) = A.ρ (s h) P - P) :
    ∀ h, c (r h) = A.ρ (r h) (A.ρ τ P - c τ) - (A.ρ τ P - c τ) := by
  intro h
  have q := hc (r h) τ
  rw [he h, hc τ (s h), hp h, map_sub] at q
  have m : A.ρ (r h) (A.ρ τ P) = A.ρ τ (A.ρ (s h) P) := by
    simpa only [map_mul, mul_apply_eq_comp] using congrArg (fun x => A.ρ x P) (he h)
  rw [map_sub, m]
  calc
    c (r h) = (c τ + (A.ρ τ (A.ρ (s h) P) - A.ρ τ P)) - A.ρ (r h) (c τ) := by
      rw [q, add_sub_cancel_right]
    _ = _ := by abel

private lemma transfer {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {D : Type} (x : continuousCohomology 1 A) (φ : H →ₜ* G)
    (hx : (ContinuousCohomology.map φ (𝟙 _) (X := A) 1).hom x = 0)
    (r : D → G) (b : D → H) (τ : G) (comm : ∀ g, r g * τ = τ * φ (b g)) :
    ∃ Q : A, ∀ g, crossed x (r g) = A.ρ (r g) Q - Q := by
  let Y : TopRep ℤ H := TopRep.res φ.toMonoidHom A
  let f : Y ⟶ Y := 𝟙 Y
  let z' : cocycles Y 1 := (cocyclesMap φ f 1 (X := A)).hom (representative x)
  have hz' : (π Y 1).hom z' = 0 := by
    have e := ConcreteCategory.congr_hom (π_map φ f 1 (X := A)) (representative x)
    change (ContinuousCohomology.map φ f 1 (X := A)).hom ((π A 1).hom (representative x)) =
      (π Y 1).hom z' at e
    rw [represents] at e
    exact e.symm.trans hx
  obtain ⟨a, ha⟩ := ((pi_properties (homogeneousCochains Y)).2 z').1 hz'
  have hp : ∀ h, crossed x (φ h) = A.ρ (φ h) (a.val 1) - a.val 1 := by
    intro h
    have hinv := DFunLike.ext_iff.mp (a.property h) h
    change Y.ρ h (a.val (h⁻¹ * h)) = a.val h at hinv
    rw [inv_mul_cancel] at hinv
    have ed : ((homogeneousCochains Y).iCycles 1).hom z' =
        ((homogeneousCochains Y).d 0 1).hom a := by
      rw [← ha]
      exact ConcreteCategory.congr_hom ((homogeneousCochains Y).toCycles_i 0 1) a
    have ec : ((homogeneousCochains Y).iCycles 1).hom z' =
        ((cochainsMap φ f (X := A)).f 1).hom
          (((homogeneousCochains A).iCycles 1).hom (representative x)) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (cochainsMap φ f (X := A)) 1) _
    have hval :
        (((cochainsMap φ f (X := A)).f 1).hom
          (((homogeneousCochains A).iCycles 1).hom (representative x))).val 1 h =
        (((homogeneousCochains Y).d 0 1).hom a).val 1 h := by
      rw [← ec, ed]
    rw [homogeneousCochains.d_apply Y 0] at hval
    change cochain (representative x) (φ 1) (φ h) = a.val h - a.val 1 at hval
    rw [map_one, ← hinv] at hval
    exact hval
  exact ⟨A.ρ τ (a.val 1) - crossed x τ,
    crossed_conjugate (crossed x) (law x) r (fun g => φ (b g)) τ (a.val 1) comm
      (fun g => hp (b g))⟩

end One

section Embeddings

variable {K L M : Type} [Field K] [Field L] [Field M]

private def prolong (f : K →+* L) : AlgebraicClosure K →+* AlgebraicClosure L :=
  letI := f.toAlgebra
  (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).toRingHom

private lemma prolong_base (f : K →+* L) (x : K) :
    prolong f (algebraMap K _ x) = algebraMap L _ (f x) := by
  let _ := f.toAlgebra
  exact (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] AlgebraicClosure L).commutes x

private lemma prolong_map (f : K →+* L) (g : absoluteGaloisGroup L) (u : AlgebraicClosure K) :
    prolong f ((absoluteGaloisGroup.map f g).toAlgHom u) = g.toAlgHom (prolong f u) := by
  let _ := f.toAlgebra
  let j : AlgebraicClosure K →ₐ[K] AlgebraicClosure L := IsAlgClosed.lift
  let _ := j.toAlgebra
  exact (g.restrictScalars K).restrictNormal_commutes (AlgebraicClosure K) u

private lemma closure_lifts_conjugate (i j : AlgebraicClosure K →+* AlgebraicClosure M)
    (h : ∀ x : K, i (algebraMap K _ x) = j (algebraMap K _ x)) :
    ∃ τ : absoluteGaloisGroup K, ∀ x, i (τ.toAlgHom x) = j x := by
  let _ := i.toAlgebra
  let _ := (i.comp (algebraMap K _)).toAlgebra
  let _ : IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure M) :=
    .of_algebraMap_eq fun _ => rfl
  let e : AlgebraicClosure K →ₐ[K] AlgebraicClosure M :=
    { j with commutes' := fun x => (h x).symm }
  exact ⟨e.restrictNormal' (AlgebraicClosure K), e.restrictNormal_commutes _⟩

private lemma at_embedding {A : TopRep ℤ (absoluteGaloisGroup K)}
    (x : continuousCohomology 1 A) (f : K →+* L)
    (hx : (ContinuousCohomology.map (absoluteGaloisGroup.map f) (𝟙 _) (X := A) 1).hom x = 0)
    (b : L →+* M) (j : AlgebraicClosure K →+* AlgebraicClosure M)
    (comm : ∀ u, j (algebraMap K _ u) = algebraMap M _ (b (f u)))
    (r : absoluteGaloisGroup M → absoluteGaloisGroup K)
    (act : ∀ g u, j ((r g).toAlgHom u) = g.toAlgHom (j u)) :
    ∃ Q : A, ∀ g, crossed x (r g) = A.ρ (r g) Q - Q := by
  obtain ⟨τ, eq⟩ := closure_lifts_conjugate j ((prolong b).comp (prolong f))
    (by intro u; rw [comm, RingHom.comp_apply, prolong_base, prolong_base])
  apply transfer x (absoluteGaloisGroup.map f) hx r (absoluteGaloisGroup.map b) τ
  intro g
  apply AlgEquiv.ext
  intro u
  apply j.injective
  change j ((r g).toAlgHom (τ.toAlgHom u)) =
    j (τ.toAlgHom ((absoluteGaloisGroup.map f (absoluteGaloisGroup.map b g)).toAlgHom u))
  rw [act, eq, eq, RingHom.comp_apply, RingHom.comp_apply, prolong_map, prolong_map]

end Embeddings

section Rational

open OAI.NumberTheory.RFS

private def geometric (E : WeierstrassCurve.Affine ℚ) :
    TopRep ℤ (absoluteGaloisGroup ℚ) :=
  letI : TopologicalSpace (E.baseChange (AlgebraicClosure ℚ)).Point := ⊥
  letI : DiscreteTopology (E.baseChange (AlgebraicClosure ℚ)).Point := ⟨rfl⟩
  let act := fun σ : absoluteGaloisGroup ℚ =>
    (⟨(WeierstrassCurve.Affine.Point.map σ.toAlgHom :
        (E.baseChange (AlgebraicClosure ℚ)).Point →+
        (E.baseChange (AlgebraicClosure ℚ)).Point).toIntLinearMap,
      continuous_of_discreteTopology⟩ :
      (E.baseChange (AlgebraicClosure ℚ)).Point →L[ℤ]
        (E.baseChange (AlgebraicClosure ℚ)).Point)
  TopRep.of (ContRepresentation.ofMonoidHom (MonoidHom.mk
    (OneHom.mk act (by ext P; cases P <;> rfl)) (by intro x y; ext P; cases P <;> rfl)))

private def localKernel (A : TopRep ℤ (absoluteGaloisGroup ℚ)) :
    AddSubgroup (continuousCohomology 1 A) :=
  tateShafarevich (fun v : InfinitePlace ℚ => v.Completion) A 1 ⊓
    tateShafarevich (fun v : HeightOneSpectrum (RingOfIntegers ℚ) => v.adicCompletion ℚ) A 1

private def toCrossed (E : WeierstrassCurve.Affine ℚ)
    (x : continuousCohomology 1 (geometric E)) : Galois.cocycles E ℚ Qbar := by
  have : DiscreteTopology (geometric E) := ⟨rfl⟩
  exact ⟨fun σ => crossed x σ, (IsLocallyConstant.iff_continuous (crossed x)).2
    (crossed x).continuous, law x⟩

private def globalEmbedding (E : WeierstrassCurve.Affine ℚ) :
    continuousCohomology 1 (geometric E) ↪ Galois.H1 E ℚ Qbar where
  toFun x := QuotientAddGroup.mk (toCrossed E x)
  inj' := by
    intro x y he
    obtain ⟨P, hp⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he
    exact (eq_iff x y).2 ⟨P, fun g =>
      congrArg (fun z : Galois.cocycles E ℚ Qbar => z.val g) hp.symm⟩

private lemma vanishes (E : WeierstrassCurve.Affine ℚ) {L M : Type}
    [Field L] [Algebra ℚ L] [Field M] [CharZero M]
    (x : continuousCohomology 1 (geometric E))
    (hx : (ContinuousCohomology.map (absoluteGaloisGroup.map (algebraMap ℚ L))
      (𝟙 _) (X := geometric E) 1).hom x = 0) (b : L →+* M) :
    Galois.res E M (Galois.embedding M) (globalEmbedding E x) = 0 := by
  let j := Galois.embedding M
  have square : ∀ u : ℚ, j (algebraMap ℚ _ u) = algebraMap M _ (b (algebraMap ℚ L u)) :=
    DFunLike.congr_fun (Subsingleton.elim (j.toRingHom.comp (algebraMap ℚ Qbar))
      ((algebraMap M (AlgebraicClosure M)).comp (b.comp (algebraMap ℚ L))))
  obtain ⟨Q, hQ⟩ := at_embedding x _ hx b j.toRingHom square (Galois.resG M j)
    (Galois.resG_spec M j)
  change (QuotientAddGroup.mk (Galois.resZ E M j (toCrossed E x)) :
    Galois.LocalH1 E M) = 0
  refine (QuotientAddGroup.eq_zero_iff _).2 ⟨Galois.incl E j Q, ?_⟩
  refine (Galois.resZ_coboundary E M j Q).symm.trans ?_
  exact Subtype.ext (funext fun g => congrArg (Galois.incl E j) (hQ g).symm)

private def shaEmbedding (E : WeierstrassCurve.Affine ℚ) :
    localKernel (geometric E) ↪ Sha E where
  toFun x := by
    refine ⟨globalEmbedding E x.val, ?_⟩
    apply AddMonoidHom.mem_ker.mpr
    apply Prod.ext
    · let v : InfinitePlace ℚ := default
      have trivial := (mem_tateShafarevich _ _ _ _).mp x.property.1 v
      exact vanishes E x.val trivial
        (InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal v)).toRingHom
    · funext p
      let v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p
      have trivial := (mem_tateShafarevich _ _ _ _).mp x.property.2 v
      exact vanishes E x.val trivial
        (Padic.adicCompletionEquiv (𝓞 ℚ) p).symm.toAlgEquiv.toRingEquiv.toRingHom
  inj' := fun _ _ h => Subtype.ext ((globalEmbedding E).injective (congrArg Subtype.val h))

end Rational

end ShaFinitenessRationalProof

theorem Conjectures.Bsd.ShaFinitenessRational : (by
  classical
  exact
    let K := ℚ
    ∀ (E : WeierstrassCurve.Affine K) [E.IsElliptic] [Module.Finite ℤ E.Point],
    letI : TopologicalSpace (E.baseChange (AlgebraicClosure K)).Point := ⊥
    letI : DiscreteTopology (E.baseChange (AlgebraicClosure K)).Point := ⟨rfl⟩
    let act := fun σ : Field.absoluteGaloisGroup K =>
      (⟨(WeierstrassCurve.Affine.Point.map σ.toAlgHom : (E.baseChange (AlgebraicClosure K)).Point →+ (E.baseChange (AlgebraicClosure K)).Point).toIntLinearMap, continuous_of_discreteTopology⟩ :
        (E.baseChange (AlgebraicClosure K)).Point →L[ℤ] (E.baseChange (AlgebraicClosure K)).Point)
    let rep : TopRep ℤ (Field.absoluteGaloisGroup K) :=
      TopRep.of (ContRepresentation.ofMonoidHom (MonoidHom.mk
        (OneHom.mk act (by ext P; cases P <;> rfl)) (by intro x y; ext P; cases P <;> rfl)))
    let S := ContinuousCohomology.tateShafarevich (fun v : NumberField.InfinitePlace K => v.Completion) rep 1 ⊓
      ContinuousCohomology.tateShafarevich (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) => v.adicCompletion K) rep 1
    Finite S) := by
  intro K E hE _
  have : Finite (OAI.NumberTheory.RFS.Sha E) := OAI.NumberTheory.RFS.main E hE
  exact Finite.of_injective (ShaFinitenessRationalProof.shaEmbedding E)
    (ShaFinitenessRationalProof.shaEmbedding E).injective
