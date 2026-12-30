import Conjectures.Liuxiv.AlgebraicJordanDecomposition
import Conjectures.Liuxiv.SplittingCentralizerReciprocity
import Conjectures.Liuxiv.CommonSplittingTransport
import Conjectures.Liuxiv.CuspidalSupportReductivity
import Conjectures.Liuxiv.ProfiniteCocycleFiniteness

open Liuxiv.WeilGroupDegree Liuxiv.ProfiniteCocycleFiniteness
open Liuxiv.CuspidalSupportReductivity Liuxiv.ParameterTransferReductivity
open Liuxiv.AutomorphicParameterReduction
open SemidirectProduct Liuxiv.LGroupHomomorphism
open Liuxiv.QuasiSplitReciprocityReduction Liuxiv.EffectiveSplittingAction
open Liuxiv.RegularRepresentationJordan Liuxiv.AlgebraicJordanDecomposition
open Liuxiv.FunctorialityFromReciprocity Liuxiv.SplittingCentralizerReciprocity
open Liuxiv.SplittingQuotientJordan Liuxiv.CommonSplittingTransport

namespace Liuxiv.AdmissibleSatakeTransfer

section Common

variable {W Δ G H K V U U' : Type*} [Group W] [Group Δ] [Group G] [Group H]
  [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  [AddCommGroup U'] [Module K U']
  (p : W →* Δ) (φ : Δ →* MulAut G) (τ : Δ →* MulAut H)
  (d : WeilCocycleData (φ.comp p) (τ.comp p))
  (B : (G ⋊[φ] Δ) →* Module.End K V) (C : (H ⋊[τ] Δ) →* Module.End K U)
  (T : (H ⋊[effective τ] (Δ ⧸ τ.ker)) →* Module.End K U')

theorem ssPart_right (h : HasJordan C) (x : H ⋊[τ] Δ) :
    (ssPart C h x).right = x.right := by
  obtain ⟨u, j⟩ := ssPart_spec C h x
  exact (show (ssPart C h x * inl u).right = (ssPart C h x).right from mul_one _).symm.trans
    (congrArg SemidirectProduct.right j.1.symm)

variable [CharZero K] [IsAlgClosed K] [FiniteDimensional K V] [FiniteDimensional K U]
  [FiniteDimensional K U'] [Finite Δ]

theorem transfer_ssPart
    (hf : RegularOver (B.comp inl) (C.comp (inl.comp d.f)))
    (ha : ∀ w, (C ⟨d.a w, p w⟩).IsSemisimple)
    (hiC : Function.Injective (C.comp inl))
    (hB : HasJordan B) (hC : HasJordan C)
    (ρ : W →* G ⋊[φ] Δ) (hr : ∀ w, (ρ w).right = p w) (w : W) :
    ssPart C hC (transferParam p φ τ d ρ hr w) =
      ⟨cosetMap d w (ssPart B hB (ρ w)).left, p w⟩ := by
  obtain ⟨u, j⟩ := ssPart_spec B hB (ρ w)
  have e : (⟨(ssPart B hB (ρ w)).left, p w⟩ : G ⋊[φ] Δ) = ssPart B hB (ρ w) := by
    exact SemidirectProduct.ext rfl ((hr w).symm.trans (ssPart_right φ B hB (ρ w)).symm)
  obtain ⟨hs, hu⟩ := frobenius_transport p φ τ d B C hf ha
  refine transferParam_ss_eq p φ τ d ρ hr w _ u (fun s => (C s).IsSemisimple)
    (fun z => ∃ a : H, z = inl a ∧ IsNilpotent (C z - 1))
    (ssPart C hC) (ssPart_unique C hC hiC) ?_ ?_ (hs _ w ?_) ⟨_, rfl, hu u j.2.2.2⟩
  · rw [e]; exact j.1
  · rw [e]; exact j.2.1
  · rw [e]; exact j.2.2.1

theorem effective_transfer
    (hf : RegularOver (B.comp inl) (C.comp (inl.comp d.f)))
    (ha : ∀ w, (C ⟨d.a w, p w⟩).IsSemisimple)
    (hiB : Function.Injective (B.comp inl)) (hiC : Function.Injective (C.comp inl))
    (hiT : Function.Injective (T.comp inl))
    (hcB : ClosedInUnits (Set.range (B.comp inl)))
    (hcC : ClosedInUnits (Set.range (C.comp inl)))
    (hCT : RegularOver (C.comp inl) (T.comp inl))
    (hTC : RegularOver (T.comp inl) (C.comp inl))
    (ρ : W →* G ⋊[φ] Δ) (hr : ∀ w, (ρ w).right = p w) :
    ∃ (hB : HasJordan B) (hC : HasJordan C) (hT : HasJordan T),
      (∀ x, ssPart T hT (projection τ x) = projection τ (ssPart C hC x)) ∧
      ∀ w, ssPart C hC (transferParam p φ τ d ρ hr w) =
        ⟨cosetMap d w (ssPart B hB (ρ w)).left, p w⟩ ∧
        ssPart T hT (projection τ (transferParam p φ τ d ρ hr w)) =
          ⟨cosetMap d w (ssPart B hB (ρ w)).left, QuotientGroup.mk (p w)⟩ := by
  have hB := hasJordan_of_closed B hiB hcB
  obtain ⟨hC, hT, hq⟩ := effective_jordan C T hiC hiT hcC hCT hTC
  refine ⟨hB, hC, hT, hq, fun w => ?_⟩
  have e := transfer_ssPart p φ τ d B C hf ha hiC hB hC ρ hr w
  exact ⟨e, (hq _).trans (congrArg (projection τ) e)⟩

variable {Place GroupH ParamH LeviM ParamM TwistB SimpleTriple RepM RepH Satake : Type*}
  {D : QuasiSplitReductionData Place GroupH ParamH LeviM ParamM TwistB SimpleTriple RepM RepH Satake}
  {A : GroupH} (R : Realization D A p τ (le_refl τ.ker))

omit [Finite Δ] in
theorem split_of_unramified
    (hj : φ.ker ⊓ τ.ker = ⊥)
    (I : Place → Subgroup W) (GUnram HUnram splitUnram : Place → Prop)
    (hG : ∀ v, GUnram v → I v ≤ (φ.comp p).ker)
    (hH : ∀ v, HUnram v → I v ≤ (τ.comp p).ker)
    (hs : ∀ v, I v ≤ p.ker → splitUnram v) :
    ∀ v, GUnram v → HUnram v → splitUnram v := by
  intro v hg hh
  have e := (joint_unramified_iff p φ τ I v).mpr ⟨hG v hg, hH v hh⟩
  apply hs
  intro w hw
  have h : p w ∈ φ.ker ⊓ τ.ker := (jointMap_eq_one φ τ (p w)).mp (e hw)
  rw [hj] at h
  exact h

omit [Finite Δ] in
theorem good_intersection
    (ρ : W →* G ⋊[φ] Δ) (hr : ∀ w, (ρ w).right = p w)
    (GUnram splitUnram piSph : Place → Prop)
    (hsplit : ∀ v, GUnram v → R.HUnram v → splitUnram v)
    (hI : ∀ v ∈ goodPlacesPi GUnram splitUnram piSph, ∀ w ∈ R.inertia v, ρ w = 1)
    (η : ParamH) (he : R.param η = (projection τ).comp (transferParam p φ τ d ρ hr)) :
    goodPlaces12 GUnram R.HUnram (fun v => ∀ w ∈ R.inertia v, d.a w = 1) piSph =
      goodPlacesPi GUnram splitUnram piSph ∩ D.goodPlaces A η := by
  rw [R.good_eq, he]
  refine Set.Subset.antisymm (Set.subset_inter (goodPlaces12_subset_pi _ _ _ _ _ hsplit)
    (goodPlaces12_subset_13 p φ τ (le_refl τ.ker) d ρ hr R.inertia
      GUnram R.HUnram piSph splitUnram hsplit hI)) ?_
  rintro v ⟨hv, hh, hu⟩
  refine ⟨hv.1, hh, ?_, hv.2.2⟩
  intro w hw
  have h : cosetMap d w (ρ w).left = 1 :=
    congrArg SemidirectProduct.left (hu w hw)
  simpa [cosetMap, hI v hv w hw] using h

def alongFrob (F F₀ : Place → W) (h : F = F₀)
    (s : (v : Place) → Quot (TwistedConj φ (p (F₀ v)))) :
    (v : Place) → Quot (TwistedConj φ (p (F v))) := h.symm ▸ s

theorem satake_lift
    (hf : RegularOver (B.comp inl) (C.comp (inl.comp d.f)))
    (ha : ∀ w, (C ⟨d.a w, p w⟩).IsSemisimple)
    (hiB : Function.Injective (B.comp inl)) (hiC : Function.Injective (C.comp inl))
    (hiT : Function.Injective (T.comp inl))
    (hcB : ClosedInUnits (Set.range (B.comp inl)))
    (hcC : ClosedInUnits (Set.range (C.comp inl)))
    (hCT : RegularOver (C.comp inl) (T.comp inl))
    (hTC : RegularOver (T.comp inl) (C.comp inl))
    (h₂ : Part2ClassicalHypotheses D.simpleType D.occurrence)
    (h₅ : Part5ExceptionalHypotheses D.simpleType D.occurrence)
    (hread : ∀ x s u, IsJordan T x s u → R.ssQ x = s)
    (hj : φ.ker ⊓ τ.ker = ⊥)
    (ρ : W →* G ⋊[φ] Δ) (hr : ∀ w, (ρ w).right = p w)
    (GUnram splitUnram piSph : Place → Prop)
    (hG : ∀ v, GUnram v → R.inertia v ≤ (φ.comp p).ker)
    (hH : ∀ v, R.HUnram v → R.inertia v ≤ (τ.comp p).ker)
    (hs : ∀ v, R.inertia v ≤ p.ker → splitUnram v)
    (hI : ∀ v ∈ goodPlacesPi GUnram splitUnram piSph, ∀ w ∈ R.inertia v, ρ w = 1)
    (F : Place → W) (halign : R.frob = F)
    (sπ : (v : Place) → Quot (TwistedConj φ (p (F v))))
    (hl : ∀ v ∈ goodPlacesPi GUnram splitUnram piSph, ∃ s u : G,
      IsJordan B (ρ (F v)) ⟨s, p (F v)⟩ u ∧ sπ v = Quot.mk (TwistedConj φ (p (F v))) s)
    (η : ParamH) (he : R.param η = (projection τ).comp (transferParam p φ τ d ρ hr)) :
    goodPlaces12 GUnram R.HUnram (fun v => ∀ w ∈ R.inertia v, d.a w = 1) piSph =
      goodPlacesPi GUnram splitUnram piSph ∩ D.goodPlaces A η ∧
    ∃ Pi, (FiniteModCenter τ (transferParam p φ τ d ρ hr) → D.HCuspidal A Pi) ∧
      ∀ v ∈ goodPlaces12 GUnram R.HUnram (fun v => ∀ w ∈ R.inertia v, d.a w = 1) piSph,
        D.HSpherical A Pi v ∧ R.satake Pi v =
          rFrobClass p φ τ d (R.frob v) (alongFrob p φ R.frob F halign sπ v) := by
  subst F
  have hsplit := split_of_unramified p φ τ hj R.inertia GUnram R.HUnram splitUnram hG hH hs
  obtain ⟨hB, hC, hT, hq, ht⟩ :=
    effective_transfer p φ τ d B C T hf ha hiB hiC hiT hcB hcC hCT hTC ρ hr
  refine ⟨good_intersection p φ τ d R ρ hr GUnram splitUnram piSph hsplit hI η he,
    R.lift_after_transfer h₂ h₅ φ d ρ hr GUnram splitUnram piSph hsplit hI
      ⟨η, he⟩ (ssPart C hC) (ssPart_right τ C hC) ?_ sπ ?_⟩
  · intro x
    obtain ⟨u, j⟩ := ssPart_spec T hT (projection τ x)
    exact (hread _ _ _ j).trans (hq x)
  · intro v hv
    obtain ⟨s, u, j, es⟩ := hl v (goodPlaces12_subset_pi _ _ _ _ _ hsplit hv)
    have e := ssPart_unique B hB hiB _ _ _ j.1 j.2.1 j.2.2.1 ⟨u, rfl, j.2.2.2⟩
    rw [(ht _).1, e, es]
    rfl

end Common

section Support

variable {Γ Δ M G H K V U U' : Type*} [Group Γ] [Group Δ] [Group M] [Group G] [Group H]
  [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [ZeroDimensionalSpace Γ]
  [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
  [AddCommGroup U'] [Module K U'] [CharZero K] [IsAlgClosed K] [FiniteDimensional K V]
  [FiniteDimensional K U] [FiniteDimensional K U'] [Finite Δ]
  (c : Γ →* Multiplicative ProfiniteInt)
  (p : weilSubgroup c →* Δ) (φM : Δ →* MulAut M) (φ : Δ →* MulAut G) (τ : Δ →* MulAut H)
  (d : WeilCocycleData (φ.comp p) (τ.comp p))
  (iM : M →* G) (heq : ∀ δ m, iM (φM δ m) = φ δ (iM m))
  (B : (G ⋊[φ] Δ) →* Module.End K V) (C : (H ⋊[τ] Δ) →* Module.End K U)
  (T : (H ⋊[effective τ] (Δ ⧸ τ.ker)) →* Module.End K U')
  {Place CuspRep Rep GroupH ParamH LeviM ParamM TwistB SimpleTriple RepM RepH Satake : Type*}
  (ctx : Prop24SupportData Place CuspRep Rep c p φM φ iM heq)
  {D : QuasiSplitReductionData Place GroupH ParamH LeviM ParamM TwistB SimpleTriple RepM RepH Satake}
  {A : GroupH} (R : Realization D A p τ (le_refl τ.ker))

theorem lift_from_support
    {N : Type*} [NormedRing N] [NormedAlgebra ℝ N]
    (hclosed : IsClosed (c.ker : Set Γ)) (ι : H ⋊[τ] Δ →* N) (hι : Function.Injective ι)
    (hcont : Continuous (fun g => ι (cocycleSectionHom c p φ τ d (geomKerToWeil c g))))
    (w₁ : weilSubgroup c) (m : ℕ) (hpm : p (w₁ ^ m) = 1)
    (hw₁ : degInt c w₁ = 1) (hm : 0 < m)
    (S : ReductivityTransferData c p φ τ d w₁ m hpm)
    (redM : Subgroup (M ⋊[φM] Δ) → Prop)
    (joint : JointCusp c p φM φ iM heq ctx w₁ m hpm redM S.IsReductiveGFull)
    (hf : RegularOver (B.comp inl) (C.comp (inl.comp d.f)))
    (ha : ∀ w, (C ⟨d.a w, p w⟩).IsSemisimple)
    (hiB : Function.Injective (B.comp inl)) (hiC : Function.Injective (C.comp inl))
    (hiT : Function.Injective (T.comp inl))
    (hcB : ClosedInUnits (Set.range (B.comp inl)))
    (hcC : ClosedInUnits (Set.range (C.comp inl)))
    (hCT : RegularOver (C.comp inl) (T.comp inl))
    (hTC : RegularOver (T.comp inl) (C.comp inl))
    (h₂ : Part2ClassicalHypotheses D.simpleType D.occurrence)
    (h₅ : Part5ExceptionalHypotheses D.simpleType D.occurrence)
    (hread : ∀ x s u, IsJordan T x s u → R.ssQ x = s)
    (hj : φ.ker ⊓ τ.ker = ⊥)
    (hG : ∀ v, ctx.GUnram v → R.inertia v ≤ (φ.comp p).ker)
    (hH : ∀ v, R.HUnram v → R.inertia v ≤ (τ.comp p).ker)
    (hs : ∀ v, R.inertia v ≤ p.ker → ctx.cusp.splitUnram v)
    (hIeq : R.inertia = ctx.cusp.inertia) (hFeq : R.frob = ctx.cusp.frob)
    (hBsem : ∀ x, ctx.IsSemisimpleG x → (B x).IsSemisimple)
    (hBuni : ∀ x, ctx.IsUnipotentG x → IsNilpotent (B (inl x) - 1))
    (π : Rep) :
    ∃ (ρ : weilSubgroup c →* G ⋊[φ] Δ) (hr : ∀ w, (ρ w).right = p w),
      LocalMatch c p φM φ iM heq ctx π ρ ∧ S.IsReductiveGFull ρ.range ∧
      S.IsReductiveH (transferParam p φ τ d ρ hr).range ∧
      ∀ η, R.param η = (projection τ).comp (transferParam p φ τ d ρ hr) →
        goodPlaces12 ctx.GUnram R.HUnram (fun v => ∀ w ∈ R.inertia v, d.a w = 1) (ctx.piSphG π) =
          goodPlacesPi ctx.GUnram ctx.cusp.splitUnram (ctx.piSphG π) ∩ D.goodPlaces A η ∧
        ∃ Pi, (FiniteModCenter τ (transferParam p φ τ d ρ hr) → D.HCuspidal A Pi) ∧
          ∀ v ∈ goodPlaces12 ctx.GUnram R.HUnram
            (fun v => ∀ w ∈ R.inertia v, d.a w = 1) (ctx.piSphG π),
            D.HSpherical A Pi v ∧ R.satake Pi v = rFrobClass p φ τ d (R.frob v)
              (alongFrob p φ R.frob ctx.cusp.frob hFeq (ctx.satakeG π) v) := by
  have hfin := geomKer_cocycle_image_finite c p φ τ d hclosed ι hι hcont
  obtain ⟨ρ, hr, hl, hg, hh⟩ := prop24_to_prop25 c p φM φ iM heq ctx w₁ m hpm
    hw₁ hm τ d hfin S redM joint π
  refine ⟨ρ, hr, hl, hg, hh, fun η he => ?_⟩
  refine satake_lift p φ τ d B C T R hf ha hiB hiC hiT hcB hcC hCT hTC
    h₂ h₅ hread hj ρ hr _ _ _ hG hH hs ?_ _ hFeq _ ?_ η he
  · rw [hIeq]
    exact hl.1
  · intro v hv
    obtain ⟨s, u, e, hc, hss, hu, hπ⟩ := hl.2 v hv
    exact ⟨s, u, ⟨e, hc, hBsem _ hss, hBuni _ hu⟩, hπ⟩

end Support

end Liuxiv.AdmissibleSatakeTransfer
