import Conjectures.YesMetaSetTheory.JensenSteelThickHullIntersectionCollapse.ThickHullDef
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison.ThickIterationSeeds
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison.ThickIterationHull
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison.ThickDefComparison

theorem Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let exactImage := fun {𝒞 : YesMetaZFC.SetTheory.Definitional.Project.OrderedPairConvention}
      (J : 𝒞.Interpretation M) (f A B : M.Domain) =>
    ∀ y, M.mem y B ↔ ∃ x, M.mem x A ∧ M.PairMember J x y f
  let compatibleRows := fun {𝒞 : YesMetaZFC.SetTheory.Definitional.Project.OrderedPairConvention}
      (J : 𝒞.Interpretation M) (ω X Y T K K' e : M.Domain) =>
    ∀ {n t s s' p x y : M.Domain}, M.mem n ω → M.mem t T →
      M.IsSetFunctionFromTo J s n X → M.IsSetFunctionFromTo J s' n Y →
      (∀ j a b, M.PairMember J j a s → M.PairMember J a b e → M.PairMember J j b s') →
      J.Codes p t s → M.PairMember J p x K → M.PairMember J x y e →
      ∃ q, J.Codes q t s' ∧ M.PairMember J q y K'
  (∀ {i e X Y δ θ τ sourceAllowed targetAllowed C U V A : M.Domain}
      (ordinalMap : M.IsCofinalOrdinalSequence I i δ θ)
      (arrow : M.IsSetFunctionFromTo I e X Y)
      (agrees : ∀ a b, M.PairMember I a b i → M.PairMember I a b e)
      (δX : M.MemberSubset δ X) (θY : M.MemberSubset θ Y)
      (sourceSpec : ∀ B, M.mem B U ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I X δ τ sourceAllowed B)
      (targetSpec : ∀ B, M.mem B V ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I Y θ τ targetAllowed B)
      (sourceFilter : YesMetaZFC.SetTheory.FilterZF.IsFilter_d (ℳ := M) X U)
      (strong : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_strong_thick_d I δ τ sourceAllowed C)
      (continuous : ∀ a b, M.mem a C → M.IsCofinality I τ a → M.PairMember I a b i →
        ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember I x z i ∧ M.mem y z)
      (allowed : ∀ a b, M.mem a C → M.PairMember I a b i → M.mem b targetAllowed)
      (hA : M.mem A U),
      ∃ A' B, M.mem A' U ∧ M.MemberSubset A' A ∧ M.mem B V ∧ exactImage I e A' B) ∧
  (∀ {ω c d R S i e X Y δ θ τ sourceAllowed targetAllowed C U V B : M.Domain}
      (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
      (source : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (target : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
      (ordinalMap : M.IsCofinalOrdinalSequence I i δ θ) (arrow : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y e)
      (agrees : ∀ a b, M.PairMember I a b i → M.PairMember I a b e)
      (δX : M.MemberSubset δ X) (θY : M.MemberSubset θ Y)
      (sourceSpec : ∀ A, M.mem A U ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I X δ τ sourceAllowed A)
      (targetSpec : ∀ A, M.mem A V ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I Y θ τ targetAllowed A)
      (targetFilter : YesMetaZFC.SetTheory.FilterZF.IsFilter_d (ℳ := M) Y V)
      (strong : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_strong_thick_d I δ τ sourceAllowed C)
      (continuous : ∀ a b, M.mem a C → M.IsCofinality I τ a → M.PairMember I a b i →
        ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember I x z i ∧ M.mem y z)
      (allowed : ∀ a b, M.mem a C → M.PairMember I a b i → M.mem b targetAllowed)
      (hB : M.mem B V),
      ∃ A D, M.mem A U ∧ M.MemberSubset D B ∧ exactImage I e A D) ∧
  (∀ {𝒞 : YesMetaZFC.SetTheory.Definitional.Project.OrderedPairConvention} (Pairing : 𝒞.Interpretation M) {ω X Y e T D F K D' K' A B H : M.Domain}
      (arrow : M.IsSetInjectionFromTo Pairing e X Y)
      (sourceGraph : M.IsSetFunctionFromTo Pairing K D X)
      (targetGraph : M.IsSetFunctionFromTo Pairing K' D' Y)
      (tuples : YesMetaZFC.SetTheory.Fseq_space_d Pairing ω X F) (tableDomain : M.IsCartesianProduct Pairing D T F)
      (rows : compatibleRows Pairing ω X Y T K K' e)
      (seedImage : exactImage Pairing e A B) (hull : YesMetaZFC.SetTheory.Fc_hull_d Pairing ω X T K A H),
      ∃ J, exactImage Pairing e H J ∧ YesMetaZFC.SetTheory.Fc_hull_d Pairing ω Y T K' B J) ∧
  (∀ {ω c d R S i e X Y δ θ τ sourceAllowed targetAllowed C U V
        T D F K D' K' P Q : M.Domain}
      (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
      (source : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (target : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
      (ordinalMap : M.IsCofinalOrdinalSequence I i δ θ) (arrow : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y e)
      (agrees : ∀ a b, M.PairMember I a b i → M.PairMember I a b e)
      (δX : M.MemberSubset δ X) (θY : M.MemberSubset θ Y)
      (sourceSpec : ∀ A, M.mem A U ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I X δ τ sourceAllowed A)
      (targetSpec : ∀ A, M.mem A V ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I Y θ τ targetAllowed A)
      (sourceFilter : YesMetaZFC.SetTheory.FilterZF.IsFilter_d (ℳ := M) X U)
      (targetFilter : YesMetaZFC.SetTheory.FilterZF.IsFilter_d (ℳ := M) Y V)
      (strong : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_strong_thick_d I δ τ sourceAllowed C)
      (continuous : ∀ a b, M.mem a C → M.IsCofinality I τ a → M.PairMember I a b i →
        ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember I x z i ∧ M.mem y z)
      (allowed : ∀ a b, M.mem a C → M.PairMember I a b i → M.mem b targetAllowed)
      (sourceGraph : M.IsSetFunctionFromTo I K D X)
      (targetGraph : M.IsSetFunctionFromTo I K' D' Y)
      (tuples : YesMetaZFC.SetTheory.Fseq_space_d I ω X F) (tableDomain : M.IsCartesianProduct I D T F)
      (rows : compatibleRows I ω X Y T K K' e)
      (defX : ∀ x, M.mem x P ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_def_member_d I ω X T K U x)
      (defY : ∀ y, M.mem y Q ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_def_member_d I ω Y T K' V y),
      exactImage I e P Q) ∧
  (∀ {ω c c' d R R' S e f X X' Y P P' Q : M.Domain}
      (hω : M.IsOmega ω)
      (leftSource : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (rightSource : YesMetaZFC.SetTheory.Internal.Smem_d I c' X' R') (target : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
      (left : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y e) (right : YesMetaZFC.SetTheory.Internal.Smap_d I ω c' d X' Y f)
      (subLeft : M.MemberSubset P X) (subRight : M.MemberSubset P' X')
      (leftImage : exactImage I e P Q) (rightImage : exactImage I f P' Q),
      ∃ k, M.IsSetBijectionFromTo I k P P' ∧
        (∀ x y, M.PairMember I x y k ↔ M.mem x P ∧
          ∃ z, M.PairMember I x z e ∧ M.PairMember I y z f) ∧
        ∀ x a y b, M.PairMember I x y k → M.PairMember I a b k → (M.mem x a ↔ M.mem y b)) ∧
  (∀ {ω c c' d R R' S e f X X' Y P P' Q B B' F F' : M.Domain}
      (hω : M.IsOmega ω)
      (leftSource : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (rightSource : YesMetaZFC.SetTheory.Internal.Smem_d I c' X' R') (target : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
      (left : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y e) (right : YesMetaZFC.SetTheory.Internal.Smap_d I ω c' d X' Y f)
      (subLeft : M.MemberSubset P X) (subRight : M.MemberSubset P' X')
      (leftImage : exactImage I e P Q) (rightImage : exactImage I f P' Q)
      (transLeft : M.TransitiveSet B) (transRight : M.TransitiveSet B')
      (collapseLeft : YesMetaZFC.SetTheory.Mc_iso_d P B F) (collapseRight : YesMetaZFC.SetTheory.Mc_iso_d P' B' F'),
      B = B') := by
  intro M Z
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i e X Y δ θ τ sourceAllowed targetAllowed C U V A
    intro ordinalMap arrow agrees δX θY sourceSpec targetSpec sourceFilter strong continuous allowed hA
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_thick_iteration_seed_image_l Z
      ordinalMap arrow agrees δX θY sourceSpec targetSpec sourceFilter strong continuous allowed hA
  · intro ω c d R S i e X Y δ θ τ sourceAllowed targetAllowed C U V B
    intro hω tX tY source target ordinalMap arrow agrees δX θY sourceSpec targetSpec targetFilter strong continuous allowed hB
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_thick_iteration_seed_pull_l Z
      hω tX tY source target ordinalMap arrow agrees δX θY sourceSpec targetSpec targetFilter strong continuous allowed hB
  · intro 𝒞 Pairing ω X Y e T D F K D' K' A B H
    intro arrow sourceGraph targetGraph tuples tableDomain rows seedImage hull
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_finitary_hull_iteration_image_l Pairing Z
      arrow sourceGraph targetGraph tuples tableDomain rows seedImage hull
  · intro ω c d R S i e X Y δ θ τ sourceAllowed targetAllowed C U V T D F K D' K' P Q
    intro hω tX tY source target ordinalMap arrow agrees δX θY sourceSpec targetSpec sourceFilter targetFilter strong continuous allowed sourceGraph targetGraph tuples tableDomain rows defX defY
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_thick_def_iteration_image_l Z
      hω tX tY source target ordinalMap arrow agrees δX θY sourceSpec targetSpec sourceFilter targetFilter strong continuous allowed sourceGraph targetGraph tuples tableDomain rows defX defY
  · intro ω c c' d R R' S e f X X' Y P P' Q
    intro hω leftSource rightSource target left right subLeft subRight leftImage rightImage
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_thick_def_common_image_compare_l Z
      hω leftSource rightSource target left right subLeft subRight leftImage rightImage
  · intro ω c c' d R R' S e f X X' Y P P' Q B B' F F'
    intro hω leftSource rightSource target left right subLeft subRight leftImage rightImage transLeft transRight collapseLeft collapseRight
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_thick_def_common_collapse_l Z
      hω leftSource rightSource target left right subLeft subRight leftImage rightImage transLeft transRight collapseLeft collapseRight
