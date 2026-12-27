import Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison.ThickIterationHull
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison.ThickIterationSeeds
import Conjectures.YesMetaSetTheory.JensenSteelRelativeUltrapowerFromReflection.RelativeReflectionHullClosure
import Conjectures.YesMetaSetTheory.JensenSteelUltrapowerCofinalityBound.RelativeUltrapowerCofinality
import Conjectures.YesMetaSetTheory.JensenSteelWeaselDefinability.CoverWeaselDefinability
import Conjectures.YesMetaSetTheory.JensenSteelWeaselDefinability.CoverWeaselCriticalDefinability
import Conjectures.YesMetaSetTheory.JensenSteelWeaselDefinability.CoverWeaselRelativeDefinability

theorem Conjectures.YesMetaSetTheory.JensenSteelWeaselDefinability :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let S := M.Domain
  let mem := M.mem
  let pair := M.PairMember I
  let sub := M.MemberSubset
  let cf := M.IsCofinality I
  let coded := YesMetaZFC.SetTheory.Internal.Smem_d I
  let map := YesMetaZFC.SetTheory.Internal.Smap_d I
  let hull := YesMetaZFC.SetTheory.Fc_hull_d I
  let rows := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_hull_rows_d I
  let thick := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I
  let crit := YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I
  let defAt (ω X T K U μ : S) : Prop :=
    mem μ X ∧ ∀ A, mem A U → ∀ B H, (∀ x, mem x B ↔ mem x A ∨ mem x μ) →
      hull ω X T K B H → mem μ H
  let exc (unstable : Prop) (γ a : S) : Prop :=
    unstable ∧ ∃ ν, cf ν γ ∧ cf ν a
  let above (f a b : S) : Prop :=
    ∀ y, mem y b → ∃ x z, mem x a ∧ pair x z f ∧ mem y z
  let pull (f U V : S) : Prop :=
    ∀ B, mem B V → ∃ A B', mem A U ∧ sub B' B ∧ YesMetaZFC.SetTheory.Ev_image_d I f A B'
  ∀ {ω c d R R' X Y T D F K D' K' : S}
    (sourceCode : coded c X R) (targetCode : coded d Y R')
    (sourceGraph : M.IsSetFunctionFromTo I K D X) (targetGraph : M.IsSetFunctionFromTo I K' D' Y)
    (tuples : YesMetaZFC.SetTheory.Fseq_space_d I ω X F) (domain : M.IsCartesianProduct I D T F),
    (∀ {i e δ θ τ sourceAllowed targetAllowed C V : S}
      (hω : M.IsOmega ω) (ordinalMap : M.IsCofinalOrdinalSequence I i δ θ) (arrow : map ω c d X Y e)
      (agrees : ∀ a b, pair a b i → pair a b e)
      (targetSpec : ∀ B, mem B V ↔ thick Y θ τ targetAllowed B)
      (strong : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_strong_thick_d I δ τ sourceAllowed C)
      (continuous : ∀ a b, mem a C → cf τ a → pair a b i → above i a b)
      (allowed : ∀ a b, mem a C → pair a b i → mem b targetAllowed)
      (leftRows : rows ω X Y T K K' e),
      (∀ {U μ μ' γ : S} {unstable : Prop}
        (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y) (δX : sub δ X) (θY : sub θ Y)
        (sourceSpec : ∀ A, mem A U ↔ thick X δ τ sourceAllowed A)
        (targetFilter : YesMetaZFC.SetTheory.FilterZF.IsFilter_d (ℳ := M) Y V)
        (point : pair μ μ' e) (previous : defAt ω X T K U μ ∨ exc unstable γ μ)
        (exceptionContinuous : ∀ ν, cf ν γ → cf ν μ → above e μ μ'),
        defAt ω Y T K' V μ' ∨ exc unstable γ μ') ∧
      (∀ {κ κ' : S} (critical : crit X e κ κ'),
        (∃ ran, M.IsRangeOf I ran e ∧ mem ran V ∧ hull ω Y T K' ran ran ∧
          sub κ ran ∧ ¬ mem κ ran ∧ ¬ defAt ω Y T K' V κ) ∧
        (∀ {f U : S} (tX : M.TransitiveSet X) (right : map ω c d X Y f)
          (sourceSeeds : ∀ A, mem A U → sub A X) (refineRightSeed : pull f U V)
          (rightRows : rows ω X Y T K K' f) (definable : defAt ω X T K U κ),
          ¬ pair κ κ f))) ∧
    (∀ {μ μ' pool N V A B π H κ κ' L slots measures j σ U U' α α' γ : S}
      {unstable : Prop}
      (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ pool X R)
      (nTrans : M.TransitiveSet N) (vTrans : M.TransitiveSet V)
      (reflection : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω N A V B π)
      (critical : crit N π κ κ') (range : M.IsRangeOf I H π)
      (hullInputs : ∀ ν, cf ν γ → mem ν σ →
        YesMetaZFC.SetTheory.LargeCardinal.Ec_closed_d ν H ∧ ∀ a, (a = ν ∨ mem a ν) → mem a H)
      (πμ : pair μ μ' π) (supports : sub L μ') (slotV : sub slots V)
      (derived : YesMetaZFC.SetTheory.LargeCardinal.Es_family_d I π μ L slots measures)
      (rud : YesMetaZFC.SetTheory.InnerModel.Rd_closed_d N) (oσ : M.IsOrdinal σ) (μσ : mem μ σ)
      (agree : YesMetaZFC.SetTheory.LargeCardinal.Ea_subset_d ω μ X N)
      (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω μ L X measures)
      (actual : YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω μ L measures c d j) (point : pair α α' j)
      (sourceSeeds : ∀ Γ, mem Γ U → sub Γ X) (refineSeed : pull j U U')
      (rightRows : rows ω X Y T K K' j)
      (previous : defAt ω X T K U α ∨ exc unstable γ α),
      defAt ω Y T K' U' α' ∨ exc unstable γ α') := by
  intro M Z
  dsimp only
  intro ω c d R R' X Y T D F K D' K' sourceCode targetCode sourceGraph targetGraph tuples domain
  constructor
  · intro i e δ θ τ sourceAllowed targetAllowed C V hω ordinalMap arrow agrees
      targetSpec strong continuous allowed leftRows
    constructor
    · intro U μ μ' γ unstable tX tY δX θY sourceSpec targetFilter point previous exceptionContinuous
      exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_weasel_def_thick_iteration_image_l Z
        hω tX tY sourceCode targetCode ordinalMap arrow agrees δX θY sourceSpec targetSpec
        targetFilter strong continuous allowed sourceGraph targetGraph tuples domain leftRows
        point previous exceptionContinuous
    · intro κ κ' critical
      constructor
      · exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_weasel_first_moved_omitted_l Z
          hω sourceCode targetCode ordinalMap arrow agrees targetSpec strong continuous allowed
          sourceGraph targetGraph tuples domain leftRows critical
      · intro f U tX right sourceSeeds refineRightSeed rightRows definable
        exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_comparison_must_move_l Z
          hω tX sourceCode targetCode ordinalMap arrow right agrees targetSpec strong continuous allowed
          sourceSeeds refineRightSeed sourceGraph targetGraph tuples domain leftRows rightRows critical definable
  · intro μ μ' pool N V A B π H κ κ' L slots measures j σ U U' α α' γ unstable
      source nTrans vTrans reflection critical range hullInputs πμ supports slotV derived rud oσ μσ
      agree family actual point sourceSeeds refineSeed rightRows previous
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_weasel_def_relative_ultrapower_image_l Z
      source sourceCode targetCode nTrans vTrans reflection critical range hullInputs πμ supports slotV
      derived rud oσ μσ agree family actual point sourceSeeds refineSeed sourceGraph targetGraph tuples
      domain rightRows previous
