import Conjectures.YesMetaSetTheory.JensenSteelPhalanxExchangeBound.PhalanxExchangeCardinal
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxMeasureEndpoint
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxReturnOriginalMeasureFragment.PhalanxMeasureFragmentReturn

theorem Conjectures.YesMetaSetTheory.JensenSteelPhalanxReturnOriginalMeasureFragment :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let node := YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I
  let powerIn := YesMetaZFC.SetTheory.FilterZF.Source_d (M := M)
  let normalMeasure := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_normal_measure_d (M := M)
  let level := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  ∀ {ω κ δ ρ τ C A α K X R P μ J Y S U ν row ℓ F W T D g : M.Domain}
    (earlySource : node ω κ K X R) (lateSource : node ω κ J Y S)
    (oα : M.IsOrdinal α) (early : level A α X) (earlyAcc : YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d Kp A α)
    (oμ : M.IsOrdinal μ) (late : level P μ Y) (lateAcc : YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d Kp P μ)
    (τα : M.MemberSubset τ α) (τμ : M.mem τ μ)
    (earlyShared : level A τ C) (lateShared : level P τ C)
    (trace : ∀ x, M.mem x C → (M.mem x P ↔ M.mem x A))
    (oρ : M.IsOrdinal ρ) (height : YesMetaZFC.SetTheory.InnerModel.Ra_height_d ρ C) (ρY : M.mem ρ Y)
    (lim : M.IsLimitOrdinal δ) (bound : δ = ρ ∨ M.mem δ ρ)
    (equalCase : δ = ρ → YesMetaZFC.SetTheory.InnerModel.Ra_height_d ρ X ∨
      ∃ ζ f, M.mem ζ ρ ∧ M.mem f X ∧ M.IsSetBijectionFromTo I f ζ ρ)
    (ρCard : ∀ ζ f, M.mem ζ ρ → M.mem f Y → ¬ M.IsSetBijectionFromTo I f ζ ρ)
    (next : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cardinal_successor_d Z X κ δ)
    (measure : normalMeasure Y κ U)
    (oν : M.IsOrdinal ν) (νY : M.mem ν Y) (gY : M.mem g Y)
    (powers : powerIn Y κ W) (finite : ∀ a, M.mem a T ↔ M.MemberSubset a δ ∧ YesMetaZFC.SetTheory.Finite_d I ω a)
    (product : M.IsCartesianProduct I D W T)
    (fn : M.IsSetFunctionFromTo I g D ν) (onto : M.IsSetSurjectiveOnto I g D ν)
    (rowP : M.mem row P) (tag : YesMetaZFC.SetTheory.InnerModel.Rd_triple_d row ν κ F) (fC : M.mem F C)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ ℓ Y F),
    M.mem ν ρ ∧ M.mem row C ∧ M.mem row A ∧ YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ ℓ X F ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_internal_cardinal_successor_d Z Y κ δ ∧ normalMeasure X κ U := by
  intro M Z
  dsimp only
  intro ω κ δ ρ τ C A α K X R P μ J Y S U ν row ℓ F W T D g
    earlySource lateSource oα early earlyAcc oμ late lateAcc τα τμ earlyShared lateShared trace
    oρ height ρY lim bound equalCase ρCard next measure oν νY gY powers finite product fn onto rowP tag fC family
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_measure_fragment_return_l Z
    earlySource lateSource oα early earlyAcc oμ late lateAcc τα τμ earlyShared lateShared trace
    oρ height ρY lim bound equalCase ρCard next measure oν νY gY powers finite product fn onto rowP tag fC family
