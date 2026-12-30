import YesMetaZFC.Model.SetTheory.Source.RankClosure
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullSourceNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroSingletonSourcePushforward
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullSourceNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullSourceNumbering
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullSourceNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessActualCopyDropBound
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullSourceNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreRightCriticalDisagreementIndex
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullSourceNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackCandidateNativePayloadOwnership
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullSourceNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustChangLevelSupportRows
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullSourceNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalActualDescriptionRanks

theorem Conjectures.YesMetaSetTheory.JensenSteelComparedHullSourceNumbering :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l V))
  ∀ {ω μ limit cover source sourceRel length power height β layer enumeration
      lengthBetaGraph lowerGraph : M.Domain},
    YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ cover source sourceRel →
    M.mem limit source → M.IsLimitOrdinal height →
    YesMetaZFC.SetTheory.V_d I height source →
    M.mem length source → M.mem power source →
    YesMetaZFC.SetTheory.FilterZF.Source_d source μ power →
    M.mem β limit → M.mem layer source → YesMetaZFC.SetTheory.Vr_d source height layer →
    M.mem enumeration source → M.IsSetBijectionFromTo I enumeration β layer →
    M.mem power layer → M.IsSetBijectionFromTo I lengthBetaGraph length β →
    M.IsSetInjectionFromTo I lowerGraph length power →
    ∃ numbering, M.mem numbering source ∧ M.IsSetBijectionFromTo I numbering length power := by
  intro M V I ω μ limit cover source sourceRel length power height β layer enumeration
    lengthBetaGraph lowerGraph sourceSpec limitMem heightLimit sourceRank lengthMem powerMem
    powerSpec betaMem layerMem layerRank enumerationMem numbered powerInLayer lengthBeta lower
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_compared_hull_numbering_of_source_rank_l V sourceSpec limitMem heightLimit sourceRank lengthMem powerMem
    powerSpec betaMem layerMem layerRank enumerationMem numbered powerInLayer lengthBeta lower
