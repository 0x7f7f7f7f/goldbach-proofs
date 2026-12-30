import YesMetaZFC.Model.SetTheory.Source.RankClosure
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroSingletonSeedReadback
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullRankCardinalBound
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitActiveTopSuccessor
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootActualCutContradiction
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCollapseRealCode
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyHighBranchAttempts
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategySuccessorBadTreeReflection
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackCandidateSelectedCofinalityTransport
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalPairedOutputCatalog

theorem Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l V))
  ∀ {ω μ cover source sourceRel height rankIndex layer length power β enumeration lowerGraph : M.Domain},
    YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ cover source sourceRel →
    M.IsLimitOrdinal height → YesMetaZFC.SetTheory.V_d I height source →
    M.mem rankIndex height → YesMetaZFC.SetTheory.V_d I rankIndex layer →
    M.mem length source →
    M.mem power layer → M.mem β source → M.mem enumeration source →
    M.IsSetBijectionFromTo I enumeration β layer →
    (∀ hits, (∀ index, M.mem index hits ↔ M.mem index β ∧
      ∃ value, M.mem value power ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d index value enumeration) →
      ∃ upperGraph, M.IsSetInjectionFromTo I upperGraph hits length) →
    M.IsSetInjectionFromTo I lowerGraph length power →
    ∃ numbering, M.mem numbering source ∧ M.IsSetBijectionFromTo I numbering length power := by
  intro M V I ω μ cover source sourceRel height rankIndex layer length power β enumeration lowerGraph
    owner heightLimit sourceRank rankIndexMem layerRank lengthMem powerInLayer
    betaMem enumerationMem numbered upper lower
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_compared_hull_numbering_of_strict_source_rank_l V owner heightLimit sourceRank rankIndexMem layerRank lengthMem
    powerInLayer betaMem enumerationMem numbered upper lower
