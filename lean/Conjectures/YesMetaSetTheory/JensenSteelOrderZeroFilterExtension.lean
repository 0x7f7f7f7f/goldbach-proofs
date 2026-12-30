import YesMetaZFC.SetTheory.Filter.Countable
import YesMetaZFC.SetTheory.CountableChoice
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroFilterExtension.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroBackgroundFilter
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroFilterExtension.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessCopiedTerminalTail
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroFilterExtension.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverOwnerRelativePowerEnumerationAtCut
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroFilterExtension.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackCertifiedCandidateTraceOrigin
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroFilterExtension.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapExtenderFamilyFromCollapse
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroFilterExtension.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapRecursivePrefixDecoding
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroFilterExtension.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustChangSatTheoryTransport
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroFilterExtension.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalTraceStationaryBound

theorem Conjectures.YesMetaSetTheory.JensenSteelOrderZeroFilterExtension :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω μ U P : M.Domain},
    M.IsOmega ω → YesMetaZFC.SetTheory.Dc_d I ω →
    M.IsPowerSetOf P μ → YesMetaZFC.SetTheory.FilterZF.Base_d μ U →
    YesMetaZFC.SetTheory.FilterZF.Proper_d U → YesMetaZFC.SetTheory.FilterZF.Cc_d ω μ U →
    ∃ A, M.MemberSubset A P ∧ YesMetaZFC.SetTheory.FilterZF.IsFilter_d μ A ∧
      YesMetaZFC.SetTheory.FilterZF.Proper_d A ∧ M.MemberSubset U A ∧
      YesMetaZFC.SetTheory.FilterZF.Cc_d ω μ A ∧
      ∀ B, M.mem B A ↔ M.mem B P ∧ ∃ C, M.mem C U ∧ M.MemberSubset C B := by
  intro M Z I ω μ U P hω dc power base proper complete
  obtain ⟨A, generated⟩ := YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_order_zero_ambient_filter_exists_l Z power base proper
  exact ⟨A, generated.power, generated.filter, generated.proper, generated.extension,
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_order_zero_ambient_filter_complete_l Z generated hω dc complete, generated.read⟩
