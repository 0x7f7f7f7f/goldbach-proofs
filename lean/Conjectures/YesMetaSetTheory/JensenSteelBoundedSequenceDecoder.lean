import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.SetTheory.FunctionSpaceConstruction
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement
import Conjectures.YesMetaSetTheory.JensenSteelBoundedSequenceDecoder.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingStabilizationWellFoundedStep
import Conjectures.YesMetaSetTheory.JensenSteelBoundedSequenceDecoder.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessUpperEdgesFromComparison
import Conjectures.YesMetaSetTheory.JensenSteelBoundedSequenceDecoder.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverOwnerCriticalRankFromLocalChoice
import Conjectures.YesMetaSetTheory.JensenSteelBoundedSequenceDecoder.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreFirstExchangeComparisonDispatch
import Conjectures.YesMetaSetTheory.JensenSteelBoundedSequenceDecoder.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackConstructionCertifiedCandidateForward
import Conjectures.YesMetaSetTheory.JensenSteelBoundedSequenceDecoder.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapArchiveLimitInvariant
import Conjectures.YesMetaSetTheory.JensenSteelBoundedSequenceDecoder.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapFiniteSupportCoherence
import Conjectures.YesMetaSetTheory.JensenSteelBoundedSequenceDecoder.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustSequenceDecoderExistence

theorem Conjectures.YesMetaSetTheory.JensenSteelBoundedSequenceDecoder :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l V))
  ∀ {ω Ω : M.Domain}, M.IsOmega ω → M.mem ω Ω → M.IsRegularCardinal I Ω →
    (∀ α, M.mem α Ω → ∃ β space,
      M.mem β Ω ∧ M.IsCardinalOf I β space ∧
      ∀ sequence, M.mem sequence space ↔ YesMetaZFC.SetTheory.InnerModel.Fn0_d ω α sequence) →
    ∃ sequences codes decoder,
      M.IsFunctionSpace I sequences ω Ω ∧ M.MemberSubset codes Ω ∧
      M.IsSetBijectionFromTo I decoder codes sequences ∧
      ∀ α, M.mem α Ω → ∃ b, M.mem b Ω ∧ ∀ sequence,
        YesMetaZFC.SetTheory.InnerModel.Fn0_d ω α sequence →
          ∃ code, M.mem code b ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d code sequence decoder := by
  intro M V I ω Ω hω hωΩ regular powers
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_robust_sequence_decoder_from_power_bounds_l V hω hωΩ regular powers
