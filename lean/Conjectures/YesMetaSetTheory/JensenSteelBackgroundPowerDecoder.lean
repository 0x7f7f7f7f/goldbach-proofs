import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.SetTheory.FunctionSpaceConstruction
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement
import Conjectures.YesMetaSetTheory.JensenSteelBackgroundPowerDecoder.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroExtensionality
import Conjectures.YesMetaSetTheory.JensenSteelBackgroundPowerDecoder.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessStrategyBranchAnchoring
import Conjectures.YesMetaSetTheory.JensenSteelBackgroundPowerDecoder.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverOwnerRelativePowerOrderFromSource
import Conjectures.YesMetaSetTheory.JensenSteelBackgroundPowerDecoder.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackCertifiedCandidateArchiveCoverage
import Conjectures.YesMetaSetTheory.JensenSteelBackgroundPowerDecoder.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapArchiveSuccessorDecode
import Conjectures.YesMetaSetTheory.JensenSteelBackgroundPowerDecoder.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapIndexedSupportCollection
import Conjectures.YesMetaSetTheory.JensenSteelBackgroundPowerDecoder.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustBackgroundPowerBounds
import Conjectures.YesMetaSetTheory.JensenSteelBackgroundPowerDecoder.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustChangSequenceTransport

theorem Conjectures.YesMetaSetTheory.JensenSteelBackgroundPowerDecoder :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l V))
  ∀ {ω κ two θ Ω power twoSet zero one : M.Domain},
    M.IsOmega ω → M.mem ω Ω → M.IsRegularCardinal I Ω →
    M.IsInfiniteCardinal I ω κ → M.IsPowerSetOf power κ →
    M.IsCardinalOf I θ power → M.IsCardinalOf I two twoSet →
    (∀ value, M.mem value twoSet ↔ value = zero ∨ value = one) →
    zero ≠ one → M.mem θ Ω →
    (∀ α, M.mem α Ω → M.CardinalLessOrEqual I α θ) →
    ∃ sequences codes decoder,
      M.IsFunctionSpace I sequences ω Ω ∧ M.MemberSubset codes Ω ∧
      M.IsSetBijectionFromTo I decoder codes sequences ∧
      ∀ α, M.mem α Ω → ∃ b, M.mem b Ω ∧ ∀ sequence,
        YesMetaZFC.SetTheory.InnerModel.Fn0_d ω α sequence →
          ∃ code, M.mem code b ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d code sequence decoder := by
  intro M V I ω κ two θ Ω power twoSet zero one hω hωΩ regular infinite powers powerCard twoCard values hne hθΩ cover
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_robust_sequence_decoder_of_twoPower_successor_background_l V hω hωΩ regular infinite powers powerCard twoCard values hne hθΩ cover
