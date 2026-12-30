import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalMeasure
import YesMetaZFC.Model.SetTheory.Source.OmegaClosed
import YesMetaZFC.SetTheory.Filter.Countable
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroSourceCountableCompleteness
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessStrategyTopFromExtension
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverOwnerRelativePowerSmallRankSource
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCofinalCutGluing
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackCertifiedCandidateNativeOrigin
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapRecursiveArchiveConstruction
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustChangNamedQueryColour
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalDisagreementReflection

theorem Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω μ K X R U : M.Domain},
    YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K X R →
    (∃ hμ : M.mem μ X, ∃ hU : M.mem U X,
      YesMetaZFC.SetTheory.LargeCardinal.Nm_measure_d
        (M := YesMetaZFC.SetTheory.InnerModel.rt_model_l X ⟨⟨μ, hμ⟩⟩) ⟨μ, hμ⟩ ⟨U, hU⟩) →
    YesMetaZFC.SetTheory.Internal.Sc_bounded_omega_closed_d I ω X R →
    M.mem ω μ →
    YesMetaZFC.SetTheory.FilterZF.Cc_d ω μ U := by
  intro M Z I ω μ K X R U source normal closed ωμ
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_order_zero_source_bounded_omega_cc_l Z source normal closed ωμ
