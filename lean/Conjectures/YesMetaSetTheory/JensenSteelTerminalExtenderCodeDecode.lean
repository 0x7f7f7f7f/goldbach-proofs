import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement
import Conjectures.YesMetaSetTheory.JensenSteelTerminalExtenderCodeDecode.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroCommonSeed
import Conjectures.YesMetaSetTheory.JensenSteelTerminalExtenderCodeDecode.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullOrdinalSeed
import Conjectures.YesMetaSetTheory.JensenSteelTerminalExtenderCodeDecode.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessNativeLimitApplication
import Conjectures.YesMetaSetTheory.JensenSteelTerminalExtenderCodeDecode.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoveringTerminalCodeTransfer
import Conjectures.YesMetaSetTheory.JensenSteelTerminalExtenderCodeDecode.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootIndexedLength
import Conjectures.YesMetaSetTheory.JensenSteelTerminalExtenderCodeDecode.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyArithmeticRealAddress
import Conjectures.YesMetaSetTheory.JensenSteelTerminalExtenderCodeDecode.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyCofinalStageTest
import Conjectures.YesMetaSetTheory.JensenSteelTerminalExtenderCodeDecode.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LongStrategyOrdinalLabelTestTree
import Conjectures.YesMetaSetTheory.JensenSteelTerminalExtenderCodeDecode.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackCertifiedCandidateFamilyReflection
import Conjectures.YesMetaSetTheory.JensenSteelTerminalExtenderCodeDecode.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalCanonicalDescriptionOutput

theorem Conjectures.YesMetaSetTheory.JensenSteelTerminalExtenderCodeDecode :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω μ K' W S C q P H T F e D f g : M.Domain},
    YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K' W S →
    M.mem C W →
    M.mem q W →
    M.mem P W →
    M.IsCartesianProduct I P μ μ →
    M.IsSetInjectionFromTo I q P μ →
    M.IsCartesianProduct I D H T →
    M.IsSetInjectionFromTo I e D μ →
    M.IsSetFunctionFromTo I f H μ →
    M.IsSetInjective I f →
    M.IsSetFunctionFromTo I g T μ →
    M.IsSetInjective I g →
    (∀ i, M.mem i C ↔ M.mem i μ ∧
      ∃ d p t U, M.mem d D ∧ I.Codes d p t ∧ M.mem p H ∧ M.mem t T ∧
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p U F ∧ M.mem t U ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d d i e) →
    (∀ p t α β d r,
      M.mem p H → M.mem t T →
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p α f → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d t β g →
      I.Codes d p t → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d d r e →
      ∃ z, I.Codes z α β ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d z r q) →
    ∃ Γ, M.mem Γ W ∧ M.IsSetRelation I Γ ∧
      (∀ z, M.mem z Γ ↔ M.mem z P ∧ ∃ r, M.mem r C ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d z r q) ∧
      (∀ α, M.mem α μ → ∃ S, M.mem S W ∧ M.MemberSubset S μ ∧
        ∀ β, M.mem β μ →
          (M.mem β S ↔ ∃ z, I.Codes z α β ∧ M.mem z Γ)) ∧
      ∀ p t, M.mem p H → M.mem t T →
        ((∃ U, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p U F ∧ M.mem t U) ↔
          ∃ α β z, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d p α f ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d t β g ∧
            I.Codes z α β ∧ M.mem z Γ) := by
  intro M Z I
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_owner_short_extender_code_decode_l M Z
