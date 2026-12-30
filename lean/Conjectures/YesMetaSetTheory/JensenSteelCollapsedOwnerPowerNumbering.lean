import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace
import YesMetaZFC.SetTheory.Collapse.RelationBounded
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement
import Conjectures.YesMetaSetTheory.JensenSteelCollapsedOwnerPowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroIterableStage
import Conjectures.YesMetaSetTheory.JensenSteelCollapsedOwnerPowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCollapsedOwnerPowerNumbering
import Conjectures.YesMetaSetTheory.JensenSteelCollapsedOwnerPowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessComparisonStrategyLimitRow
import Conjectures.YesMetaSetTheory.JensenSteelCollapsedOwnerPowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreComparisonFixedEmbedding
import Conjectures.YesMetaSetTheory.JensenSteelCollapsedOwnerPowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackCertifiedCandidateNativeCoverage
import Conjectures.YesMetaSetTheory.JensenSteelCollapsedOwnerPowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapValidatedArchiveRowSchema
import Conjectures.YesMetaSetTheory.JensenSteelCollapsedOwnerPowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustChangExpansionQuerySyntax
import Conjectures.YesMetaSetTheory.JensenSteelCollapsedOwnerPowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalDisagreementQuerySchema

theorem Conjectures.YesMetaSetTheory.JensenSteelCollapsedOwnerPowerNumbering :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l V))
  ∀ {ω μ cover X R hull rel base length power numbering indices values
      collapsed graph base' length' power' : M.Domain},
    YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ cover X R →
    YesMetaZFC.SetTheory.Wc_iso_d hull rel collapsed graph →
    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d base base' graph →
    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d length length' graph →
    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d power power' graph →
    (∀ a, M.mem a hull →
      (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a power rel ↔ ∀ b, M.mem b hull →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b a rel → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b base rel)) →
    (∀ a, M.mem a indices ↔ M.mem a hull ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a length rel) →
    (∀ a, M.mem a values ↔ M.mem a hull ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a power rel) →
    M.IsSetBijectionFromTo I numbering indices values →
    M.mem graph X → M.mem numbering X → M.mem indices X → M.mem values X →
    M.mem length' X → M.mem power' X →
    ∃ transported, M.mem transported X ∧
      M.IsSetBijectionFromTo I transported length' power' ∧
      (∀ a, M.mem a power' ↔ M.mem a collapsed ∧ M.MemberSubset a base') ∧
      ∀ i z, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i z transported ↔
        ∃ a, M.mem a indices ∧ ∃ y, M.mem y values ∧
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a i graph ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a y numbering ∧
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d y z graph := by
  intro M V I ω μ cover X R hull rel base length power numbering indices values
    collapsed graph base' length' power' source iso hb hl hp relative indexSet valueSet
    number graphMem numberMem indicesMem valuesMem length'Mem power'Mem
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_owner_power_numbering_to_collapse_l V source iso hb hl hp relative indexSet valueSet number
    graphMem numberMem indicesMem valuesMem length'Mem power'Mem
