import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace
import YesMetaZFC.SetTheory.Collapse.RelationBounded
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement
import Conjectures.YesMetaSetTheory.JensenSteelInternalCollapsePowerBounds.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroSingletonSupport
import Conjectures.YesMetaSetTheory.JensenSteelInternalCollapsePowerBounds.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCollapsedOwnerCriticalPower
import Conjectures.YesMetaSetTheory.JensenSteelInternalCollapsePowerBounds.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessUpperTerminalReadback
import Conjectures.YesMetaSetTheory.JensenSteelInternalCollapsePowerBounds.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreComparisonFixedEmbedding
import Conjectures.YesMetaSetTheory.JensenSteelInternalCollapsePowerBounds.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackConstructionCandidateUnionOrigin
import Conjectures.YesMetaSetTheory.JensenSteelInternalCollapsePowerBounds.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapArchiveHullInterpretation
import Conjectures.YesMetaSetTheory.JensenSteelInternalCollapsePowerBounds.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustChangLevelNamedQuery
import Conjectures.YesMetaSetTheory.JensenSteelInternalCollapsePowerBounds.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalCanonicalWitness

theorem Conjectures.YesMetaSetTheory.JensenSteelInternalCollapsePowerBounds :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l V))
  ∀ {ω μ cover X R hull rel base length power numbering collapsed graph base' length' power' : M.Domain},
    YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ cover X R →
    YesMetaZFC.SetTheory.Wc_iso_d hull rel collapsed graph →
    M.mem hull X → M.mem rel X → M.mem length X → M.mem power X →
    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d base base' graph →
    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d length length' graph →
    YesMetaZFC.SetTheory.InnerModel.Rd_entry_d power power' graph →
    (∀ node, M.mem node hull →
      (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d node power rel ↔ ∀ element, M.mem element hull →
        YesMetaZFC.SetTheory.InnerModel.Rd_entry_d element node rel → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d element base rel)) →
    M.mem numbering X →
    ((∃ indices values, M.IsSetBijectionFromTo I numbering indices values) ∧
      (∀ a b, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a b numbering →
        M.mem a hull ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a length rel ∧ M.mem b hull ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b power rel) ∧
      (∀ a, M.mem a hull → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a length rel →
        ∃ b, M.mem b hull ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b power rel ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a b numbering) ∧
      (∀ b, M.mem b hull → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d b power rel →
        ∃ a, M.mem a hull ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a length rel ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a b numbering)) →
    M.mem graph X → M.mem length' X → M.mem power' X →
    ∃ transported, M.mem transported X ∧
      M.IsSetBijectionFromTo I transported length' power' ∧
      ∀ a, M.mem a power' ↔ M.mem a collapsed ∧ M.MemberSubset a base' := by
  intro M V I ω μ cover X R hull rel base length power numbering collapsed graph
    base' length' power' source iso hullMem relMem lengthMem powerMem hb hl hp relative
    numberingMem number graphMem length'Mem power'Mem
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_owner_power_numbering_to_collapse_of_coded_hull_l V source iso hullMem relMem lengthMem powerMem hb hl hp
    relative numberingMem number graphMem length'Mem power'Mem
