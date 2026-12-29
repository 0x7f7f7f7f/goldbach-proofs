import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
import YesMetaZFC.SetTheory.Collapse.Uniqueness
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement
import Conjectures.YesMetaSetTheory.JensenSteelThickHullSubsetTrace.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingStabilizationLeastMeasure
import Conjectures.YesMetaSetTheory.JensenSteelThickHullSubsetTrace.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessTerminalLegsFromColimit
import Conjectures.YesMetaSetTheory.JensenSteelThickHullSubsetTrace.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverOwnerFirstDisagreementCriticalRank
import Conjectures.YesMetaSetTheory.JensenSteelThickHullSubsetTrace.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreStablePhalanxAppend
import Conjectures.YesMetaSetTheory.JensenSteelThickHullSubsetTrace.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackConstructionCandidateExactCut
import Conjectures.YesMetaSetTheory.JensenSteelThickHullSubsetTrace.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapArchiveNextSchema
import Conjectures.YesMetaSetTheory.JensenSteelThickHullSubsetTrace.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapDerivedExtenderMeasures
import Conjectures.YesMetaSetTheory.JensenSteelThickHullSubsetTrace.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustStationaryLowTrace
import Conjectures.YesMetaSetTheory.JensenSteelThickHullSubsetTrace.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustWitnessEnumerationMap

theorem Conjectures.YesMetaSetTheory.JensenSteelThickHullSubsetTrace :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l V))
  ∀ {X hull B Fc j ν A : M.Domain}
    (collapse : YesMetaZFC.SetTheory.Mc_iso_d hull B Fc)
    (entries : ∀ x y, M.PairMember I y x j ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y Fc)
    (fixed : ∀ α, M.mem α ν → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d α α j)
    (hullProperty : ∀ D, M.mem D X → M.MemberSubset D ν →
      ∃ a, M.mem a hull ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a D Fc)
    (hA : M.mem A X) (hsub : M.MemberSubset A ν),
    ∃ a C, M.mem a hull ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a A Fc ∧ M.mem A B ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d A a j ∧
      (∀ x, M.mem x C ↔ M.mem x a ∧ M.mem x ν) ∧ C = A := by
  intro M V I
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_thick_hull_inverse_subset_trace_l V
