import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace
import YesMetaZFC.SetTheory.Collapse.Uniqueness
import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement
import Conjectures.YesMetaSetTheory.JensenSteelThickHullFiniteSupport.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingStabilizationUltrapowerStep
import Conjectures.YesMetaSetTheory.JensenSteelThickHullFiniteSupport.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessUpperTailGeometry
import Conjectures.YesMetaSetTheory.JensenSteelThickHullFiniteSupport.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverOwnerFirstMovementPowerBound
import Conjectures.YesMetaSetTheory.JensenSteelThickHullFiniteSupport.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreFirstExchangeBound
import Conjectures.YesMetaSetTheory.JensenSteelThickHullFiniteSupport.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackConstructionAncestryAtFirstMovement
import Conjectures.YesMetaSetTheory.JensenSteelThickHullFiniteSupport.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapArchivePrefixInvariant
import Conjectures.YesMetaSetTheory.JensenSteelThickHullFiniteSupport.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapFiniteSupportDerivation
import Conjectures.YesMetaSetTheory.JensenSteelThickHullFiniteSupport.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustBoundedSequenceDecoder

theorem Conjectures.YesMetaSetTheory.JensenSteelThickHullFiniteSupport :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l
    (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l V))
  ∀ {ω ν K X R K' B R' c d n D D' P t j hull Fc : M.Domain}
    (hω : M.IsOmega ω)
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ν K X R) (target : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ν K' B R')
    (sourceMem : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (targetMem : YesMetaZFC.SetTheory.Internal.Smem_d I d B R')
    (hν : M.IsOrdinal ν) (inside : M.MemberSubset B X)
    (collapse : YesMetaZFC.SetTheory.Mc_iso_d hull B Fc)
    (hullProperty : ∀ A, M.mem A X → M.MemberSubset A ν →
      ∃ a, M.mem a hull ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a A Fc)
    (map : YesMetaZFC.SetTheory.Internal.Smap_d I ω d c B X j)
    (hn : M.mem n ω) (space : YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d ν n D) (hDX : M.mem D X)
    (hP : ∀ A, M.mem A P ↔ M.mem A X ∧ M.MemberSubset A D)
    (complements : ∀ A, M.mem A P → ∃ B, M.mem B P ∧
      ∀ x, M.mem x B ↔ M.mem x D ∧ ¬ M.mem x A)
    (hD' : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d D D' j) (htD' : M.mem t D')
    (fixedLow : ∀ a, YesMetaZFC.SetTheory.InnerModel.Fn0_d n ν a → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a a j),
    ∃ U,
      (∀ A, M.mem A U ↔ M.mem A P ∧
        ∃ A', YesMetaZFC.SetTheory.InnerModel.Rd_entry_d A A' j ∧ M.mem t A') ∧
      (YesMetaZFC.SetTheory.InnerModel.Fn0_d n ν t → ∀ A, M.mem A P → (M.mem A U ↔ M.mem t A)) ∧
      M.mem D U ∧
      (∀ A, M.mem A P → ∃ B, M.mem B P ∧
        (∀ x, M.mem x B ↔ M.mem x D ∧ ¬ M.mem x A) ∧
        (M.mem A U ↔ ¬ M.mem B U)) := by
  intro M V I
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_thick_hull_derived_finite_power_filter_l V
