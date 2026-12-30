import YesMetaZFC.Model.SetTheory.Source.Elementary
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullRelativePower.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroSingletonSourceClosure
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullRelativePower.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullRelativePower
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullRelativePower.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessUpperFiniteDrops
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullRelativePower.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreComparisonActualRootDichotomy
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullRelativePower.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackConstructionCandidateRangeCoverage
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullRelativePower.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapLeastFiniteChainStage
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullRelativePower.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustChangLevelColourAgreement
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullRelativePower.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalLeastDescription

theorem Conjectures.YesMetaSetTheory.JensenSteelComparedHullRelativePower :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (V : M.Models YesMetaZFC.SetTheory.ZFC),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP (YesMetaZFC.SetTheory.ZFC.models_zf_l V))
  ∀ {ω μ X R c d H S P : M.Domain},
    M.IsOmega ω → M.TransitiveSet X →
    YesMetaZFC.SetTheory.Internal.Smem_d I c X R →
    YesMetaZFC.SetTheory.Internal.Ssub_d I c d X R H S →
    YesMetaZFC.SetTheory.Internal.Selem_d I ω c d →
    M.mem μ H → M.mem P H →
    (∀ A, M.mem A P ↔ M.mem A X ∧ M.MemberSubset A μ) →
    ∀ node, M.mem node H →
      (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d node P S ↔
        ∀ element, M.mem element H →
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d element node S →
          YesMetaZFC.SetTheory.InnerModel.Rd_entry_d element μ S) := by
  intro M V I ω μ X R c d H S P hω trans source sub elementary muHull powerHull power
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_compared_hull_relative_power_l
    V hω trans source sub elementary muHull powerHull power
