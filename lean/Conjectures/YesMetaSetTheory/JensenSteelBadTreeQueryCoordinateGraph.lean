import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeQueryCoordinateGraph.CoverCollapsingSourceCardinalIndices
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeQueryCoordinateGraph.CoverCountableBadTreeSelectedRootGraph
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeQueryCoordinateGraph.CoverEarlyRootCanonicalWitnessAssignment
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeQueryCoordinateGraph.CoverLeastWitnessActiveLimitFactor
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeQueryCoordinateGraph.CoverLeastWitnessPassiveLimitSource
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeQueryCoordinateGraph.CoverReflectedPrototypeHeightTable
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeQueryCoordinateGraph.LocalCoreOldRootSelectedReadback
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeQueryCoordinateGraph.StackCandidateCollapsedInitialSegment

theorem Conjectures.YesMetaSetTheory.JensenSteelBadTreeQueryCoordinateGraph :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω κ Ksrc C' R' c' Pool Atoms Raw Number : M.Domain}
    (target : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ Ksrc C' R')
    (mc' : YesMetaZFC.SetTheory.Internal.Smem_d I c' C' R')
    (number : M.IsSetInjectionFromTo I Number Pool ω)
    (raw : YesMetaZFC.SetTheory.InnerModel.Fn0_d Pool Atoms Raw)
    (hPool : M.mem Pool C') (hAtoms : M.mem Atoms C')
    (hNumber : M.mem Number C') (hRaw : M.mem Raw C'),
    ∃ Slots Rows, M.mem Slots C' ∧ M.mem Rows C' ∧
      M.MemberSubset Slots ω ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d Slots Atoms Rows ∧
      ∀ k p, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d k p Rows ↔ M.mem k Slots ∧
        ∃ q, M.mem q Pool ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q k Number ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d q p Raw := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_countable_bad_tree_coordinate_rows_l
