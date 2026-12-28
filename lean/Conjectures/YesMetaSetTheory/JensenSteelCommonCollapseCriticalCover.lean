import Conjectures.YesMetaSetTheory.JensenSteelThickHullTwoGapHistory.ThickHullGapRecursion
import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax
import YesMetaZFC.SetTheory.Collapse.Mostowski
import Conjectures.YesMetaSetTheory.JensenSteelCommonCollapseCriticalCover.CoverComparisonCommonCollapseShell

theorem Conjectures.YesMetaSetTheory.JensenSteelCommonCollapseCriticalCover :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  ∀ {ω sourceCarrier leftMap rightMap commonSeed lowerLayer criticalSpace labels keys eval
      sourceCode sourceRelation skolemPoint skolemCodes skolemRelation
      skolemLabels skolemDomain skolemGraph pulledSeed hullSet : M.Domain}
    (hω : M.IsOmega ω)
    (transSource : M.TransitiveSet sourceCarrier)
    (source : YesMetaZFC.SetTheory.Internal.Smem_d I sourceCode sourceCarrier sourceRelation)
    (sourceGraph : M.IsSetFunctionFromTo I eval keys sourceCarrier)
    (skolem : YesMetaZFC.SetTheory.Internal.Ssk_d I ω sourceCode sourceCarrier skolemPoint skolemCodes
      skolemRelation skolemLabels skolemDomain skolemGraph)
    (labelSubset : M.MemberSubset skolemLabels labels)
    (rows : ∀ a x, M.PairMember I a x skolemGraph → M.PairMember I a x eval)
    (commonRead : ∀ y, M.mem y commonSeed ↔
      (∃ x, M.PairMember I x y leftMap) ∧ (∃ x, M.PairMember I x y rightMap))
    (lower : M.MemberSubset criticalSpace lowerLayer)
    (criticalTransitive : M.TransitiveSet criticalSpace)
    (leftFixed : ∀ x, M.mem x lowerLayer → M.PairMember I x x leftMap)
    (leftLowerFixed : ∀ B, M.mem B sourceCarrier → M.MemberSubset B lowerLayer →
      M.PairMember I B B leftMap)
    (rightLowerFixed : ∀ B, M.mem B sourceCarrier → M.MemberSubset B lowerLayer →
      M.PairMember I B B rightMap)
    (readPulled : ∀ x, M.mem x pulledSeed ↔
      ∃ y, (M.mem y commonSeed ∨ M.mem y lowerLayer) ∧ M.PairMember I x y leftMap)
    (hull : YesMetaZFC.SetTheory.Fc_hull_d I ω sourceCarrier labels eval pulledSeed hullSet)
    (hullSpec : ∀ x, M.mem x hullSet ↔
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_def_member_d I ω sourceCarrier labels eval pulledSeed x),
    ∃ collapsed collapseMap, M.TransitiveSet collapsed ∧
      YesMetaZFC.SetTheory.Mc_iso_d hullSet collapsed collapseMap ∧
      ∀ B, M.mem B sourceCarrier → M.MemberSubset B criticalSpace →
        M.mem B collapsed ∧ Row B B collapseMap := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_common_collapse_shell_l
