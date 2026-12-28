import Conjectures.YesMetaSetTheory.JensenSteelComparisonExtenderOverlap.CoverComparisonHull
import Conjectures.YesMetaSetTheory.JensenSteelThickHullIntersectionCollapse.ThickHullCollapse

/-! # §5.6 旧根反证的共同坍塌壳

沿原左右比较箭头拉回共同厚交种子，先证明临界截段中的每个原子集进入
共同司寇伦壳，再把该壳实际坍塌到同一个传递终点。临界截段完整包含在源壳中，
故传递坍塌固定壳中属于该截段的子集。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (modelZF : M.Models ZF)

private theoremₛ js_cover_common_hull_mem_of_lower_l
    {ω sourceCarrier leftMap rightMap commonSeed lowerLayer
      pulledSeed hullSet criticalSpace labels eval : M.Domain}
    (readPulled : ∀ x, M.mem x pulledSeed ↔
      ∃ y, (M.mem y commonSeed ∨ M.mem y lowerLayer) ∧ M.PairMember (kp_pair_l (ZF.modelsKP modelZF)) x y leftMap)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP modelZF)) ω sourceCarrier labels eval pulledSeed hullSet)
    (commonRead : ∀ y, M.mem y commonSeed ↔
      (∃ x, M.PairMember (kp_pair_l (ZF.modelsKP modelZF)) x y leftMap) ∧ (∃ x, M.PairMember (kp_pair_l (ZF.modelsKP modelZF)) x y rightMap))
    (leftLowerFixed : ∀ B, M.mem B sourceCarrier → M.MemberSubset B lowerLayer →
      M.PairMember (kp_pair_l (ZF.modelsKP modelZF)) B B leftMap)
    (rightLowerFixed : ∀ B, M.mem B sourceCarrier → M.MemberSubset B lowerLayer →
      M.PairMember (kp_pair_l (ZF.modelsKP modelZF)) B B rightMap)
    (lower : M.MemberSubset criticalSpace lowerLayer)
    {B : M.Domain} (hBX : M.mem B sourceCarrier) (hBD : M.MemberSubset B criticalSpace) :
    M.mem B hullSet := by
  have belowLower : M.MemberSubset B lowerLayer :=
    fun x hx => lower x (hBD x hx)
  have inCommon : M.mem B commonSeed :=
    (commonRead B).mpr ⟨⟨B, leftLowerFixed B hBX belowLower⟩,
      ⟨B, rightLowerFixed B hBX belowLower⟩⟩
  exact hull.1 B ((readPulled B).mpr ⟨B, Or.inl inCommon,
    leftLowerFixed B hBX belowLower⟩)

/-- 共同厚交种子的拉回壳覆盖实际临界截段。左右箭头在该截段上的逐点固定
    与集合固定性把每个原子集保留在共同值域中。 -/
theoremₛ js_cover_common_hull_critical_cover_l
    {ω sourceCarrier targetCarrier leftMap rightMap commonSeed lowerLayer criticalSpace
      labels keys eval tuples targetKeys targetEval : M.Domain}
    (hω : M.IsOmega ω)
    (left : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP modelZF)) leftMap sourceCarrier targetCarrier)
    (right : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP modelZF)) rightMap sourceCarrier targetCarrier)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP modelZF)) eval keys sourceCarrier)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP modelZF)) targetEval targetKeys targetCarrier)
    (tupleSpace : Fseq_space_d (kp_pair_l (ZF.modelsKP modelZF)) ω sourceCarrier tuples)
    (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP modelZF)) keys labels tuples)
    (leftRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP modelZF)) ω sourceCarrier targetCarrier labels eval targetEval leftMap)
    (rightRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP modelZF)) ω sourceCarrier targetCarrier labels eval targetEval rightMap)
    (commonRead : ∀ y, M.mem y commonSeed ↔
      (∃ x, M.PairMember (kp_pair_l (ZF.modelsKP modelZF)) x y leftMap) ∧ (∃ x, M.PairMember (kp_pair_l (ZF.modelsKP modelZF)) x y rightMap))
    (leftFixed : ∀ x, M.mem x lowerLayer → M.PairMember (kp_pair_l (ZF.modelsKP modelZF)) x x leftMap)
    (rightFixed : ∀ x, M.mem x lowerLayer → M.PairMember (kp_pair_l (ZF.modelsKP modelZF)) x x rightMap)
    (lower : M.MemberSubset criticalSpace lowerLayer)
    (leftLowerFixed : ∀ B, M.mem B sourceCarrier → M.MemberSubset B lowerLayer →
      M.PairMember (kp_pair_l (ZF.modelsKP modelZF)) B B leftMap)
    (rightLowerFixed : ∀ B, M.mem B sourceCarrier → M.MemberSubset B lowerLayer →
      M.PairMember (kp_pair_l (ZF.modelsKP modelZF)) B B rightMap) :
    ∃ pulledSeed hullSet,
      (∀ x, M.mem x pulledSeed ↔
        ∃ y, (M.mem y commonSeed ∨ M.mem y lowerLayer) ∧ M.PairMember (kp_pair_l (ZF.modelsKP modelZF)) x y leftMap) ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP modelZF)) ω sourceCarrier labels eval pulledSeed hullSet ∧
      ∀ B, M.mem B sourceCarrier → M.MemberSubset B criticalSpace → M.mem B hullSet := by
  obtain_dep ⟨pulledSeed, hullSet, readPulled, hull, _, _⟩ :=
    js_cover_common_hull_l modelZF hω left right sourceGraph targetGraph tupleSpace tableDomain
      leftRows rightRows (fun y hy => (commonRead y).mp hy) leftFixed rightFixed
  refine ⟨pulledSeed, hullSet, readPulled, hull, ?_⟩
  intro B hBX hBD
  exact js_cover_common_hull_mem_of_lower_l modelZF readPulled hull commonRead
    leftLowerFixed rightLowerFixed lower hBX hBD

/-- 坍塌共同拉回壳，得到临界截段上从源载体到实际坍塌壳的覆盖。 -/
theoremₛ js_cover_common_collapse_shell_l
    {ω sourceCarrier leftMap rightMap commonSeed lowerLayer criticalSpace labels keys eval
      sourceCode sourceRelation skolemPoint skolemCodes skolemRelation
      skolemLabels skolemDomain skolemGraph pulledSeed hullSet : M.Domain}
    (hω : M.IsOmega ω)
    (transSource : M.TransitiveSet sourceCarrier)
    (source : Smem_d (kp_pair_l (ZF.modelsKP modelZF)) sourceCode sourceCarrier sourceRelation)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP modelZF)) eval keys sourceCarrier)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP modelZF)) ω sourceCode sourceCarrier skolemPoint skolemCodes
      skolemRelation skolemLabels skolemDomain skolemGraph)
    (labelSubset : M.MemberSubset skolemLabels labels)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP modelZF)) a x skolemGraph → M.PairMember (kp_pair_l (ZF.modelsKP modelZF)) a x eval)
    (commonRead : ∀ y, M.mem y commonSeed ↔
      (∃ x, M.PairMember (kp_pair_l (ZF.modelsKP modelZF)) x y leftMap) ∧ (∃ x, M.PairMember (kp_pair_l (ZF.modelsKP modelZF)) x y rightMap))
    (lower : M.MemberSubset criticalSpace lowerLayer)
    (criticalTransitive : M.TransitiveSet criticalSpace)
    (leftFixed : ∀ x, M.mem x lowerLayer → M.PairMember (kp_pair_l (ZF.modelsKP modelZF)) x x leftMap)
    (leftLowerFixed : ∀ B, M.mem B sourceCarrier → M.MemberSubset B lowerLayer →
      M.PairMember (kp_pair_l (ZF.modelsKP modelZF)) B B leftMap)
    (rightLowerFixed : ∀ B, M.mem B sourceCarrier → M.MemberSubset B lowerLayer →
      M.PairMember (kp_pair_l (ZF.modelsKP modelZF)) B B rightMap)
    (readPulled : ∀ x, M.mem x pulledSeed ↔
      ∃ y, (M.mem y commonSeed ∨ M.mem y lowerLayer) ∧ M.PairMember (kp_pair_l (ZF.modelsKP modelZF)) x y leftMap)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP modelZF)) ω sourceCarrier labels eval pulledSeed hullSet)
    (hullSpec : ∀ x, M.mem x hullSet ↔
      Js_thick_def_member_d (kp_pair_l (ZF.modelsKP modelZF)) ω sourceCarrier labels eval pulledSeed x) :
    ∃ collapsed collapseMap, M.TransitiveSet collapsed ∧
      Mc_iso_d hullSet collapsed collapseMap ∧
      ∀ B, M.mem B sourceCarrier → M.MemberSubset B criticalSpace →
        M.mem B collapsed ∧ Rd_entry_d B B collapseMap := by
  obtain_dep ⟨definableHull, collapsed, collapseMap, _, _, _, definition,
      transCollapsed, collapse, _, _, _, _, _⟩ :=
    js_thick_def_collapse_l modelZF hω transSource source sourceGraph skolem labelSubset rows
      (U := pulledSeed)
  have sameHull : definableHull = hullSet :=
    modelZF.1.eq_of_same_members definableHull hullSet fun x =>
      (definition x).trans (hullSpec x).symm
  have collapseHull : Mc_iso_d hullSet collapsed collapseMap := by
    simpa only [sameHull] using collapse
  have segmentInHull : M.MemberSubset criticalSpace hullSet := by
    intro x hx
    have below := lower x hx
    exact hull.1 x ((readPulled x).mpr ⟨x, Or.inr below, leftFixed x below⟩)
  refine ⟨collapsed, collapseMap, transCollapsed, collapseHull, ?_⟩
  intro B hBX hBD
  have inHull : M.mem B hullSet :=
    js_cover_common_hull_mem_of_lower_l modelZF readPulled hull commonRead
      leftLowerFixed rightLowerFixed lower hBX hBD
  obtain_dep ⟨image, imageMem, entry⟩ := collapseHull.function.2.1 B inHull
  have foundation := ZF.models_kpi_l modelZF
  have value := collapseHull.toMc_map_d.canonical_l foundation transCollapsed entry
  have fixed := mc_fixed_subset_l foundation criticalTransitive segmentInHull hBD value
  subst image
  exact ⟨imageMem, entry⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
