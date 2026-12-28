import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import Conjectures.YesMetaSetTheory.JensenSteelCommonCollapseCriticalCover.CoverComparisonCommonCollapseShell
import Conjectures.YesMetaSetTheory.JensenSteelMovingCriticalPowerInclusion.CoverComparisonOriginalLeg
import Conjectures.YesMetaSetTheory.JensenSteelMovingCriticalPowerInclusion.CoverComparisonRightEqualSuccessor
import Conjectures.YesMetaSetTheory.JensenSteelMovingCriticalPowerInclusion.PhalanxExchangeTailFixed

/-! # Claim 5.6：原比较腿的临界幂固定

原活动腿的实际初等图是原超幂与尾图的复合。临界点以下的逐点固定经内部
成员关系给出原子集像的准确切片；若承载低层本身也被固定，则同一成员关系
与子集保存把低层中的每个子集逐个固定。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 原子集沿实际原比较腿的像仍包含在临界点的像中，并且其在原临界点以下
    的切片与原原子集一致。这里不要求原子集的像等于原子集本身。 -/
theoremₛ js_cover_measure_leg_critical_slice_l
    {ω κMeasure sourceCode targetCode X R Y S f L E t κ κ' B : M.Domain}
    (leg : Js_cover_measure_leg_d V ω κMeasure X sourceCode Y targetCode f L E t)
    (hω : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sourceCode X R) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) targetCode Y S)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X f κ κ')
    (hB : M.mem B X) (sub : M.MemberSubset B κ) :
    ∃ B', M.mem B' Y ∧ Rd_entry_d B B' f ∧ M.MemberSubset B' κ' ∧
      ∀ x, M.mem x κ → (M.mem x B ↔ M.mem x B') := by
  have arrow := leg.elementary_l V source
  obtain_dep ⟨_, _, _, hκκ', _, fixed⟩ := crit
  obtain_dep ⟨B', hB', hBB'⟩ := arrow.1.1.2.2 B hB
  have sub' : M.MemberSubset B' κ' :=
    (arrow.subset_l (ZFC.models_zf_l V) hω tx ty source target hBB' hκκ').mp sub
  refine ⟨B', hB', hBB', sub', ?_⟩
  intro x hx
  exact Smap_d.member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω source target arrow (fixed x hx) hBB'

/-- 从原分支起点读取实际活动腿，再应用临界切片证明。`active_leg_l` 同时
    保留原超幂、同一尾图和它们的复合，因此这里不另造同型比较图。 -/
theoremₛ js_cover_branch_start_critical_slice_l
    {ω a β T Q G E A Degrees N L D r t j s i p e g κ ℓ F c X R d Y S κ' B : M.Domain}
    (start : Js_cover_branch_start_d a β T G E r t s i p e g)
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l V) a β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d (ZFC.models_zf_l V) ω a T Q G D)
    (step : It_step_d (ZFC.models_zf_l V) ω T Q G E i s)
    (sources : ∀ h v, Rd_entry_d h v Q → It_source_d (ZFC.models_zf_l V) ω v)
    (literal : ∀ h v, Rd_entry_d h v Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) v)
    (rootRow : Rd_entry_d r c Q) (rootModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R)
    (tipRow : Rd_entry_d t d Q) (tipModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d Y S)
    (terminal : It_map_d G r t j) (payload : It_payload_d p κ ℓ F)
    (hω : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X j κ κ')
    (hB : M.mem B X) (sub : M.MemberSubset B κ) :
    ∃ B', M.mem B' Y ∧ Rd_entry_d B B' j ∧ M.MemberSubset B' κ' ∧
      ∀ x, M.mem x κ → (M.mem x B ↔ M.mem x B') := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, leg⟩ :=
    Js_cover_branch_start_d.active_leg_l V start tree maps step sources literal
      rootRow rootModel tipRow tipModel terminal payload
  exact js_cover_measure_leg_critical_slice_l V leg hω tx ty rootModel tipModel crit hB sub

/-- 两条实际原比较腿对同一原子集给出相同的临界点以下切片。 -/
theoremₛ js_cover_comparison_critical_atom_slices_l
    {ω κMeasure sourceCode targetCode X R Y S f g L E L' E' t t'
      κ κL' κR' B : M.Domain}
    (leftLeg : Js_cover_measure_leg_d V ω κMeasure X sourceCode Y targetCode f L E t)
    (rightLeg : Js_cover_measure_leg_d V ω κMeasure X sourceCode Y targetCode g L' E' t')
    (hω : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sourceCode X R) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) targetCode Y S)
    (leftCrit : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X f κ κL')
    (rightCrit : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X g κ κR')
    (hB : M.mem B X) (sub : M.MemberSubset B κ) :
    ∃ BL BR, M.mem BL Y ∧ M.mem BR Y ∧
      Rd_entry_d B BL f ∧ Rd_entry_d B BR g ∧
      M.MemberSubset BL κL' ∧ M.MemberSubset BR κR' ∧
      (∀ x, M.mem x κ → (M.mem x B ↔ M.mem x BL)) ∧
      (∀ x, M.mem x κ → (M.mem x B ↔ M.mem x BR)) ∧
      (∀ x, M.mem x κ → (M.mem x BL ↔ M.mem x BR)) := by
  obtain_dep ⟨BL, hBLY, hBL, hBLsub, hBLslice⟩ :=
    js_cover_measure_leg_critical_slice_l V leftLeg hω tx ty source target leftCrit hB sub
  obtain_dep ⟨BR, hBRY, hBR, hBRsub, hBRslice⟩ :=
    js_cover_measure_leg_critical_slice_l V rightLeg hω tx ty source target rightCrit hB sub
  refine ⟨BL, BR, hBLY, hBRY, hBL, hBR, hBLsub, hBRsub, hBLslice, hBRslice, ?_⟩
  intro x hx
  exact (hBLslice x hx).symm.trans (hBRslice x hx)

/-- 当承载低层本身沿两条实际原比较腿固定时，低层中的每个原子集逐个固定。
    这两个函数就是共同坍塌壳所需的 `leftLowerFixed` 与 `rightLowerFixed`。 -/
theoremₛ js_cover_comparison_lower_fixed_l
    {ω κMeasure sourceCode targetCode X R Y S f g L E L' E' t t' C : M.Domain}
    (leftLeg : Js_cover_measure_leg_d V ω κMeasure X sourceCode Y targetCode f L E t)
    (rightLeg : Js_cover_measure_leg_d V ω κMeasure X sourceCode Y targetCode g L' E' t')
    (hω : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sourceCode X R) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) targetCode Y S)
    (leftPoint : ∀ x, M.mem x C → Rd_entry_d x x f)
    (rightPoint : ∀ x, M.mem x C → Rd_entry_d x x g)
    (leftCarrier : Rd_entry_d C C f)
    (rightCarrier : Rd_entry_d C C g) :
    (∀ B, M.mem B X → M.MemberSubset B C → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) B B f) ∧
    (∀ B, M.mem B X → M.MemberSubset B C → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) B B g) := by
  have leftArrow := leftLeg.elementary_l V source
  have rightArrow := rightLeg.elementary_l V source
  constructor
  · intro B hB hBC
    exact leftArrow.fixed_subset_l (ZFC.models_zf_l V) hω tx ty source target leftCarrier leftPoint hB hBC
  · intro B hB hBC
    exact rightArrow.fixed_subset_l (ZFC.models_zf_l V) hω tx ty source target rightCarrier rightPoint hB hBC

/-- 从实际原比较腿直接装配共同壳的临界截段覆盖。承载低层固定的两个前提
    可由原交换截段的尾图固定性提供；本定理只使用其最终固定事实。 -/
theoremₛ js_cover_common_hull_critical_cover_from_original_legs_l
    {ω κMeasure sourceCode targetCode X R Y S f g L E L' E' t t'
      commonSeed lowerLayer criticalSpace labels keys eval tuples targetKeys targetEval : M.Domain}
    (hω : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) sourceCode X R) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) targetCode Y S)
    (leftLeg : Js_cover_measure_leg_d V ω κMeasure X sourceCode Y targetCode f L E t)
    (rightLeg : Js_cover_measure_leg_d V ω κMeasure X sourceCode Y targetCode g L' E' t')
    (left : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) f X Y)
    (right : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) g X Y)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) eval keys X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) targetEval targetKeys Y)
    (tupleSpace : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X tuples)
    (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) keys labels tuples)
    (leftRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X Y labels eval targetEval f)
    (rightRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X Y labels eval targetEval g)
    (commonRead : ∀ y, M.mem y commonSeed ↔
      (∃ x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y f) ∧ (∃ x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y g))
    (leftFixed : ∀ x, M.mem x lowerLayer → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x x f)
    (rightFixed : ∀ x, M.mem x lowerLayer → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x x g)
    (lower : M.MemberSubset criticalSpace lowerLayer)
    (leftCarrier : Rd_entry_d lowerLayer lowerLayer f)
    (rightCarrier : Rd_entry_d lowerLayer lowerLayer g) :
    ∃ pulledSeed hullSet,
      (∀ x, M.mem x pulledSeed ↔
        ∃ y, (M.mem y commonSeed ∨ M.mem y lowerLayer) ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y f) ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X labels eval pulledSeed hullSet ∧
      ∀ B, M.mem B X → M.MemberSubset B criticalSpace → M.mem B hullSet := by
  obtain_dep ⟨leftLowerFixed, rightLowerFixed⟩ :=
    js_cover_comparison_lower_fixed_l V leftLeg rightLeg hω tx ty source target
      leftFixed rightFixed leftCarrier rightCarrier
  exact js_cover_common_hull_critical_cover_l (ZFC.models_zf_l V) hω left right sourceGraph targetGraph
    tupleSpace tableDomain leftRows rightRows commonRead leftFixed rightFixed lower
    leftLowerFixed rightLowerFixed

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
