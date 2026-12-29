import Conjectures.YesMetaSetTheory.JensenSteelShortSourceUltrapowerHeight.CoverLeastWitnessTerminalThreshold
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalPoint
import YesMetaZFC.SetTheory.LargeCardinal.Extender.StrengthAgreement
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail

/-! # Claim 5.4 的活动末端延长

读取活动行给出的实际短扩张子及临界点，将末模型已知的一致范围沿临界点以下的恒等映射传递到新末模型。树的长度、末节点与覆盖阈值分别保留。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从真实正常扩张子活动行计算同一箭头的临界点。 -/
theoremₛ js_least_witness_active_critical_l
    {ω sourceModel parentModel targetModel arrow operation κ extenderLength
      extender sourceCarrier sourceRelation parentCarrier parentRelation
      targetCarrier targetRelation sourceAlphabet parentAlphabet : M.Domain}
    (ownerSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω sourceAlphabet sourceCarrier sourceRelation)
    (parentSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω parentAlphabet parentCarrier parentRelation)
    (sourceMem : Smem_d (kp_pair_l (ZF.modelsKP Z)) sourceModel sourceCarrier sourceRelation)
    (parentMem : Smem_d (kp_pair_l (ZF.modelsKP Z)) parentModel parentCarrier parentRelation)
    (targetMem : Smem_d (kp_pair_l (ZF.modelsKP Z)) targetModel targetCarrier targetRelation)
    (targetTransitive : M.TransitiveSet targetCarrier)
    (sourcePower : Sc_power_d sourceCarrier)
    (payload : It_payload_d operation κ extenderLength extender)
    (active : It_active_d Z ω sourceModel parentModel targetModel arrow operation) :
    ∃ criticalImage, Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) parentCarrier arrow κ criticalImage := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨localExtender, agreement, ultra⟩ :=
    active.read_l Z ownerSource parentSource sourceMem parentMem targetMem
      targetTransitive payload
  have ordinalκ : M.IsOrdinal κ :=
    (localExtender.ordinals_l kp ownerSource.transitive ownerSource.code).1
  obtain_dep ⟨_, κSource, _, _, localData⟩ :=
    (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) ownerSource.code).mp localExtender
  simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff] at localData
  have κLength : M.mem κ extenderLength := localData.1.2.2.2.2.1
  obtain_dep ⟨_criticalAlphabet, criticalOwner⟩ := ownerSource.rebase_l κSource
    (ordinalκ.transitive ω localData.1.2.2.1)
    (sc_ordinal_small_l Z ownerSource.omega ownerSource.transitive sourceMem
      ownerSource.theory κSource ordinalκ)
  obtain_dep ⟨_criticalParentAlphabet, criticalParent⟩ :=
    agreement.subset_l.alphabet_l Z criticalOwner parentSource ordinalκ
  have reverseAgreement : Ea_agree_d ω κ parentCarrier sourceCarrier :=
    fun index space subset indexMem spaceMem subsetSpace =>
      (agreement index space subset indexMem spaceMem subsetSpace).symm
  have family := (localExtender.measures_l Z ownerSource.omega
    (criticalOwner.read_source_l Z) criticalOwner.code criticalOwner.theory
    (fun _ space _ spaceMem _ => sourcePower space spaceMem)).transfer_l agreement
  have map := ultra.elementary_l Z parentMem.1 targetMem.1
  obtain_dep ⟨criticalImage, _, image⟩ :=
    map.1.1.2.2 κ criticalParent.cardinal_mem
  exact ⟨criticalImage, ultra.critical_l Z criticalParent family criticalOwner
    reverseAgreement localExtender κLength parentMem targetMem image⟩

/-- 真实正常扩张子的临界单步延长保持末模型在κ以下的一致，并给出新 terminal。
    新树长度是旧高度的后继；本定理不推出κ属于该长度，也不声称κ+1一致。 -/
theoremₛ js_least_witness_active_successor_threshold_l
    {ω oldHeight stage predecessor treeOrder modelTable mapTable moveTable
      newHeight newOrder newModels newMaps sourceModel parentModel targetModel
      arrow operation κ extenderLength extender sourceCarrier sourceRelation
      parentCarrier parentRelation targetCarrier targetRelation sourceAlphabet
      parentAlphabet background : M.Domain}
    {new : Fin 11 → M.Domain}
    (extension : It_extension_d oldHeight stage predecessor treeOrder modelTable
      mapTable moveTable newHeight newOrder newModels newMaps moveTable)
    (newLength : new 0 = newHeight) (newModelTable : new 2 = newModels)
    (moveFunction : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) moveTable)
    (fresh : ∀ operationCode, ¬ Rd_entry_d stage operationCode moveTable)
    (pred : It_pred_d newOrder predecessor oldHeight)
    (sourceRow : Rd_entry_d stage sourceModel newModels)
    (parentRow : Rd_entry_d predecessor parentModel newModels)
    (targetRow : Rd_entry_d oldHeight targetModel newModels)
    (edge : It_map_d newMaps predecessor oldHeight arrow)
    (ownerSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω sourceAlphabet sourceCarrier sourceRelation)
    (parentSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω parentAlphabet parentCarrier parentRelation)
    (sourceMem : Smem_d (kp_pair_l (ZF.modelsKP Z)) sourceModel sourceCarrier sourceRelation)
    (parentMem : Smem_d (kp_pair_l (ZF.modelsKP Z)) parentModel parentCarrier parentRelation)
    (targetMem : Smem_d (kp_pair_l (ZF.modelsKP Z)) targetModel targetCarrier targetRelation)
    (targetTransitive : M.TransitiveSet targetCarrier)
    (sourcePower : Sc_power_d sourceCarrier)
    (payload : It_payload_d operation κ extenderLength extender)
    (active : It_active_d Z ω sourceModel parentModel targetModel arrow operation)
    (agreement : Js_least_witness_agrees_d background parentCarrier κ) :
    ∃ pushedMoves, M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) pushedMoves ∧
      (∀ index operationCode, Rd_entry_d index operationCode pushedMoves ↔
        Rd_entry_d index operationCode moveTable ∨
          index = stage ∧ operationCode = operation) ∧
      It_step_d Z ω newOrder newModels newMaps pushedMoves stage oldHeight ∧
      It_extension_d oldHeight stage predecessor treeOrder modelTable mapTable
        moveTable newHeight newOrder newModels newMaps pushedMoves ∧
      Js_least_witness_agrees_d background targetCarrier κ ∧
      Js_least_witness_terminal_d Z ω background κ new := by
  obtain_dep ⟨pushedMoves, pushedFunction, readMoves, step, extended⟩ :=
    js_least_witness_active_successor_l Z extension moveFunction fresh pred
      sourceRow parentRow targetRow edge active
  obtain_dep ⟨_criticalImage, critical⟩ :=
    js_least_witness_active_critical_l Z ownerSource parentSource sourceMem
      parentMem targetMem targetTransitive sourcePower payload active
  obtain_dep ⟨_, _, ultra⟩ :=
    active.read_l Z ownerSource parentSource sourceMem parentMem targetMem
      targetTransitive payload
  have map := ultra.elementary_l Z parentMem.1 targetMem.1
  have targetAgreement : Js_least_witness_agrees_d background targetCarrier κ := by
    intro point belowκ
    have belowParent : M.mem point parentCarrier :=
      map.1.1.input_mem_of_pairMember (critical.fixed point belowκ)
    constructor
    · intro inBackground
      have inParent : M.mem point parentCarrier :=
        (agreement point belowκ).mp inBackground
      obtain_dep ⟨imagePoint, imageMem, imageEdge⟩ :=
        map.1.1.2.2 point inParent
      have sameImage : imagePoint = point :=
        map.1.1.1.2 point imagePoint point imageEdge (critical.fixed point belowκ)
      exact sameImage ▸ imageMem
    · intro _inTarget
      exact (agreement point belowκ).mpr belowParent
  refine ⟨pushedMoves, pushedFunction, readMoves, step, extended,
    targetAgreement, ?_⟩
  exact ⟨oldHeight, targetModel, targetCarrier, targetRelation,
    newLength.symm ▸ extension.1, newModelTable.symm ▸ targetRow, targetMem.1, targetAgreement⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
