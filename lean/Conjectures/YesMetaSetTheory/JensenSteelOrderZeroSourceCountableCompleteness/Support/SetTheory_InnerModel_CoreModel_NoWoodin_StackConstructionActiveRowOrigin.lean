import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackThickForbiddenCriticalPoints

/-! # 从原树选用表构造实际活动行集

在原树的阶段序数中分离有实际索引活动的阶段，从原选用表逐阶段取值。
首次出现由同一个实际行码的非空阶段纤维给出。

现有并栈消费者可从原活动行集的任一精确被动前缀返回原树中的同一扩张子行。
仍需用论文的构造证明原候选的被动序列是这个活动行集的精确前缀。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 首次认证活动展开为原树中的真实活动行。行函数唯一性只识别同一个
    行码，三元组唯一性只识别同一个临界点和完整扩张子码。 -/
theoremₛ js_stack_active_critical_row_of_application_l
    (Z : M.Models ZF)
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable rowTable
     stage rowIndex rowCode criticalPoint extenderCode : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (application : Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable
      stage rowIndex)
    (rowEntry : Rd_entry_d stage rowCode rowTable)
    (rowTag : Rd_triple_d rowCode rowIndex criticalPoint extenderCode) :
    Js_stack_active_critical_row_d Z ω constructionLength treeOrder modelTable mapTable
      moveTable ownerTable rowTable stage rowIndex rowCode criticalPoint extenderCode := by
  have rowOrdinal : M.IsOrdinal rowIndex := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ordinal, _⟩ := application
    exact ordinal
  obtain_dep ⟨successor, predecessor, sourceCode, targetCode, carrierCode, mapCode,
    payloadCode, payloadCritical, payloadLength, payloadExtender, ownerSet, selectedRow,
    selectedExtender, successorMember, successorStage, predecessorEdge, sourceEntry,
    targetEntry, carrierEntry, arrow, payloadEntry, payload, active, ownerEntry,
    selectedEntry, selectedOwner, selectedTag, restriction⟩ :=
    application.original_step_l Z tree
  have sameRow : selectedRow = rowCode :=
    moves.row_function.2 stage selectedRow rowCode selectedEntry rowEntry
  subst selectedRow
  obtain ⟨_, sameCritical, sameExtender⟩ := selectedTag.unique_l rowTag
  subst payloadCritical
  subst selectedExtender
  exact ⟨successor, predecessor, sourceCode, targetCode, carrierCode, mapCode,
    payloadCode, payloadLength, payloadExtender, ownerSet,
    successorMember, successorStage, predecessorEdge, sourceEntry, targetEntry,
    carrierEntry, arrow, payloadEntry, payload, active, ownerEntry, rowEntry,
    selectedOwner, rowTag, rowOrdinal, restriction⟩

/-- 实际活动阶段的选用行值域，由原阶段序数和原选用表构造。 -/
theoremₛ js_stack_selected_construction_rows_l
    {ω root length order models maps moves owners selected : M.Domain}
    (tree : It_tree_core_d Z ω root length order models maps moves)
    (table : Steel_indexed_moves_d Z ω models moves owners selected) :
    ∃ D E,
      (∀ i, M.mem i D ↔ M.mem i length ∧
        ∃ lam, Steel_indexed_application_d ω models moves owners selected i lam) ∧
      (∀ r, M.mem r E ↔ ∃ i, M.mem i D ∧ Rd_entry_d i r selected) ∧
      ∀ r, M.mem r E → ∃ first lam,
        M.mem first D ∧ Rd_entry_d first r selected ∧
        Steel_indexed_application_d ω models moves owners selected first lam ∧
        ∀ earlier, M.mem earlier first → ¬ (M.mem earlier D ∧ Rd_entry_d earlier r selected) := by
  obtainₛ D, readD := ⟪i ∈ length | ∃ lam,
    Steel_indexed_application_d(ω,models,moves,owners,selected,i,lam)⟫
  obtainₛ E, readE := ⟪i ∈ D ↦ r | rd_entry0_sat_l(i,r,selected)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i hi
    obtain_dep ⟨_, lam, application⟩ := (readD i).mp hi
    obtain_dep ⟨_, _, r, _, _, _, _, _, _, _, hr, _⟩ := application
    exact ⟨r, hr⟩
  case unique =>
    intro i _ r s hr hs
    exact table.row_function.2 i r s hr hs
  refine ⟨D, E, readD, readE, ?_⟩
  intro r hr
  obtainₛ A, readA := ⟪i ∈ D | rd_entry0_sat_l(i,r,selected)⟫
  obtain_dep ⟨i, iD, iRow⟩ := (readE r).mp hr
  have nonempty : ∃ i, M.mem i A := ⟨i, (readA i).mpr ⟨iD, iRow⟩⟩
  obtain_dep ⟨first, firstA, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z) nonempty
  obtain ⟨firstD, firstRow⟩ := (readA first).mp firstA
  obtain_dep ⟨_, lam, application⟩ := (readD first).mp firstD
  exact ⟨first, lam, firstD, firstRow, application,
    fun earlier before h => minimal earlier ((readA earlier).mpr h) before⟩

/-- 把同一个并栈行原样交给已有的环境共尾度禁用消费者。 -/
theoremₛ js_stack_construction_archive_critical_avoids_ambient_cofinality_l
    (Z : M.Models ZF)
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable rowTable
     candidateSet stackSequence stackHeight τ : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (candidateCut : ∀ {E : M.Domain},
      (∀ r, M.mem r E ↔ ∃ stage index, M.mem stage constructionLength ∧
        Rd_entry_d stage r rowTable ∧
        Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable stage index) →
      ∀ {candidateCode carrier height passive top : M.Domain},
        M.mem candidateCode candidateSet →
        Rd_quad_d candidateCode carrier height passive top →
        Je_seq_passive_cut_d E height passive)
    (rowBelow : ∀ rowCode : M.Domain, M.mem rowCode stackSequence →
      Je_seq_index_below_d rowCode stackHeight)
    (recover : ∀ heightIndex : M.Domain, M.mem heightIndex stackHeight →
      ∃ candidateCode carrier height passive top : M.Domain,
        M.mem candidateCode candidateSet ∧
        Rd_quad_d candidateCode carrier height passive top ∧
        M.mem heightIndex height ∧
        ∀ rowIndex criticalPoint extenderCode rowCode : M.Domain,
          Rd_triple_d rowCode rowIndex criticalPoint extenderCode →
          (rowIndex = heightIndex ∨ M.mem rowIndex heightIndex) →
          (M.mem rowCode stackSequence ↔ M.mem rowCode passive))
    (forbidden : ∀ {stage rowIndex rowCode criticalPoint extenderCode : M.Domain},
      Js_stack_active_critical_row_d Z ω constructionLength treeOrder modelTable mapTable
        moveTable ownerTable rowTable stage rowIndex rowCode criticalPoint extenderCode →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint)
    {rowCode rowIndex criticalPoint extenderCode : M.Domain}
    (stackMember : M.mem rowCode stackSequence)
    (rowTag : Rd_triple_d rowCode rowIndex criticalPoint extenderCode) :
    ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint := by
  obtain_dep ⟨D, E, readD, readE, first⟩ := js_stack_selected_construction_rows_l Z tree moves
  have readConstruction r : M.mem r E ↔ ∃ stage index, M.mem stage constructionLength ∧
      Rd_entry_d stage r rowTable ∧
      Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable stage index := by
    constructor
    · intro h
      obtain_dep ⟨stage, hD, hRow⟩ := (readE r).mp h
      obtain_dep ⟨bound, index, active⟩ := (readD stage).mp hD
      exact ⟨stage, index, bound, hRow, active⟩
    · rintro ⟨stage, index, bound, hRow, active⟩
      exact (readE r).mpr ⟨stage, (readD stage).mpr ⟨bound, index, active⟩, hRow⟩
  refine js_stack_archive_critical_avoids_ambient_cofinality_l Z rowBelow recover ?_
    forbidden stackMember rowTag
  intro candidateCode carrier height passive top candidateMember candidateData r index k F hr tag
  have cut := candidateCut readConstruction candidateMember candidateData
  obtain_dep ⟨stage, lam, _, row, application, _⟩ := first r ((cut r).mp hr).1
  have indexEq : lam = index := by
    obtain_dep ⟨_, _, r', _, _, _, _, _, _, _, row', _, other, _⟩ := application
    have eq := moves.row_function.2 stage r' r row' row
    subst r'
    exact (other.unique_l tag).1
  subst lam
  exact ⟨stage, js_stack_active_critical_row_of_application_l Z tree moves application row tag⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
