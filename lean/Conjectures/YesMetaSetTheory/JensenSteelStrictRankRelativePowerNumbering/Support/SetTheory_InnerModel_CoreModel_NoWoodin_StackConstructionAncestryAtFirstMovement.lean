import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackConstructionCandidateExactCut
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.StackCandidateSelectedCutpointNativeTrace

/-! # 4.19(b) 中实际使用行的原构造来源

这里不假设候选行与原构造选用行之间的全局双向来源关系。对每个实际候选，
只读取选中截点的归档行、同一被动前缀的原生截取，以及行三元组所对应的实际
认证后继步。原生谓词迹识别归档行与实际行码，三元组唯一性把索引送回归造索引，
随后原有活动行生产者给出同一原构造步骤中的真实活动行。

所得生产者直接供现有环境共尾度禁用消费者使用。证明只处理严格被动行；主动顶行
仍在并栈中，但不进入这里的被动前缀读回，也不继承被动行的临界点结论。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 实际候选的选中截点读回。每条被动行在归档函数中有原构造阶段，归档函数就是
    原选用表；同一行三元组的索引给出同一阶段的实际认证应用。该谓词不包含
    原构造行进入候选的正向覆盖，也不包含主动顶行。 -/
def Js_stack_candidate_certified_cutpoint_readback_d
    (Z : M.Models ZF)
    (ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable rowTable
      candidateSet : M.Domain) : Prop :=
  ∀ {candidateCode carrier height passive top : M.Domain},
    M.mem candidateCode candidateSet →
    Rd_quad_d candidateCode carrier height passive top →
    ∃ E archiveFn β N : M.Domain,
      M.mem archiveFn N ∧
      archiveFn = rowTable ∧
      Je_seq_indexed_d E ∧
      Ra_cut_d E N passive ∧
      (∀ rowCode : M.Domain, M.mem rowCode passive →
        ∃ stage : M.Domain,
          M.mem stage constructionLength ∧
          Ra_archive_prefix_d archiveFn stage β N passive ∧
          Rd_entry_d stage rowCode archiveFn) ∧
      (∀ (stage rowCode index criticalPoint extenderCode : M.Domain),
        Rd_entry_d stage rowCode rowTable →
        Rd_triple_d rowCode index criticalPoint extenderCode →
        Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable stage index)

include Z in
/-- 从一条选中截点的实际归档行读出原构造阶段，并把同一行三元组送回该阶段的
    实际索引。原生截取同时证明该行仍在被动前缀中。 -/
theoremₛ js_stack_candidate_certified_cutpoint_active_row_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable rowTable
      E archiveFn β N P stage rowCode rowIndex criticalPoint extenderCode : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (stageMember : M.mem stage constructionLength)
    (archive : Ra_archive_prefix_d archiveFn stage β N P)
    (archiveMember : M.mem archiveFn N)
    (archiveEntry : Rd_entry_d stage rowCode archiveFn)
    (archiveTable : archiveFn = rowTable)
    (readApplication : ∀ (index point extender : M.Domain),
      Rd_triple_d rowCode index point extender →
      Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable stage index)
    (indexedE : Je_seq_indexed_d E)
    (nativeE : Ra_cut_d E N P)
    (rowMember : M.mem rowCode P)
    (rowTag : Rd_triple_d rowCode rowIndex criticalPoint extenderCode) :
    M.mem stage constructionLength ∧
      Rd_entry_d stage rowCode rowTable ∧
      Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable stage rowIndex ∧
      Js_stack_active_critical_row_d Z ω constructionLength treeOrder modelTable mapTable
        moveTable ownerTable rowTable stage rowIndex rowCode criticalPoint extenderCode ∧
      M.mem rowCode P := by
  obtain_dep ⟨F, sourceIdx, originalIndex, traceCritical, row, tracedEntry, triple,
      rowN, _hF, _sourceN, _originalN, _traceCriticalN, _ordinal, _below, _stage,
      _sourceLevel, _indexedF, nativeF, agree⟩ :=
    js_stack_candidate_selected_cutpoint_native_trace_l Z archive archiveMember indexedE nativeE
  have tracedRowEntry : Rd_entry_d stage row rowTable := by
    simpa [archiveTable] using tracedEntry
  have rowEntry : Rd_entry_d stage rowCode rowTable := by
    simpa [archiveTable] using archiveEntry
  have sameRow : row = rowCode :=
    moves.row_function.2 stage row rowCode tracedRowEntry rowEntry
  subst row
  have rowE : M.mem rowCode E := ((ra_cut_iff_l.mp nativeE rowCode).mp rowMember).2
  have rowF : M.mem rowCode F := (agree rowCode rowN).mp rowE
  have rowP : M.mem rowCode P :=
    (ra_cut_iff_l.mp nativeF rowCode).mpr ⟨rowN, rowF⟩
  obtain_dep ⟨sameIndex, sameCritical, sameExtender⟩ := triple.unique_l rowTag
  subst originalIndex
  subst traceCritical
  subst F
  have application := readApplication rowIndex criticalPoint extenderCode rowTag
  exact ⟨stageMember, rowEntry, application,
    js_stack_active_critical_row_of_application_l Z tree moves application rowEntry rowTag,
    rowP⟩

include Z in
/-- 每个实际候选的严格被动行都有原构造活动来源，且阶段、行码和实际索引均相同。
    这是现有并栈共尾度禁用消费者所需的 `activeRows` 输入。 -/
theoremₛ js_stack_candidate_certified_cutpoint_active_rows_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable rowTable
      candidateSet : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (readback : Js_stack_candidate_certified_cutpoint_readback_d Z ω root constructionLength
      treeOrder modelTable mapTable moveTable ownerTable rowTable candidateSet)
    {candidateCode carrier height passive top : M.Domain}
    (candidateMember : M.mem candidateCode candidateSet)
    (candidateData : Rd_quad_d candidateCode carrier height passive top)
    {rowCode rowIndex criticalPoint extenderCode : M.Domain}
    (rowMember : M.mem rowCode passive)
    (rowTag : Rd_triple_d rowCode rowIndex criticalPoint extenderCode) :
    ∃ stage,
      Js_stack_active_critical_row_d Z ω constructionLength treeOrder modelTable mapTable
        moveTable ownerTable rowTable stage rowIndex rowCode criticalPoint extenderCode := by
  obtain_dep ⟨E, archiveFn, β, N, archiveMember, archiveTable, indexedE, nativeE,
    readArchive, readApplication⟩ := readback candidateMember candidateData
  obtain_dep ⟨stage, stageMember, archive, archiveEntry⟩ :=
    readArchive rowCode rowMember
  have rowEntry : Rd_entry_d stage rowCode rowTable := by
    simpa [archiveTable] using archiveEntry
  have applicationAtRow : ∀ (index point extender : M.Domain),
      Rd_triple_d rowCode index point extender →
      Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable stage index :=
    fun index point extender tag =>
      readApplication stage rowCode index point extender rowEntry tag
  have certified := js_stack_candidate_certified_cutpoint_active_row_l Z tree moves
    stageMember archive archiveMember archiveEntry archiveTable applicationAtRow
    indexedE nativeE rowMember rowTag
  exact ⟨stage, certified.2.2.2.1⟩

include Z in
/-- 4.19(b) 的点态环境共尾度禁用条款。这里用选中截点的具体归档读回替代全局
    候选行来源关系，并把所得真实活动行送入已有的并栈消费者。 -/
theoremₛ js_stack_construction_archive_critical_avoids_ambient_cofinality_certified_cut_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable rowTable
      candidateSet stackSequence stackHeight τ : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (readback : Js_stack_candidate_certified_cutpoint_readback_d Z ω root constructionLength
      treeOrder modelTable mapTable moveTable ownerTable rowTable candidateSet)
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
  refine js_stack_archive_critical_avoids_ambient_cofinality_l Z rowBelow recover ?_
    forbidden stackMember rowTag
  intro candidateCode carrier height passive top candidateMember candidateData rowCode rowIndex
    criticalPoint extenderCode rowMember rowTag
  exact js_stack_candidate_certified_cutpoint_active_rows_l Z tree moves readback
    candidateMember candidateData rowMember rowTag

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
