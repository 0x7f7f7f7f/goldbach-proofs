import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackConstructionAncestryAtFirstMovement

/-! # 从实际活动载荷取得认证截段的应用行

认证构造的总性给出实际操作的应用索引。原选用行表的单值性与三元组唯一性
把该应用索引识别为被动候选所见的原索引，随后由原活动行定理排除指定共尾数。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
theoremₛ js_stack_candidate_application_of_archived_move_l
    {ω modelTable moveTable ownerTable rowTable stage p κ L F rowCode rowIndex
      criticalPoint extenderCode : M.Domain}
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (move : Rd_entry_d stage p moveTable) (payload : It_payload_d p κ L F)
    (rowEntry : Rd_entry_d stage rowCode rowTable)
    (rowTag : Rd_triple_d rowCode rowIndex criticalPoint extenderCode) :
    Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable stage rowIndex := by
  obtain_dep ⟨index, application⟩ := moves.total stage p κ L F move payload
  have applicationData := application
  obtain_dep ⟨_, _, otherRow, _, _, _, _, _, _, _, otherEntry, _, otherTag, _⟩ := applicationData
  have same := moves.row_function.2 stage otherRow rowCode otherEntry rowEntry
  subst otherRow
  have sameIndex := (otherTag.unique_l rowTag).1
  exact sameIndex ▸ application

include Z in
theoremₛ js_stack_candidate_certified_cutpoint_actual_row_avoids_cofinality_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable rowTable
      E archiveFn β N stage rowCode rowIndex criticalPoint extenderCode passive τ p κ L F : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (stageMember : M.mem stage constructionLength)
    (archive : Ra_archive_prefix_d archiveFn stage β N passive)
    (archiveMember : M.mem archiveFn N)
    (archiveEntry : Rd_entry_d stage rowCode archiveFn)
    (archiveTable : archiveFn = rowTable)
    (indexedE : Je_seq_indexed_d E)
    (nativeE : Ra_cut_d E N passive)
    (rowMember : M.mem rowCode passive)
    (rowTag : Rd_triple_d rowCode rowIndex criticalPoint extenderCode)
    (move : Rd_entry_d stage p moveTable) (payload : It_payload_d p κ L F)
    (forbidden : ∀ {stage rowIndex rowCode criticalPoint extenderCode : M.Domain},
      Js_stack_active_critical_row_d Z ω constructionLength treeOrder modelTable mapTable
        moveTable ownerTable rowTable stage rowIndex rowCode criticalPoint extenderCode →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint) :
    ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint := by
  have rowEntry : Rd_entry_d stage rowCode rowTable := archiveTable ▸ archiveEntry
  have readApplication index point extender (tag : Rd_triple_d rowCode index point extender) :=
    js_stack_candidate_application_of_archived_move_l Z moves move payload rowEntry tag
  have certified := js_stack_candidate_certified_cutpoint_active_row_l Z tree moves
    stageMember archive archiveMember archiveEntry archiveTable readApplication
    indexedE nativeE rowMember rowTag
  exact forbidden certified.2.2.2.1

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
