import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackConstructionActiveRowOrigin
import Conjectures.YesMetaSetTheory.JensenSteelStackSequenceComparisonAndUnion.StackSequenceUnion

/-! # 原构造行与候选被动序列的精确截取

实际认证后继步给出原构造的选用行，候选的极限并给出这些行的共同序列。
这里把实际候选迹的两条行来源关系作为输入：每条原选用行进入某个候选的
被动序列，且每条候选被动行回到一个原构造选用步。由极限并的逐候选被动
截取，随即得到任意候选高度处的精确行集截取。主动顶行留在并序列中，但其
索引等于高度，故不属于严格被动截取。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 实际候选迹的行来源。第一方向把原认证后继步的选用行送入某个候选的
    被动序列；第二方向把任一候选被动行送回原构造的同一选用步。这里没有
    输入任何逐候选高度的精确被动截取。 -/
def Js_stack_candidate_row_ancestry_d
    (Z : M.Models ZF)
    (ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable rowTable
      candidateSet : M.Domain) : Prop :=
  (∀ {stage index rowCode : M.Domain},
      M.mem stage constructionLength →
      Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable stage index →
      Rd_entry_d stage rowCode rowTable →
      ∃ candidateCode carrier height passive top,
        M.mem candidateCode candidateSet ∧
        Rd_quad_d candidateCode carrier height passive top ∧
        M.mem rowCode passive) ∧
  (∀ {candidateCode carrier height passive top rowCode : M.Domain},
      M.mem candidateCode candidateSet →
      Rd_quad_d candidateCode carrier height passive top →
      M.mem rowCode passive →
      ∃ stage index, M.mem stage constructionLength ∧
        Rd_entry_d stage rowCode rowTable ∧
        Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable stage index)

include Z in
/-- 极限并的行集正是原构造的实际选用行集。反向使用候选被动行的原构造
    来源，正向使用原认证后继步的候选迹来源；两者都不是逐候选精确截取。 -/
theoremₛ js_stack_construction_rows_limit_union_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable rowTable
      candidateSet constructionRows : M.Domain}
    (ordinal : ∀ {r X η P A}, M.mem r candidateSet → Rd_quad_d r X η P A →
      M.IsOrdinal η)
    (higher : ∀ {r X η P A}, M.mem r candidateSet → Rd_quad_d r X η P A →
      ∃ s Y ζ Q B, M.mem s candidateSet ∧ Rd_quad_d s Y ζ Q B ∧ M.mem η ζ)
    (comparable : ∀ {r s X η P A Y ζ Q B}, M.mem r candidateSet → M.mem s candidateSet →
      Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B →
      Js_stack_sequence_comparison_d X η P A Y ζ Q B)
    (ancestry : Js_stack_candidate_row_ancestry_d Z ω root constructionLength treeOrder
      modelTable mapTable moveTable ownerTable rowTable candidateSet)
    (readConstruction : ∀ r, M.mem r constructionRows ↔ ∃ stage index,
      M.mem stage constructionLength ∧ Rd_entry_d stage r rowTable ∧
      Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable stage index) :
    ∃ stackRows,
      (∀ p, M.mem p stackRows ↔ ∃ r X η P A,
        M.mem r candidateSet ∧ Rd_quad_d r X η P A ∧ M.mem p P) ∧
      Je_seq_indexed_d stackRows ∧
      (∀ {r X η P A}, M.mem r candidateSet → Rd_quad_d r X η P A →
        Je_seq_passive_cut_d stackRows η P ∧ Js_stack_top_rows_d stackRows η A) ∧
      (∀ p, M.mem p constructionRows ↔ M.mem p stackRows) := by
  obtain_dep ⟨stackRows, members, indexed, cuts⟩ :=
    js_stack_sequence_union_l Z ordinal higher comparable
  refine ⟨stackRows, members, indexed, cuts, ?_⟩
  intro p
  constructor
  · intro hp
    obtain_dep ⟨stage, index, bound, rowEntry, application⟩ :=
      (readConstruction p).mp hp
    obtain_dep ⟨candidateCode, carrier, height, passive, top, candidateMember,
      candidateData, hpPassive⟩ := ancestry.1 bound application rowEntry
    exact (members p).mpr ⟨candidateCode, carrier, height, passive, top,
      candidateMember, candidateData, hpPassive⟩
  · intro hp
    obtain_dep ⟨candidateCode, carrier, height, passive, top, candidateMember,
      candidateData, hpPassive⟩ := (members p).mp hp
    obtain_dep ⟨stage, index, bound, rowEntry, application⟩ :=
      ancestry.2 candidateMember candidateData hpPassive
    exact (readConstruction p).mpr ⟨stage, index, bound, rowEntry, application⟩

include Z in
/-- 候选被动行通过同一个实际认证后继步回到原构造。行函数唯一性识别行码，
    三元组唯一性识别选用索引，故原步骤同时认证该被动行的活动来源。 -/
theoremₛ js_stack_candidate_passive_row_application_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable rowTable
      candidateSet stackRows : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    {candidateCode carrier height passive top rowCode : M.Domain}
    (candidateMember : M.mem candidateCode candidateSet)
    (candidateData : Rd_quad_d candidateCode carrier height passive top)
    (indexed : Je_seq_indexed_d stackRows)
    (cut : Je_seq_passive_cut_d stackRows height passive)
    (ancestry : Js_stack_candidate_row_ancestry_d Z ω root constructionLength treeOrder
      modelTable mapTable moveTable ownerTable rowTable candidateSet)
    (rowMember : M.mem rowCode passive) :
    ∃ stage index criticalPoint extenderCode,
      M.mem stage constructionLength ∧ Rd_entry_d stage rowCode rowTable ∧
      Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable stage index ∧
      Js_stack_active_critical_row_d Z ω constructionLength treeOrder modelTable mapTable
        moveTable ownerTable rowTable stage index rowCode criticalPoint extenderCode := by
  have rowStack : M.mem rowCode stackRows := ((cut rowCode).mp rowMember).1
  obtain_dep ⟨rowIndex, criticalPoint, extenderCode, _ordinal, rowTag⟩ :=
    indexed rowCode rowStack
  obtain_dep ⟨stage, index, bound, rowEntry, application⟩ :=
    ancestry.2 candidateMember candidateData rowMember
  obtain_dep ⟨_successor, _predecessor, _sourceCode, _targetCode, _carrierCode, _mapCode,
    _payloadCode, _payloadCritical, _payloadLength, _payloadExtender, _ownerSet, selectedRow,
    _selectedExtender, _successorMember, _successorStage, _predecessorEdge, _sourceEntry,
    _targetEntry, _carrierEntry, _arrow, _payloadEntry, _payload, _active, _ownerEntry,
    selectedEntry, _selectedOwner, selectedTag, _restriction⟩ :=
    application.original_step_l Z tree
  have sameRow : selectedRow = rowCode :=
    moves.row_function.2 stage selectedRow rowCode selectedEntry rowEntry
  subst selectedRow
  have sameIndex : index = rowIndex := (selectedTag.unique_l rowTag).1
  subst index
  exact ⟨stage, rowIndex, criticalPoint, extenderCode, bound, rowEntry, application,
    js_stack_active_critical_row_of_application_l Z tree moves application rowEntry rowTag⟩

include Z in
/-- 原选用行集在任意实际候选高度处等于该候选的严格被动序列。主动顶行
    也在极限并中，并有原构造来源，但其索引等于高度，故与被动序列不交。 -/
theoremₛ js_stack_construction_candidate_exact_cut_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable rowTable
      candidateSet E : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (ordinal : ∀ {r X η P A}, M.mem r candidateSet → Rd_quad_d r X η P A →
      M.IsOrdinal η)
    (higher : ∀ {r X η P A}, M.mem r candidateSet → Rd_quad_d r X η P A →
      ∃ s Y ζ Q B, M.mem s candidateSet ∧ Rd_quad_d s Y ζ Q B ∧ M.mem η ζ)
    (comparable : ∀ {r s X η P A Y ζ Q B}, M.mem r candidateSet → M.mem s candidateSet →
      Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B →
      Js_stack_sequence_comparison_d X η P A Y ζ Q B)
    (ancestry : Js_stack_candidate_row_ancestry_d Z ω root constructionLength treeOrder
      modelTable mapTable moveTable ownerTable rowTable candidateSet)
    (readConstruction : ∀ r, M.mem r E ↔ ∃ stage index,
      M.mem stage constructionLength ∧ Rd_entry_d stage r rowTable ∧
      Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable stage index)
    {candidateCode carrier height passive top : M.Domain}
    (candidateMember : M.mem candidateCode candidateSet)
    (candidateData : Rd_quad_d candidateCode carrier height passive top) :
    Je_seq_passive_cut_d E height passive ∧
      ∀ p, M.mem p top → M.mem p E ∧ ¬ M.mem p passive := by
  obtain_dep ⟨stackRows, members, indexed, cuts, same⟩ :=
    js_stack_construction_rows_limit_union_l Z ordinal higher comparable ancestry
      readConstruction
  have stackCut : Je_seq_passive_cut_d stackRows height passive :=
    (cuts candidateMember candidateData).1
  have topRows : Js_stack_top_rows_d stackRows height top :=
    (cuts candidateMember candidateData).2
  have exactCut : Je_seq_passive_cut_d E height passive := by
    intro p
    rw [same p]
    exact stackCut p
  refine ⟨exactCut, ?_⟩
  intro p hpTop
  obtain_dep ⟨hpStack, _criticalPoint, _extenderCode, topTag⟩ := (topRows p).mp hpTop
  refine ⟨(same p).mpr hpStack, ?_⟩
  intro hpPassive
  obtain_dep ⟨_hpStack, i, iHeight, _criticalPoint', _extenderCode', tag⟩ :=
    (stackCut p).mp hpPassive
  have sameIndex : i = height := (tag.unique_l topTag).1
  subst i
  exact KP.mem_irrefl_d (ZF.modelsKP Z) height iHeight

include Z in
/-- 供原构造档案消费者直接使用的 `candidateCut` 生产者。 -/
theoremₛ js_stack_construction_candidate_cut_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable rowTable
      candidateSet : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (ordinal : ∀ {r X η P A}, M.mem r candidateSet → Rd_quad_d r X η P A →
      M.IsOrdinal η)
    (higher : ∀ {r X η P A}, M.mem r candidateSet → Rd_quad_d r X η P A →
      ∃ s Y ζ Q B, M.mem s candidateSet ∧ Rd_quad_d s Y ζ Q B ∧ M.mem η ζ)
    (comparable : ∀ {r s X η P A Y ζ Q B}, M.mem r candidateSet → M.mem s candidateSet →
      Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B →
      Js_stack_sequence_comparison_d X η P A Y ζ Q B)
    (ancestry : Js_stack_candidate_row_ancestry_d Z ω root constructionLength treeOrder
      modelTable mapTable moveTable ownerTable rowTable candidateSet) :
    ∀ {E : M.Domain},
      (∀ r, M.mem r E ↔ ∃ stage index,
        M.mem stage constructionLength ∧ Rd_entry_d stage r rowTable ∧
        Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable stage index) →
      ∀ {candidateCode carrier height passive top : M.Domain},
        M.mem candidateCode candidateSet →
        Rd_quad_d candidateCode carrier height passive top →
        Je_seq_passive_cut_d E height passive := by
  intro E readConstruction candidateCode carrier height passive top candidateMember candidateData
  exact (js_stack_construction_candidate_exact_cut_l Z tree moves ordinal higher comparable
    ancestry readConstruction candidateMember candidateData).1

include Z in
/-- 将实际精确截取生产者送入已有档案共尾度禁用消费者。该包装定理覆盖
    具有给定候选迹来源的原构造片段，不把逐候选精确截取作为输入。 -/
theoremₛ js_stack_construction_archive_critical_avoids_ambient_cofinality_exact_cut_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable rowTable
      candidateSet stackSequence stackHeight τ : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (ordinal : ∀ {r X η P A}, M.mem r candidateSet → Rd_quad_d r X η P A →
      M.IsOrdinal η)
    (higher : ∀ {r X η P A}, M.mem r candidateSet → Rd_quad_d r X η P A →
      ∃ s Y ζ Q B, M.mem s candidateSet ∧ Rd_quad_d s Y ζ Q B ∧ M.mem η ζ)
    (comparable : ∀ {r s X η P A Y ζ Q B}, M.mem r candidateSet → M.mem s candidateSet →
      Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B →
      Js_stack_sequence_comparison_d X η P A Y ζ Q B)
    (ancestry : Js_stack_candidate_row_ancestry_d Z ω root constructionLength treeOrder
      modelTable mapTable moveTable ownerTable rowTable candidateSet)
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
  exact js_stack_construction_archive_critical_avoids_ambient_cofinality_l Z tree moves
    (js_stack_construction_candidate_cut_l Z tree moves ordinal higher comparable ancestry)
    rowBelow recover forbidden stackMember rowTag

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
