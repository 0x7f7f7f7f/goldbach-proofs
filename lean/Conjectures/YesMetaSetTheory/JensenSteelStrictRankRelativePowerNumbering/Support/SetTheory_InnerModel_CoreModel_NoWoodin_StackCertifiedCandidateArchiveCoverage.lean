import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackConstructionCertifiedCandidateForward

/-! # Certified candidate archive coverage

This module upgrades the Round 84 pointwise archived-row consumer to the actual
source-local selected range.  The construction trace supplies a stage, the
selected row, its move and payload, and the candidate-level archive certificate.
It deliberately does not supply the archived row entry.  That entry is recovered
by uniqueness of the original row function, and the application index is then
recovered from the same move and payload.  A separated stage set packages this
internal trace before the Round 84 consumer is invoked.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate_rule jsc_entry := rd_entry0_sat_l

variable (k : M.Models KP) in
/-- The internal construction trace for a candidate at one stage. -/
set_predicate Js_stack_candidate_archive_trace_at_d / jsc_archive_trace_at_m
    (moveTable rowTable passive rowCode stage) in M using k, k.1 :=
  ⟪∃ p κ L F E archiveFn β N,
    jsc_entry(stage, rowCode, rowTable) ∧
    jsc_entry(stage, p, moveTable) ∧
    It_payload_d(p, κ, L, F) ∧
    Ra_archive_prefix_d(archiveFn, stage, β, N, passive) ∧
    archiveFn ∈ N ∧
    Formula.satisfies_extensionalEq_iff_eq(archiveFn, rowTable) ∧
    (∀ a ∈ E, ∃ i x y, KP.ord0_sat_l(i) ∧ Rd_triple_d(a, i, x, y)) ∧
    Ra_cut_d(E, N, passive)⟫

include Z in
/-- Separate the internal trace stages for a fixed certified candidate and
strictly passive row.  The resulting set is the common candidate-to-row trace
relation used below; its readback keeps the candidate data and row tag fixed. -/
theoremₛ js_stack_certified_candidate_archive_trace_separation_l
    {constructionLength moveTable rowTable selected
      candidateCode carrier height passive top rowCode rowIndex criticalPoint
      extenderCode : M.Domain}
    (candidateMember : M.mem candidateCode selected)
    (candidateData : Rd_quad_d candidateCode carrier height passive top)
    (rowMember : M.mem rowCode passive)
    (rowTag : Rd_triple_d rowCode rowIndex criticalPoint extenderCode)
    (localTrace : ∃ stage, M.mem stage constructionLength ∧
      Js_stack_candidate_archive_trace_at_d moveTable rowTable passive rowCode stage) :
    ∃ Trace,
      (∀ stage, M.mem stage Trace ↔ M.mem stage constructionLength ∧
        M.mem candidateCode selected ∧
        Rd_quad_d candidateCode carrier height passive top ∧
        M.mem rowCode passive ∧
        Rd_triple_d rowCode rowIndex criticalPoint extenderCode ∧
        Js_stack_candidate_archive_trace_at_d moveTable rowTable passive rowCode stage) ∧
      ∃ stage, M.mem stage Trace := by
  obtainₛ Trace, readTrace := ⟪stage ∈ constructionLength |
    candidateCode ∈ selected ∧
    Rd_quad_d(candidateCode, carrier, height, passive, top) ∧
    rowCode ∈ passive ∧
    Rd_triple_d(rowCode, rowIndex, criticalPoint, extenderCode) ∧
    Js_stack_candidate_archive_trace_at_d(moveTable, rowTable, passive, rowCode, stage)⟫
    using (kp_pair_l (ZF.modelsKP Z))
  refine ⟨Trace, ?_, ?_⟩
  · intro stage
    exact readTrace stage
  · obtain_dep ⟨stage, stageMember, trace⟩ := localTrace
    exact ⟨stage, (readTrace stage).mpr
      ⟨stageMember, candidateMember, candidateData, rowMember, rowTag, trace⟩⟩

include Z in
/-- Recover every premise of the Round 84 actual archived-row theorem from the
internal trace.  Row-function uniqueness identifies the archived row with the
traced row, and the archived move then gives the original application index. -/
theoremₛ js_stack_certified_candidate_archive_premises_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable
      rowTable selected candidateCode carrier height passive top rowCode rowIndex
      criticalPoint extenderCode : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (candidateMember : M.mem candidateCode selected)
    (candidateData : Rd_quad_d candidateCode carrier height passive top)
    (rowMember : M.mem rowCode passive)
    (rowTag : Rd_triple_d rowCode rowIndex criticalPoint extenderCode)
    (localTrace : ∃ stage, M.mem stage constructionLength ∧
      Js_stack_candidate_archive_trace_at_d moveTable rowTable passive rowCode stage) :
    ∃ stage p κ L F E archiveFn β N,
      M.mem stage constructionLength ∧
      Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable stage rowIndex ∧
      Rd_entry_d stage rowCode rowTable ∧
      Rd_entry_d stage p moveTable ∧
      It_payload_d p κ L F ∧
      Ra_archive_prefix_d archiveFn stage β N passive ∧
      M.mem archiveFn N ∧
      archiveFn = rowTable ∧
      Rd_entry_d stage rowCode archiveFn ∧
      Je_seq_indexed_d E ∧
      Ra_cut_d E N passive := by
  obtain_dep ⟨Trace, readTrace, stage, stageTrace⟩ :=
    js_stack_certified_candidate_archive_trace_separation_l Z
      candidateMember candidateData rowMember rowTag localTrace
  obtain_dep ⟨stageMember, _candidateMember, _candidateData, _rowMember, _rowTag,
    p, κ, L, F, E, archiveFn, β, N, rowEntry, move, payload, archive,
    archiveMember, archiveTable, indexedE, nativeE⟩ :=
    (readTrace stage).mp stageTrace
  have archived := archive
  obtain_dep ⟨archivedRow, _coordinates, tracedEntry, _tuple, _ordinal, _below,
    _stage, _lower, _native⟩ := archived
  have tracedRowEntry : Rd_entry_d stage archivedRow rowTable := by
    simpa [archiveTable] using tracedEntry
  have sameRow : archivedRow = rowCode :=
    moves.row_function.2 stage archivedRow rowCode tracedRowEntry rowEntry
  have archiveEntry : Rd_entry_d stage rowCode archiveFn := by
    rw [sameRow] at tracedEntry
    exact tracedEntry
  have application : Steel_indexed_application_d ω modelTable moveTable ownerTable
      rowTable stage rowIndex :=
    js_stack_candidate_application_of_archived_move_l Z moves move payload rowEntry rowTag
  exact ⟨stage, p, κ, L, F, E, archiveFn, β, N, stageMember, application,
    rowEntry, move, payload, archive, archiveMember, archiveTable, archiveEntry,
    indexedE, nativeE⟩

include Z in
/-- Membership in the actual source-local selected range yields the complete
Round 84 premise packet for every strictly passive row of a certified candidate. -/
theoremₛ js_stack_certified_candidate_selected_family_archive_premises_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable
      rowTable Cfamily D selectGraph selected candidateCode carrier height passive top
      rowCode rowIndex criticalPoint extenderCode : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (selectedExact : ∀ r, M.mem r selected ↔
      ∃ d, M.mem d D ∧ Rd_entry_d d r selectGraph)
    (selectedSubset : M.MemberSubset selected Cfamily)
    (familyTrace : ∀ {r X η P A row i point extender : M.Domain},
      M.mem r Cfamily → Rd_quad_d r X η P A → M.mem row P →
      Rd_triple_d row i point extender →
      ∃ stage, M.mem stage constructionLength ∧
        Js_stack_candidate_archive_trace_at_d moveTable rowTable P row stage)
    (candidateMember : M.mem candidateCode selected)
    (candidateData : Rd_quad_d candidateCode carrier height passive top)
    (rowMember : M.mem rowCode passive)
    (rowTag : Rd_triple_d rowCode rowIndex criticalPoint extenderCode) :
    ∃ stage p κ L F E archiveFn β N,
      M.mem stage constructionLength ∧
      Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable stage rowIndex ∧
      Rd_entry_d stage rowCode rowTable ∧
      Rd_entry_d stage p moveTable ∧
      It_payload_d p κ L F ∧
      Ra_archive_prefix_d archiveFn stage β N passive ∧
      M.mem archiveFn N ∧
      archiveFn = rowTable ∧
      Rd_entry_d stage rowCode archiveFn ∧
      Je_seq_indexed_d E ∧
      Ra_cut_d E N passive := by
  obtain_dep ⟨_index, _indexMember, _selectedEdge⟩ :=
    (selectedExact candidateCode).mp candidateMember
  have candidateFamily : M.mem candidateCode Cfamily :=
    selectedSubset candidateCode candidateMember
  have localTrace := familyTrace candidateFamily candidateData rowMember rowTag
  exact js_stack_certified_candidate_archive_premises_l Z tree moves
    candidateMember candidateData rowMember rowTag localTrace

include Z in
/-- Actual proof consumer for the selected certified family.  The producer
recovers the archived row and application index; this theorem passes them to
`js_stack_candidate_certified_cutpoint_actual_row_avoids_cofinality_l`. -/
theoremₛ js_stack_certified_candidate_selected_family_archive_row_avoids_cofinality_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable
      rowTable Cfamily D selectGraph selected candidateCode carrier height passive top
      rowCode rowIndex criticalPoint extenderCode τ : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (selectedExact : ∀ r, M.mem r selected ↔
      ∃ d, M.mem d D ∧ Rd_entry_d d r selectGraph)
    (selectedSubset : M.MemberSubset selected Cfamily)
    (familyTrace : ∀ {r X η P A row i point extender : M.Domain},
      M.mem r Cfamily → Rd_quad_d r X η P A → M.mem row P →
      Rd_triple_d row i point extender →
      ∃ stage, M.mem stage constructionLength ∧
        Js_stack_candidate_archive_trace_at_d moveTable rowTable P row stage)
    (forbidden : ∀ {stage rowIndex rowCode criticalPoint extenderCode : M.Domain},
      Js_stack_active_critical_row_d Z ω constructionLength treeOrder modelTable
        mapTable moveTable ownerTable rowTable stage rowIndex rowCode criticalPoint
        extenderCode →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint)
    (candidateMember : M.mem candidateCode selected)
    (candidateData : Rd_quad_d candidateCode carrier height passive top)
    (rowMember : M.mem rowCode passive)
    (rowTag : Rd_triple_d rowCode rowIndex criticalPoint extenderCode) :
    ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint := by
  obtain_dep ⟨stage, p, κ, L, F, E, archiveFn, β, N, stageMember, _application,
    _rowEntry, move, payload, archive, archiveMember, archiveTable, archiveEntry,
    indexedE, nativeE⟩ :=
    js_stack_certified_candidate_selected_family_archive_premises_l Z tree moves
      selectedExact selectedSubset familyTrace candidateMember candidateData rowMember rowTag
  exact js_stack_candidate_certified_cutpoint_actual_row_avoids_cofinality_l Z tree moves
    stageMember archive archiveMember archiveEntry archiveTable indexedE nativeE
    rowMember rowTag move payload forbidden

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
