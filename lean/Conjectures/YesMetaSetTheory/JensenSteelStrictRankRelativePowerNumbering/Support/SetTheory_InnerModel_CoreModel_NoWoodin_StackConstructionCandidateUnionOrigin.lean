import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackConstructionAncestryAtFirstMovement
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackCertifiedCandidateArchiveCoverage

/-! # Construction origin of a certified candidate union

This module proves the union-to-range direction without assuming either direction
of candidate ancestry.  A certified candidate supplies a bounded archive initialSegment
whose archived function is the original row table, together with the native
predicate cut on the same passive set.  The active move table supplies the move
and payload for an archived row.  The existing archived-move theorem then
matches the row triple and recovers the actual application index at that stage.

The resulting certified-cutpoint readback is consumed by the existing ambient
cofinality exclusion theorem.  The union theorem only reads strictly passive
membership.  It makes no claim about padding stages or active top rows, and it
never identifies row-table entries at different construction stages.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Bounded native-initialSegment evidence for a certified candidate.  This is the
archive/native-initialSegment part of the certified cutpoint readback, with the
application-readback clause deliberately absent. -/
def Js_stack_candidate_bounded_native_origin_d
    (constructionLength rowTable candidateSet : M.Domain) : Prop :=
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
          Rd_entry_d stage rowCode archiveFn)

include Z in
/-- Recover the full certified cutpoint readback from bounded native-initialSegment
evidence and the active move table.  The archived row entry is read in the
original row table; its move and payload give an actual application, and the
existing archived-move theorem matches the supplied triple to that application. -/
theoremₛ js_stack_candidate_certified_cutpoint_readback_of_bounded_native_origin_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable
      rowTable candidateSet : M.Domain}
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (origin : Js_stack_candidate_bounded_native_origin_d constructionLength rowTable candidateSet)
    (activePayload : ∀ stage row, Rd_entry_d stage row rowTable →
      ∃ p κ L F, Rd_entry_d stage p moveTable ∧ It_payload_d p κ L F) :
    Js_stack_candidate_certified_cutpoint_readback_d Z ω root constructionLength
      treeOrder modelTable mapTable moveTable ownerTable rowTable candidateSet := by
  intro candidateCode carrier height passive top candidateMember candidateData
  obtain_dep ⟨E, archiveFn, β, N, archiveMember, archiveTable, indexedE, nativeE,
    readArchive⟩ := origin candidateMember candidateData
  refine ⟨E, archiveFn, β, N, archiveMember, archiveTable, indexedE, nativeE,
    readArchive, ?_⟩
  intro stage rowCode rowIndex criticalPoint extenderCode rowEntry rowTag
  obtain_dep ⟨moveCode, payloadCritical, payloadLength, payloadExtender, move,
    payload⟩ := activePayload stage rowCode rowEntry
  exact js_stack_candidate_application_of_archived_move_l Z moves move payload
    rowEntry rowTag

include Z in
/-- The passive candidate union is contained in the actual indexed construction
range.  The stage is the bounded archive stage of a passive member, and the
index is the one carried by that union row's triple. -/
theoremₛ js_stack_construction_candidate_union_to_range_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable
      rowTable candidateSet stackRows : M.Domain}
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (origin : Js_stack_candidate_bounded_native_origin_d constructionLength rowTable candidateSet)
    (activePayload : ∀ stage row, Rd_entry_d stage row rowTable →
      ∃ p κ L F, Rd_entry_d stage p moveTable ∧ It_payload_d p κ L F)
    (indexed : Je_seq_indexed_d stackRows)
    (members : ∀ p, M.mem p stackRows ↔ ∃ r X η P A,
      M.mem r candidateSet ∧ Rd_quad_d r X η P A ∧ M.mem p P) :
    ∀ row, M.mem row stackRows →
      ∃ stage index, M.mem stage constructionLength ∧
        Rd_entry_d stage row rowTable ∧
        Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable stage index := by
  have readback : Js_stack_candidate_certified_cutpoint_readback_d Z ω root constructionLength
      treeOrder modelTable mapTable moveTable ownerTable rowTable candidateSet :=
    js_stack_candidate_certified_cutpoint_readback_of_bounded_native_origin_l Z
      (root := root) (treeOrder := treeOrder) (mapTable := mapTable) moves origin activePayload
  intro row rowStack
  obtain_dep ⟨rowIndex, criticalPoint, extenderCode, _ordinal, rowTag⟩ :=
    indexed row rowStack
  obtain_dep ⟨candidateCode, carrier, height, passive, top, candidateMember,
    candidateData, rowPassive⟩ := (members row).mp rowStack
  obtain_dep ⟨E, archiveFn, β, N, _archiveMember, archiveTable, _indexedE, _nativeE,
    readArchive, readApplication⟩ := readback candidateMember candidateData
  obtain_dep ⟨stage, stageMember, _archive, archiveEntry⟩ := readArchive row rowPassive
  have rowEntry : Rd_entry_d stage row rowTable := by
    simpa [archiveTable] using archiveEntry
  have application := readApplication stage row rowIndex criticalPoint extenderCode
    rowEntry rowTag
  exact ⟨stage, rowIndex, stageMember, rowEntry, application⟩

include Z in
/-- Ambient cofinality exclusion for the certified candidate union.  The new
readback producer is passed to the existing certified-cutpoint consumer; that
consumer recovers a passive candidate row and sends its actual active stage to
the construction's forbidden-critical-point hypothesis. -/
theoremₛ js_stack_construction_archive_critical_avoids_ambient_cofinality_bounded_native_origin_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable rowTable
      candidateSet stackSequence stackHeight τ : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (origin : Js_stack_candidate_bounded_native_origin_d constructionLength rowTable candidateSet)
    (activePayload : ∀ stage row, Rd_entry_d stage row rowTable →
      ∃ p κ L F, Rd_entry_d stage p moveTable ∧ It_payload_d p κ L F)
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
      Js_stack_active_critical_row_d Z ω constructionLength treeOrder modelTable
        mapTable moveTable ownerTable rowTable stage rowIndex rowCode criticalPoint
        extenderCode →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint)
    {rowCode rowIndex criticalPoint extenderCode : M.Domain}
    (stackMember : M.mem rowCode stackSequence)
    (rowTag : Rd_triple_d rowCode rowIndex criticalPoint extenderCode) :
    ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint := by
  have readback : Js_stack_candidate_certified_cutpoint_readback_d Z ω root constructionLength
      treeOrder modelTable mapTable moveTable ownerTable rowTable candidateSet :=
    js_stack_candidate_certified_cutpoint_readback_of_bounded_native_origin_l Z
      (root := root) (treeOrder := treeOrder) (mapTable := mapTable) moves origin activePayload
  exact js_stack_construction_archive_critical_avoids_ambient_cofinality_certified_cut_l
    Z tree moves readback rowBelow recover forbidden stackMember rowTag

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
