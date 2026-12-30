import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackConstructionCandidateRangeCoverage

/-! # Native ownership of a selected extender payload

Round 90's bounded reverse inclusion asks for the extender component of an
actual indexed row to belong to the carrier of a certified candidate.  This
module replaces that request by the local construction invariant that the
recorded selected-owner value is included in the candidate carrier.  The original
iteration step supplies the selected row in that owner value, row-function
uniqueness identifies it with the indexed row, and the row's triple coding
supplies its extender component.  Transitivity of the native Jensen carrier
then gives the required payload membership.

The premise contains no passive-row membership and no row tag.  In particular,
it does not assume the conclusion whose reverse inclusion is being proved.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- At a recorded construction stage, the selected-owner table value is included in
the carrier of the certified candidate.  This is the only local replacement
for Round 90's `payloadInPrefix`; it mentions neither a passive row nor its tag. -/
def Js_stack_candidate_selected_owner_in_carrier_d
    (ω modelTable moveTable ownerTable rowTable constructionLength candidateSet : M.Domain) : Prop :=
  ∀ {candidateCode carrier height passive top stage index ownerSet : M.Domain},
    M.mem candidateCode candidateSet →
    Rd_quad_d candidateCode carrier height passive top →
    M.mem stage constructionLength →
    Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable stage index →
    M.mem index height →
    Rd_entry_d stage ownerSet ownerTable →
    M.MemberSubset ownerSet carrier

include Z in
/-- Recover the extender component of an actual indexed row in the candidate
carrier from the selected-owner table and the native Jensen layer.  The proof
tracks the selected row through row-function uniqueness, uses its membership
in the recorded owner value, and then reads the extender coordinate from the
same triple.  No strictly passive membership is assumed. -/
theoremₛ js_stack_candidate_selected_owner_payload_in_prefix_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable
      rowTable candidateSet constructionPredicate : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (native : ∀ {c X height passive top : M.Domain},
      M.mem c candidateSet → Rd_quad_d c X height passive top →
      ∃ β, M.IsOrdinal β ∧ M.IsOrdinal height ∧
        Ja_value_d constructionPredicate β X ∧ Ra_height_d height X ∧
        Ra_cut_d constructionPredicate X passive)
    (ownerInCarrier : Js_stack_candidate_selected_owner_in_carrier_d
      ω modelTable moveTable ownerTable rowTable constructionLength candidateSet) :
    ∀ {c X height passive top stage row index point extender : M.Domain},
      M.mem c candidateSet → Rd_quad_d c X height passive top →
      M.mem stage constructionLength → Rd_entry_d stage row rowTable →
      Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable stage index →
      Rd_triple_d row index point extender → M.mem index height →
      M.mem extender X := by
  intro c X height passive top stage row index point extender
    candidateMember candidateData stageMember rowEntry application rowTag indexBelow
  obtain_dep ⟨β, _ordinalβ, _ordinalHeight, layer, _heightRead, _nativeCut⟩ :=
    native candidateMember candidateData
  obtain_dep ⟨_successor, _predecessor, _sourceCode, _targetCode, _carrierCode, _mapCode,
    _payloadCode, _payloadCritical, _payloadLength, _payloadExtender, ownerSet, selectedRow,
    selectedExtender, _successorMember, _successorStage, _predecessorEdge, _sourceEntry,
    _targetEntry, _carrierEntry, _arrow, _payloadEntry, _payload, _active, ownerEntry,
    selectedEntry, selectedOwner, selectedTag, _restriction⟩ :=
    application.original_step_l Z tree
  have sameRow : selectedRow = row :=
    moves.row_function.2 stage selectedRow row selectedEntry rowEntry
  subst selectedRow
  have samePoint : _payloadCritical = point := (selectedTag.unique_l rowTag).2.1
  have sameExtender : selectedExtender = extender := (selectedTag.unique_l rowTag).2.2
  rw [samePoint, sameExtender] at selectedTag
  have transitiveCarrier : M.TransitiveSet X :=
    ja_value_trans_l (ZF.models_kpi_l Z) layer
  have ownerIncluded : M.MemberSubset ownerSet X :=
    ownerInCarrier candidateMember candidateData stageMember application indexBelow ownerEntry
  have rowMem : M.mem row X := ownerIncluded row selectedOwner
  obtain_dep ⟨pairCode, tail, head⟩ := selectedTag
  exact (tail.mem_l M transitiveCarrier (head.mem_l M transitiveCarrier rowMem).2).2

include Z in
/-- Native-owner version of Round 90's bounded construction-to-union reverse
inclusion.  The producer above is passed directly to
`js_stack_candidate_bounded_construction_to_union_l` in place of
`payloadInPrefix`. -/
theoremₛ js_stack_candidate_bounded_construction_to_union_of_selected_owner_l
    {ω root θ T Q G E Owner rows Seq Cfamily stackHeight constructionPredicate
      stage row index point extender : M.Domain}
    (tree : It_tree_core_d Z ω root θ T Q G E)
    (moves : Steel_indexed_moves_d Z ω Q E Owner rows)
    (stageMem : M.mem stage θ)
    (rowEntry : Rd_entry_d stage row rows)
    (application : Steel_indexed_application_d ω Q E Owner rows stage index)
    (tag : Rd_triple_d row index point extender)
    (pointBelow : M.mem point index) (indexBelow : M.mem index stackHeight)
    (predicateRow : M.mem row constructionPredicate)
    (heights : ∀ i, M.mem i stackHeight → ∃ c X height passive top,
      M.mem c Cfamily ∧ Rd_quad_d c X height passive top ∧ M.mem i height)
    (native : ∀ {c X height passive top}, M.mem c Cfamily →
      Rd_quad_d c X height passive top →
      ∃ β, M.IsOrdinal β ∧ M.IsOrdinal height ∧
        Ja_value_d constructionPredicate β X ∧ Ra_height_d height X ∧
        Ra_cut_d constructionPredicate X passive)
    (ownerInCarrier : Js_stack_candidate_selected_owner_in_carrier_d ω Q E Owner rows θ Cfamily)
    (unionRead : ∀ p, M.mem p Seq ↔ ∃ c X height passive top,
      M.mem c Cfamily ∧ Rd_quad_d c X height passive top ∧ M.mem p passive) :
    M.mem row Seq := by
  refine js_stack_candidate_bounded_construction_to_union_l Z stageMem rowEntry application tag
    pointBelow indexBelow predicateRow heights native ?_ unionRead
  intro c X height passive top candidateMember candidateData recordedStage recordedRowEntry
    recordedApplication recordedTag recordedIndexBelow
  exact js_stack_candidate_selected_owner_payload_in_prefix_l Z
    (root := root) (treeOrder := T) (modelTable := Q) (mapTable := G)
    tree moves native ownerInCarrier candidateMember candidateData recordedStage
    recordedRowEntry recordedApplication recordedTag recordedIndexBelow

include Z in
/-- The bounded range/union equivalence with the Round 90 payload hypothesis
replaced by recorded selected-owner inclusion.  Its reverse direction is the
actual consumer of the native-owner producer; the forward direction and the
separation of active top rows are unchanged. -/
theoremₛ js_stack_candidate_bounded_construction_union_iff_of_selected_owner_l
    {ω root θ T Q G E Owner rows Seq Cfamily stackHeight constructionPredicate : M.Domain}
    (tree : It_tree_core_d Z ω root θ T Q G E)
    (moves : Steel_indexed_moves_d Z ω Q E Owner rows)
    (origin : Js_stack_candidate_bounded_native_origin_d θ rows Cfamily)
    (activePayload : ∀ stage row, Rd_entry_d stage row rows →
      ∃ p κ L F, Rd_entry_d stage p E ∧ It_payload_d p κ L F)
    (indexed : Je_seq_indexed_d Seq)
    (rowBelow : ∀ row, M.mem row Seq → Je_seq_index_below_d row stackHeight)
    (unionRead : ∀ p, M.mem p Seq ↔ ∃ c X height passive top,
      M.mem c Cfamily ∧ Rd_quad_d c X height passive top ∧ M.mem p passive)
    (heights : ∀ i, M.mem i stackHeight → ∃ c X height passive top,
      M.mem c Cfamily ∧ Rd_quad_d c X height passive top ∧ M.mem i height)
    (native : ∀ {c X height passive top}, M.mem c Cfamily →
      Rd_quad_d c X height passive top →
      ∃ β, M.IsOrdinal β ∧ M.IsOrdinal height ∧
        Ja_value_d constructionPredicate β X ∧ Ra_height_d height X ∧
        Ra_cut_d constructionPredicate X passive)
    (activeComponents : ∀ {stage row index point extender}, M.mem stage θ →
      Rd_entry_d stage row rows → Steel_indexed_application_d ω Q E Owner rows stage index →
      Rd_triple_d row index point extender →
      M.mem point index ∧ M.mem row constructionPredicate)
    (ownerInCarrier : Js_stack_candidate_selected_owner_in_carrier_d ω Q E Owner rows θ Cfamily) :
    ∀ row, M.mem row Seq ↔
      ∃ stage index point extender, M.mem stage θ ∧ Rd_entry_d stage row rows ∧
        Steel_indexed_application_d ω Q E Owner rows stage index ∧
        Rd_triple_d row index point extender ∧ M.mem index stackHeight := by
  refine js_stack_candidate_bounded_construction_union_iff_l Z
    (root := root) (T := T) (G := G) moves origin activePayload
    indexed rowBelow unionRead heights native activeComponents ?_
  intro c X height passive top stage row index point extender candidateMember candidateData
    stageMember rowEntry application rowTag indexBelow
  exact js_stack_candidate_selected_owner_payload_in_prefix_l Z
    (root := root) (treeOrder := T) (modelTable := Q) (mapTable := G)
    tree moves native ownerInCarrier candidateMember candidateData stageMember rowEntry
    application rowTag indexBelow

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
