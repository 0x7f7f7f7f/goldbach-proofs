import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackCandidateNativePayloadOwnership
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackThickForbiddenCriticalPoints

/-! # Selected-row cofinality transport for the candidate stack

This module carries an actual indexed construction row through the native
candidate carrier and its exact passive cut, then applies the construction's
forbidden-critical-point gate to the same row triple.  The Round 91 bounded
construction/union equality is used to move in both directions between the
actual construction range and the stack sequence.  Passive cuts are never
identified with active top rows.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- An actual indexed application supplies the active critical-row predicate
for its selected row.  Row-function uniqueness identifies the selected row,
and triple uniqueness transports the index, critical point, and full extender
without introducing a second payload structure. -/
theoremₛ js_stack_candidate_selected_application_active_row_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable
      rowTable stage index rowCode criticalPoint extenderCode : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (rowEntry : Rd_entry_d stage rowCode rowTable)
    (application : Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable stage index)
    (rowTag : Rd_triple_d rowCode index criticalPoint extenderCode) :
    Js_stack_active_critical_row_d Z ω constructionLength treeOrder modelTable
      mapTable moveTable ownerTable rowTable stage index rowCode criticalPoint extenderCode := by
  obtain_dep ⟨successor, predecessor, sourceCode, targetCode, carrierCode, mapCode,
    payloadCode, payloadCritical, payloadLength, payloadExtender, ownerSet, selectedRow,
    selectedExtender, successorMember, successorStage, predecessorEdge, sourceEntry,
    targetEntry, carrierEntry, arrow, payloadEntry, payload, active, ownerEntry,
    selectedEntry, selectedOwner, selectedTag, restriction⟩ :=
    application.original_step_l Z tree
  have sameRow : selectedRow = rowCode :=
    moves.row_function.2 stage selectedRow rowCode selectedEntry rowEntry
  subst selectedRow
  have sameCritical : payloadCritical = criticalPoint := (selectedTag.unique_l rowTag).2.1
  have sameExtender : selectedExtender = extenderCode := (selectedTag.unique_l rowTag).2.2
  subst payloadCritical
  subst selectedExtender
  have ordinal : M.IsOrdinal index := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ordinal, _⟩ := application
    exact ordinal
  exact ⟨successor, predecessor, sourceCode, targetCode, carrierCode, mapCode,
    payloadCode, payloadLength, payloadExtender, ownerSet, successorMember, successorStage,
    predecessorEdge, sourceEntry, targetEntry, carrierEntry, arrow, payloadEntry,
    payload, active, ownerEntry, rowEntry, selectedOwner, rowTag, ordinal, restriction⟩

include Z in
/-- Native selected-row transport through a certified candidate.  The selected
owner invariant and transitivity put the actual extender component in the
candidate carrier; Jensen closure and the exact native cut then put the same
row in the passive initialSegment.  The active-row predicate is proved independently
from the original indexed step, so passive membership is not conflated with
top-row membership. -/
theoremₛ js_stack_candidate_selected_row_passive_and_active_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable
      rowTable candidateSet constructionPredicate stage row index point extender
      candidateCode carrier height passive top : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (candidateMember : M.mem candidateCode candidateSet)
    (candidateData : Rd_quad_d candidateCode carrier height passive top)
    (stageMember : M.mem stage constructionLength)
    (rowEntry : Rd_entry_d stage row rowTable)
    (application : Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable stage index)
    (rowTag : Rd_triple_d row index point extender)
    (indexBelow : M.mem index height)
    (pointBelow : M.mem point index)
    (predicateRow : M.mem row constructionPredicate)
    (native : ∀ {c X height passive top}, M.mem c candidateSet →
      Rd_quad_d c X height passive top →
      ∃ β, M.IsOrdinal β ∧ M.IsOrdinal height ∧
        Ja_value_d constructionPredicate β X ∧ Ra_height_d height X ∧
        Ra_cut_d constructionPredicate X passive)
    (ownerInCarrier : Js_stack_candidate_selected_owner_in_carrier_d
      ω modelTable moveTable ownerTable rowTable constructionLength candidateSet) :
    M.mem row passive ∧
      Js_stack_active_critical_row_d Z ω constructionLength treeOrder modelTable
        mapTable moveTable ownerTable rowTable stage index row point extender := by
  have extenderMem := js_stack_candidate_selected_owner_payload_in_prefix_l Z
    (root := root) (treeOrder := treeOrder) (modelTable := modelTable) (mapTable := mapTable)
    tree moves native ownerInCarrier candidateMember candidateData stageMember rowEntry
    application rowTag indexBelow
  obtain_dep ⟨β, ordinalβ, ordinalHeight, layer, heightRead, cut⟩ :=
    native candidateMember candidateData
  have rowPassive := js_stack_candidate_native_row_of_components_l Z ordinalβ ordinalHeight
    layer heightRead cut indexBelow pointBelow extenderMem predicateRow rowTag
  exact ⟨rowPassive, js_stack_candidate_selected_application_active_row_l Z tree moves
    rowEntry application rowTag⟩

include Z in
/-- An actual bounded construction row is available in the stack union, and
the construction's forbidden-cofinality gate excludes ambient cofinality at
exactly the critical point carried by that row's triple. -/
theoremₛ js_stack_candidate_selected_row_transport_l
    {ω root θ T Q G E Owner rows Seq Cfamily stackHeight constructionPredicate
      stage row index point extender τ : M.Domain}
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
      M.mem c Cfamily ∧ Rd_quad_d c X height passive top ∧ M.mem p passive)
    (forbidden : ∀ {stage rowIndex rowCode criticalPoint extenderCode},
      Js_stack_active_critical_row_d Z ω θ T Q G E Owner rows stage rowIndex
        rowCode criticalPoint extenderCode →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint) :
    M.mem row Seq ∧ ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ point := by
  obtain_dep ⟨candidateCode, carrier, height, passive, top, candidateMember,
    candidateData, below⟩ := heights index indexBelow
  obtain_dep ⟨rowPassive, active⟩ :=
    js_stack_candidate_selected_row_passive_and_active_l Z tree moves candidateMember
      candidateData stageMem rowEntry application tag below pointBelow predicateRow
      native ownerInCarrier
  refine ⟨(unionRead row).mpr ⟨candidateCode, carrier, height, passive, top,
    candidateMember, candidateData, rowPassive⟩, ?_⟩
  exact forbidden active

include Z in
/-- The height recovery clause needed by the archived cofinality consumer.
Round 91's bounded equality recovers the actual indexed row from stack
membership; native selected-row transport then locates that same row in the
passive cut of a candidate above the recovered index. -/
theoremₛ js_stack_candidate_height_recovers_passive_row_l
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
    ∀ heightIndex, M.mem heightIndex stackHeight →
      ∃ candidateCode carrier height passive top,
        M.mem candidateCode Cfamily ∧
        Rd_quad_d candidateCode carrier height passive top ∧
        M.mem heightIndex height ∧
        ∀ rowIndex criticalPoint extenderCode rowCode,
          Rd_triple_d rowCode rowIndex criticalPoint extenderCode →
          (rowIndex = heightIndex ∨ M.mem rowIndex heightIndex) →
          (M.mem rowCode Seq ↔ M.mem rowCode passive) := by
  have bounded := js_stack_candidate_bounded_construction_union_iff_of_selected_owner_l Z
    tree moves origin activePayload indexed rowBelow unionRead heights native
    activeComponents ownerInCarrier
  intro heightIndex heightBelow
  obtain_dep ⟨candidateCode, carrier, height, passive, top, candidateMember,
    candidateData, heightIndexBelow⟩ := heights heightIndex heightBelow
  refine ⟨candidateCode, carrier, height, passive, top, candidateMember,
    candidateData, heightIndexBelow, ?_⟩
  intro rowIndex criticalPoint extenderCode rowCode rowTag indexBound
  constructor
  · intro stackMember
    obtain_dep ⟨stage, index, point, extender, stageMem, rowEntry, application,
      tag, indexBelow⟩ := (bounded rowCode).mp stackMember
    have sameIndex : index = rowIndex := (tag.unique_l rowTag).1
    have samePoint : point = criticalPoint := (tag.unique_l rowTag).2.1
    have sameExtender : extender = extenderCode := (tag.unique_l rowTag).2.2
    subst rowIndex
    subst criticalPoint
    subst extenderCode
    obtain_dep ⟨_, _, heightOrdinal, _, _, _⟩ := native candidateMember candidateData
    have indexHeight : M.mem index height :=
      indexBound.elim (fun eq => eq ▸ heightIndexBelow)
        (fun below => heightOrdinal.transitive heightIndex heightIndexBelow index below)
    obtain_dep ⟨pointBelow, predicateRow⟩ := activeComponents stageMem rowEntry application tag
    exact (js_stack_candidate_selected_row_passive_and_active_l Z tree moves
      candidateMember candidateData stageMem rowEntry application tag indexHeight
      pointBelow predicateRow native ownerInCarrier).1
  · intro rowPassive
    exact (unionRead rowCode).mpr ⟨candidateCode, carrier, height, passive, top,
      candidateMember, candidateData, rowPassive⟩

include Z in
/-- The active-row recovery clause needed by the archived cofinality consumer.
Stack membership is first read through Round 91's bounded equality, and the
resulting actual indexed step is then packaged by the existing active-row
predicate without asserting passive or top-row membership. -/
theoremₛ js_stack_candidate_passive_row_recovers_active_stage_l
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
    ∀ {candidateCode carrier height passive top},
      M.mem candidateCode Cfamily →
      Rd_quad_d candidateCode carrier height passive top →
      ∀ rowCode rowIndex criticalPoint extenderCode,
        M.mem rowCode passive →
        Rd_triple_d rowCode rowIndex criticalPoint extenderCode →
        ∃ stage,
          Js_stack_active_critical_row_d Z ω θ T Q G E Owner rows stage rowIndex
            rowCode criticalPoint extenderCode := by
  have bounded := js_stack_candidate_bounded_construction_union_iff_of_selected_owner_l Z
    tree moves origin activePayload indexed rowBelow unionRead heights native
    activeComponents ownerInCarrier
  intro candidateCode carrier height passive top candidateMember candidateData
    rowCode rowIndex criticalPoint extenderCode rowPassive rowTag
  have stackMember : M.mem rowCode Seq :=
    (unionRead rowCode).mpr ⟨candidateCode, carrier, height, passive, top,
      candidateMember, candidateData, rowPassive⟩
  obtain_dep ⟨stage, index, point, extender, _stageMem, rowEntry, application,
    tag, _indexBelow⟩ := (bounded rowCode).mp stackMember
  have sameIndex : index = rowIndex := (tag.unique_l rowTag).1
  have samePoint : point = criticalPoint := (tag.unique_l rowTag).2.1
  have sameExtender : extender = extenderCode := (tag.unique_l rowTag).2.2
  subst rowIndex
  subst criticalPoint
  subst extenderCode
  exact ⟨stage, js_stack_candidate_selected_application_active_row_l Z tree moves
    rowEntry application tag⟩

section TauAmbient

variable {carrier : M.Domain} (carrierTransitive : M.TransitiveSet carrier)
  (carrierNonempty : Nonempty {x // M.mem x carrier})
  (carrierPair : ∀ a b, M.mem a carrier → M.mem b carrier →
    ∃ pairCode, M.mem pairCode carrier ∧ Pair_d M pairCode a b)


include Z in
/-- Condition 4.19(b) at the trace level.  The two recovery producers above
supply the existing archived cofinality consumer with the actual active stage
for every stack row, so an internal cofinality point cannot occur as the
critical point of any row whose ambient cofinality is `τ`. -/
theoremₛ js_stack_candidate_selected_forbidden_critical_points_on_tau_ambient_l
    {ω root θ T Q G E Owner rows Seq Cfamily stackHeight constructionPredicate
      τ traceSet : M.Domain}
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
    (ownerInCarrier : Js_stack_candidate_selected_owner_in_carrier_d ω Q E Owner rows θ Cfamily)
    (inside : M.MemberSubset stackHeight carrier)
    (forbidden : ∀ {stage rowIndex rowCode criticalPoint extenderCode},
      Js_stack_active_critical_row_d Z ω θ T Q G E Owner rows stage rowIndex
        rowCode criticalPoint extenderCode →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint)
    (relativeExists : ∀ heightPoint (heightBelow : M.mem heightPoint stackHeight),
      M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ heightPoint →
      ∃ internalCofinality : (rt_model_l carrier carrierNonempty).Domain,
        (rt_model_l carrier carrierNonempty).IsCofinality (rt_pair_l carrierTransitive carrierNonempty Z.1 carrierPair) internalCofinality ⟨heightPoint, inside heightPoint heightBelow⟩)
    (traceSpec : ∀ heightPoint, M.mem heightPoint traceSet →
      M.mem heightPoint stackHeight ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ heightPoint) :
    ∀ heightPoint (traceMember : M.mem heightPoint traceSet),
      ∃ internalCofinality : (rt_model_l carrier carrierNonempty).Domain,
        (rt_model_l carrier carrierNonempty).IsCofinality (rt_pair_l carrierTransitive carrierNonempty Z.1 carrierPair) internalCofinality
          ⟨heightPoint, inside heightPoint (traceSpec heightPoint traceMember).1⟩ ∧
        ¬ ∃ rowCode rowIndex extenderCode,
          M.mem rowCode Seq ∧
          Rd_triple_d rowCode rowIndex internalCofinality.val extenderCode := by
  have recover := js_stack_candidate_height_recovers_passive_row_l Z tree moves origin
    activePayload indexed rowBelow unionRead heights native activeComponents ownerInCarrier
  have activeRows {candidateCode candCarrier height passive top : M.Domain}
      (candidateMember : M.mem candidateCode Cfamily)
      (candidateData : Rd_quad_d candidateCode candCarrier height passive top) :=
    js_stack_candidate_passive_row_recovers_active_stage_l Z tree moves
      origin activePayload indexed rowBelow unionRead heights native activeComponents
      ownerInCarrier candidateMember candidateData
  exact js_stack_forbidden_critical_points_on_tau_ambient_l Z carrierTransitive
    carrierNonempty carrierPair inside rowBelow recover activeRows forbidden
    relativeExists traceSpec

end TauAmbient

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
