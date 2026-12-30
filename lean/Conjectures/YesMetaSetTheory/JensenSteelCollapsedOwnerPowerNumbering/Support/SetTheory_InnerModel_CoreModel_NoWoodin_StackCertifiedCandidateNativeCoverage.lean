import Conjectures.YesMetaSetTheory.JensenSteelCollapsedOwnerPowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackCertifiedCandidateNativeOrigin
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.StackCandidateCollapsedPrefixIdentification

/-! # Certified native coverage for a union-realized construction

This module covers the construction case in which the common candidate union is
also the range of actual indexed construction moves.  The union decomposition
and the movement readback are kept separate from ancestry: the theorem below
constructs `Js_stack_candidate_row_ancestry_d` from those two pieces of actual
construction data.  A certified candidate collapse then identifies the candidate
passive set with the native passive initialSegment of that same union, and the existing
native-origin consumer gives cofinality avoidance.

No selected archive row and no ancestry relation are premises.  The precise
remaining hypothesis is the certified union/movement equivalence; it is the
construction-case replacement for the two ancestry directions.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF Stacking

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
/-- Construct both ancestry directions from a certified candidate union and the
actual indexed-movement readback of that union.  The forward direction places
each original construction row in some candidate passive sequence; the reverse
direction returns each candidate passive row to its original stage and index. -/
theoremₛ js_stack_candidate_row_ancestry_of_union_movement_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable
      rowTable candidateSet stackRows : M.Domain}
    (members : ∀ p, M.mem p stackRows ↔ ∃ r X η P A,
      M.mem r candidateSet ∧ Rd_quad_d r X η P A ∧ M.mem p P)
    (movement : ∀ row, M.mem row stackRows ↔ ∃ stage index,
      M.mem stage constructionLength ∧ Rd_entry_d stage row rowTable ∧
      Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable stage index) :
    Js_stack_candidate_row_ancestry_d Z ω root constructionLength treeOrder modelTable
      mapTable moveTable ownerTable rowTable candidateSet := by
  constructor
  · intro stage index rowCode stageMember application rowEntry
    have rowStack : M.mem rowCode stackRows :=
      (movement rowCode).mpr ⟨stage, index, stageMember, rowEntry, application⟩
    obtain_dep ⟨r, X, η, P, A, hr, cr, rowP⟩ := (members rowCode).mp rowStack
    exact ⟨r, X, η, P, A, hr, cr, rowP⟩
  · intro candidateCode carrier candidateHeight passive top rowCode candidateMember
      candidateData rowMember
    have rowStack : M.mem rowCode stackRows :=
      (members rowCode).mpr
        ⟨candidateCode, carrier, candidateHeight, passive, top,
          candidateMember, candidateData, rowMember⟩
    exact (movement rowCode).mp rowStack

/-- Read the active construction range from its original row table.
The move table supplies the payload, while indexed application identifies
its index and the actual successor supplies the stage bound. -/
theoremₛ js_stack_active_construction_range_l
    {ω root constructionLength treeOrder modelTable mapTable moveTable ownerTable
      rowTable rows : M.Domain}
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) rows rowTable)
    (activePayload : ∀ stage row, Rd_entry_d stage row rowTable →
      ∃ p κ L F, Rd_entry_d stage p moveTable ∧ It_payload_d p κ L F) :
    ∀ row, M.mem row rows ↔ ∃ stage index,
      M.mem stage constructionLength ∧ Rd_entry_d stage row rowTable ∧
      Steel_indexed_application_d ω modelTable moveTable ownerTable rowTable stage index := by
  intro row
  constructor
  · intro rowMember
    obtain_dep ⟨stage, rowEntry⟩ := (range row).mp rowMember
    obtain_dep ⟨p, κ, L, F, move, payload⟩ := activePayload stage row rowEntry
    obtain_dep ⟨index, application⟩ := moves.total stage p κ L F move payload
    obtain_dep ⟨next, _, _, _, _, _, _, _, _, _, _, _, _, nextBound, successor, _⟩ :=
      application.original_step_l Z tree
    exact ⟨stage, index, tree.diagram.order.ordinal.transitive next nextBound stage
      successor.predecessor_mem, rowEntry, application⟩
  · rintro ⟨stage, _index, _bound, rowEntry, _application⟩
    exact (range row).mpr ⟨stage, rowEntry⟩

include Z in
/-- Native cofinality avoidance for a certified candidate whose passive set is
the collapsed native initialSegment of a union that is also the actual construction-row
range.  The collapse/initialSegment theorem supplies `passive = Q`; the union-movement
producer supplies ancestry; `js_stack_candidate_native_passive_cut_avoids_cofinality_l`
is the actual consumer. -/
theoremₛ js_stack_candidate_native_passive_cut_avoids_cofinality_certified_union_l
    {ω κ K L X R Fsrc J O Usys A p T V q b C W i m a D Xc U Pc idx code
      CC TC g Img S Y h inv σ α heights N sourceIdx
      root constructionLength treeOrder modelTable mapTable moveTable ownerTable rowTable
      candidateSet selected candidateCode carrier candidateHeight passive top τ stackRows : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (family : Em_source_d ω κ L X Fsrc)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R Fsrc J O Usys A p T V)
    (limit : Di_limit_d A p T V q C W)
    (constants : Ep_constants_d X q i)
    (oidx : M.IsOrdinal idx) (candidateLevel : Ja_value_d Pc idx Xc)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) code X R) (inside : M.MemberSubset Xc X) (hD : M.mem D Xc)
    (witness : Js_stack_candidate_membership_witness_d Z (q := q) (b := b) (C := C)
      (W := W) (a := a) (D := D) (Xc := Xc) (U := U) (R := R) (CC := CC) (TC := TC) (g := g))
    (collapse : Js_stack_candidate_image_collapse_d Z (CC := CC) (C := C) (TC := TC)
      (W := W) (g := g) (Img := Img) (S := S) (Y := Y) (h := h) (inv := inv)
      (σ := σ) (α := α) (F := heights))
    (haJ : M.mem a J) (ha : Fn0_d m L a) (space : Ep_space_d κ m D)
    (hN : M.mem N Xc) (hfixN : Rd_entry_d N N i)
    (hfix : ∀ x, M.mem x N → Rd_entry_d x x i)
    (sourceLevel : Ja_value_d stackRows sourceIdx N)
    (height : Ra_height_d candidateHeight N)
    (indexed : Je_seq_indexed_d stackRows)
    (hRows : M.mem stackRows N)
    (native : Ra_cut_d stackRows N passive)
    (tree : It_tree_core_d Z ω root constructionLength treeOrder modelTable mapTable moveTable)
    (moves : Steel_indexed_moves_d Z ω modelTable moveTable ownerTable rowTable)
    (selectedSubset : M.MemberSubset selected candidateSet)
    (members : ∀ p, M.mem p stackRows ↔ ∃ r X η P A,
      M.mem r candidateSet ∧ Rd_quad_d r X η P A ∧ M.mem p P)
    (range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) stackRows rowTable)
    (activePayload : ∀ stage row, Rd_entry_d stage row rowTable →
      ∃ p κ L F, Rd_entry_d stage p moveTable ∧ It_payload_d p κ L F)
    (candidateMember : M.mem candidateCode selected)
    (candidateData : Rd_quad_d candidateCode carrier candidateHeight passive top)
    (forbidden : ∀ {stage rowIndex rowCode criticalPoint extenderCode : M.Domain},
      Js_stack_active_critical_row_d Z ω constructionLength treeOrder modelTable
        mapTable moveTable ownerTable rowTable stage rowIndex rowCode criticalPoint
        extenderCode →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint) :
    ∀ row rowIndex criticalPoint extenderCode,
      M.mem row passive →
      Rd_triple_d row rowIndex criticalPoint extenderCode →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ criticalPoint := by
  obtain_dep ⟨_Rlow, Q, _graph, eq, _nativeQ, _cutQ, _passive, _sub, _labels,
    _witnesses⟩ :=
    js_stack_candidate_collapsed_prefix_identification_l Z source family full limit constants
      oidx candidateLevel sourceCode inside hD witness collapse haJ ha space hN hfixN hfix
      sourceLevel height indexed hRows native
  have candidateDataQ : Rd_quad_d candidateCode carrier candidateHeight Q top := by
    rw [← eq]
    exact candidateData
  have movement := js_stack_active_construction_range_l Z tree moves range activePayload
  have ancestry := js_stack_candidate_row_ancestry_of_union_movement_l Z
    (root := root) (treeOrder := treeOrder) (mapTable := mapTable) members movement
  have avoids := js_stack_candidate_native_passive_cut_avoids_cofinality_l Z tree moves
    selectedSubset ancestry candidateMember candidateDataQ forbidden
  intro row rowIndex criticalPoint extenderCode rowPassive rowTag
  exact avoids row rowIndex criticalPoint extenderCode (eq ▸ rowPassive) rowTag

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
