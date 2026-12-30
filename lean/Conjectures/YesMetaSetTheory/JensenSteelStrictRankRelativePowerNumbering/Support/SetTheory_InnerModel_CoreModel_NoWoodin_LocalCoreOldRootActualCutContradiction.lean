import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreRightCriticalDisagreementIndex
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.LocalCoreOldRootSelectedTailReflection
import Conjectures.YesMetaSetTheory.JensenSteelPrefixAndLocalSourceBounds.LocalCoreDefinabilityOldRoot

/-! # The indexed W-side row at the actual old-root cut

The first moving W-side row is read with its completed Jensen index.  A real
disagreement at the exchange cut identifies that index with the cut.  The exact
and proper-restriction cases then provide an actual row of the applied extender
for the source-row lookup.  Selected-tail reflection supplies the row graph
consumed by the existing old-root reflection contradiction.
-/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The completed data of the first moving W-side row after the exchange cut
has been identified with the actual cut.  The conditional short restriction is
kept in the form exported by the Round 91 producer. -/
structure Js_local_core_right_indexed_cut_row_d (ω κ α : M.Domain) : Type u where
  stage : M.Domain
  moveIndex : M.Domain
  operation : M.Domain
  firstMap : M.Domain
  tailMap : M.Domain
  length : M.Domain
  extender : M.Domain
  index : M.Domain
  row : M.Domain
  full : M.Domain
  payload : It_payload_d operation κ length extender
  tag : Rd_triple_d row index κ full
  index_eq : index = α
  short : M.mem length α → M.mem length index ∧
    ∀ v U, Rd_entry_d v U extender ↔
      (∃ n, M.mem n ω ∧ Fn0_d n length v) ∧ Rd_entry_d v U full

/-- The Round 91 indexed producer, specialized by a genuine disagreement at
the exchange cut.  Minimality rules out a strictly later first disagreement,
so the completed index is exactly the cut. -/
theoremₛ js_local_core_right_indexed_cut_row_l
    {ω zero rootCode γ T Q E G t g W R tipCode Y S κ image
      owners rows competitorOwners α : M.Domain}
    (tree : It_tree_d Z ω rootCode γ T Q G E)
    (empty : ∀ x, ¬ M.mem x zero)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (tw : M.TransitiveSet W)
    (targetRow : Rd_entry_d t tipCode Q)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y S) (ty : M.TransitiveSet Y)
    (literal : ∀ i a, Rd_entry_d i a Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) a)
    (terminal : It_map_d G zero t g) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W g κ image)
    (indexed : Steel_indexed_moves_d Z ω Q E owners rows) (oα : M.IsOrdinal α)
    (comparison : ∀ i index A, Steel_indexed_application_d ω Q E owners rows i index →
      Rd_entry_d i A owners →
      ∃ j B, Rd_entry_d j B competitorOwners ∧ Js_cover_first_disagreement_d A B index ∧
        ∀ k r point graph, M.mem k α → Rd_triple_d r k point graph →
          (M.mem r A ↔ M.mem r B))
    (cutDisagreement : ∀ A B index,
      Js_cover_first_disagreement_d A B index →
      (α = index ∨ M.mem α index) →
      Js_cover_first_disagreement_d A B α) :
    Nonempty (Js_local_core_right_indexed_cut_row_d ω κ α) := by
  obtain_dep ⟨s, i, pred, e, h, p, L, F, index, A, row, full, j, B,
      st, succ, parent, firstMap, tail, operation, payload, owner, selectedRow,
      rowMem, tag, competitor, disagree, bound, short, _⟩ :=
    js_local_core_right_selected_disagreement_index_l Z tree empty root tw
      targetRow target ty literal terminal critical indexed oα comparison
  have cut := cutDisagreement A B index disagree bound
  have indexEq : index = α := by
    rcases bound with same | below
    · exact same.symm
    · obtain_dep ⟨r, point, graph, code, differs⟩ := cut.differs
      have same := disagree.below α r point graph below code
      rcases differs with ⟨inA, notB⟩ | ⟨inB, notA⟩
      · exact (notB (same.mp inA)).elim
      · exact (notA (same.mpr inB)).elim
  exact ⟨{
    stage := s
    moveIndex := i
    operation := p
    firstMap := e
    tailMap := h
    length := L
    extender := F
    index := index
    row := row
    full := full
    payload := payload
    tag := tag
    index_eq := indexEq
    short := short }⟩

/-- The actual old-root branch consumes the indexed cut row.  In the exact
length case the applied and completed extenders coincide; in the short case
the Round 91 proper restriction cuts the completed row out of the applied
extender.  Either case gives the source-row lookup an actual applied row. -/
theoremₛ js_local_core_old_root_actual_indexed_cut_contradiction_l
    {ω zero one β treeTable modelTable mapTable extenderTable
      collapseTable t g
      rootCode W R tipCode Y S stageCode X P κ image α
      stageDefault stageCodes stageParams stageRuleGraph
      reflectedParams reflectedDomain stageGraph
      seed targetSeed hull hullTable sourceAllowed targetAllowed rootRangeSet : M.Domain}
    (selected : Js_local_core_right_indexed_cut_row_d ω κ α)
    (maps : Js_phalanx_actual_maps_d Z ω one treeTable modelTable mapTable collapseTable)
    (start : Js_cover_branch_start_d one β treeTable mapTable extenderTable zero t
      selected.stage selected.moveIndex selected.operation selected.firstMap selected.tailMap)
    (terminal : It_map_d mapTable zero t g)
    (rootRow : Rd_entry_d zero rootCode modelTable)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (rootTransitive : M.TransitiveSet W)
    (tipRow : Rd_entry_d t tipCode modelTable)
    (tipModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y S) (tipTransitive : M.TransitiveSet Y)
    (stageRow : Rd_entry_d selected.stage stageCode modelTable)
    (stageModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P) (stageTransitive : M.TransitiveSet X)
    (terminalCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W g κ image)
    (tailFixed : Rd_entry_d κ κ selected.tailMap)
    (lengthCase : (selected.length = selected.index ∧ selected.extender = selected.full) ∨
      M.mem selected.length α)
    (fullRow : ∃ n v U, M.mem n ω ∧ Fn0_d n selected.length v ∧
      Rd_entry_d v U selected.full)
    (sourceRowDef : It_payload_d selected.operation κ selected.length selected.extender →
      Rd_triple_d selected.row selected.index κ selected.full →
      ∀ v U, Rd_entry_d v U selected.extender →
        (selected.length = α ∨ M.mem selected.length α) →
        Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable stageGraph sourceAllowed κ)
    (stageRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X stageDefault stageCodes stageParams
      hullTable reflectedDomain stageRuleGraph)
    (hωX : M.mem ω X)
    (stagePair : ∀ a b, M.mem a X → M.mem b X →
      ∃ code, M.mem code X ∧ Pair_d M code a b)
    (stageUnion : ∀ value, M.mem value X →
      ∃ code, M.mem code X ∧ M.IsUnionOf code value)
    (reflectedDomainSpec : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) reflectedDomain hullTable reflectedParams)
    (reflectedSpace : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X reflectedParams)
    (stageGraphFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) stageGraph reflectedDomain X)
    (reflectedFinite : ∀ s', M.mem s' reflectedParams →
      ∃ n, M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n X)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) selected.tailMap seed targetSeed)
    (sourceHull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable stageGraph seed hull)
    (sourceSeedMem : M.mem seed sourceAllowed)
    (targetSeedMem : M.mem targetSeed targetAllowed)
    (rootRange : ∀ y, M.mem y rootRangeSet → ∃ x, Rd_entry_d x y g)
    (reflectionHullRange : ∀ tipDomain' tipGraph',
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tipGraph' tipDomain' Y →
      M.mem targetSeed targetAllowed →
      ∀ imageSet, Ev_image_d (kp_pair_l (ZF.modelsKP Z)) selected.tailMap hull imageSet →
        Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y hullTable tipGraph' targetSeed imageSet →
        M.mem κ imageSet → M.mem κ rootRangeSet) :
    False := by
  have sourceDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable stageGraph sourceAllowed κ := by
    obtain_dep ⟨n, v, U, hn, hv, hfull⟩ := fullRow
    rcases lengthCase with ⟨lengthEq, graphEq⟩ | short
    · have atCut : selected.length = α := lengthEq.trans selected.index_eq
      exact sourceRowDef selected.payload selected.tag v U
        (graphEq.symm ▸ hfull) (Or.inl atCut)
    · have proper := (selected.short short).2
      have applied := (proper v U).mpr ⟨⟨n, hn, hv⟩, hfull⟩
      exact sourceRowDef selected.payload selected.tag v U applied (Or.inr short)
  have tailArrow := maps.typed selected.stage t selected.tailMap stageCode X P tipCode Y S
    start.tail_map stageRow tipRow stageModel.1 tipModel.1
  obtain_dep ⟨tipDomain, tipGraph, _, tipGraphFn, _, tailRows⟩ :=
    js_old_root_selected_reflected_tail_rows_l Z maps.omega stageTransitive tipTransitive
      stageModel tipModel tailArrow stageRule hωX stagePair stageUnion
      reflectedDomainSpec stageGraphFn reflectedFinite
  exact js_local_core_weasel_old_root_reflection_contradiction_l Z
    (auxiliary := treeTable) (degreesTable := treeTable) (exchangeTable := treeTable)
    (lambdaTable := treeTable) (κImage := image)
    (ℓ := selected.length) (F := selected.extender) maps start terminal
    rootRow rootModel rootTransitive tipRow tipModel tipTransitive
    stageRow stageModel stageTransitive terminalCritical tailFixed
    stageGraphFn tipGraphFn reflectedSpace reflectedDomainSpec tailRows
    seedImage sourceHull sourceDef sourceSeedMem targetSeedMem rootRange
    (reflectionHullRange tipDomain tipGraph tipGraphFn)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
