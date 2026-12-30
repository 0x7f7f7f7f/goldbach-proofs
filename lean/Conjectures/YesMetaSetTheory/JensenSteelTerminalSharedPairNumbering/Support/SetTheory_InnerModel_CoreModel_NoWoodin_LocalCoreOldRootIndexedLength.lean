import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreOldRootActualCutContradiction

/-! # The native indexed application at the old-root cut

The comparison supplies a real disagreement at the exchange cut and agrees
below that cut. The indexed application then gives the exact-or-short
alternative for the selected extender. Locality of that same extender yields
a concrete finite-support row for the old-root contradiction.

-/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The cut row and length alternative recovered from one indexed application,
    with an applied support row taken from its actual owner's measure table. -/
structure Js_local_core_right_indexed_length_witness_d
    (ω κ α : M.Domain) : Type u where
  base : Js_local_core_right_indexed_cut_row_d ω κ α
  exactOrShort :
    (base.length = base.index ∧ base.extender = base.full) ∨
      (M.mem base.length base.index ∧ ∀ v U, Rd_entry_d v U base.extender ↔
        (∃ n, M.mem n ω ∧ Fn0_d n base.length v) ∧ Rd_entry_d v U base.full)
  support : M.Domain
  supportFunction : M.Domain
  supportImage : M.Domain
  supportMem : M.mem support ω
  supportFn : Fn0_d support base.length supportFunction
  supportRow : Rd_entry_d supportFunction supportImage base.extender

/-- The consumer's length alternative is a consequence of the native
    application and the proved identification of its index with the cut. -/
theoremₛ Js_local_core_right_indexed_length_witness_d.length_case_l
    {ω κ α : M.Domain}
    (selected : Js_local_core_right_indexed_length_witness_d ω κ α) :
    (selected.base.length = selected.base.index ∧
      selected.base.extender = selected.base.full) ∨ M.mem selected.base.length α := by
  rcases selected.exactOrShort with exactCase | shortCase
  · exact Or.inl exactCase
  · right
    exact (congrArg (M.mem selected.base.length) selected.base.index_eq).mp shortCase.1

/-- The fixed support row is a row of the completed extender.  In the
    exact case the two extenders are equal; in the short case the native
    restriction reads the same support function back from the applied row. -/
theoremₛ Js_local_core_right_indexed_length_witness_d.full_row_l
    {ω κ α : M.Domain}
    (selected : Js_local_core_right_indexed_length_witness_d ω κ α) :
    ∃ n v U, M.mem n ω ∧ Fn0_d n selected.base.length v ∧
      Rd_entry_d v U selected.base.full := by
  refine ⟨selected.support, selected.supportFunction, selected.supportImage,
    selected.supportMem, selected.supportFn, ?_⟩
  rcases selected.exactOrShort with ⟨_, graphEq⟩ | ⟨_, proper⟩
  · exact graphEq ▸ selected.supportRow
  · exact ((proper selected.supportFunction selected.supportImage).mp
      selected.supportRow).2

/-- Read both length cases and construct the support row from the selected
    native application. A row where the compared sequences disagree at `α`
    identifies the completed index with the exchange cut. -/
theoremₛ js_local_core_right_indexed_length_witness_l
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
        Js_cover_sequence_disagree_d A B α ∧
        ∀ k r point graph, M.mem k α → Rd_triple_d r k point graph →
          (M.mem r A ↔ M.mem r B)) :
    Nonempty (Js_local_core_right_indexed_length_witness_d ω κ α) := by
  obtain_dep ⟨s, i, _, b, _, _, e, h, p, X, _, _, L, F, index, A, row, full,
      _, _, _, _, ownerRow, _, _, firstMap, tail,
      operation, active, _, _, payload, indexOrdinal, application,
      ownerSequenceRow, selectedRow, rowMem, tag, restricted, _⟩ :=
    js_local_core_right_critical_indexed_application_l Z tree empty root tw
      targetRow target ty literal terminal critical indexed
  obtain_dep ⟨_, B, _, disagree, differsAtCut, agree⟩ :=
    comparison i index A application ownerSequenceRow
  have indexEq : index = α := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oα indexOrdinal with same | cutBelow | indexBelow
    · exact same.symm
    · obtain_dep ⟨r, point, graph, code, differs⟩ := differsAtCut
      have same := disagree.below α r point graph cutBelow code
      exact (differs.elim (fun h => h.2 (same.mp h.1)) (fun h => h.2 (same.mpr h.1))).elim
    · obtain_dep ⟨r, point, graph, code, differs⟩ := disagree.differs
      have same := agree index r point graph indexBelow code
      exact (differs.elim (fun h => h.2 (same.mp h.1)) (fun h => h.2 (same.mpr h.1))).elim
  have short (hL : M.mem L α) : M.mem L index ∧ ∀ v U, Rd_entry_d v U F ↔
      (∃ n, M.mem n ω ∧ Fn0_d n L v) ∧ Rd_entry_d v U full := by
    rcases restricted with ⟨eq, _⟩ | proper
    · have below : M.mem index α := eq ▸ hL
      have impossible : M.mem α α := by
        simpa only [indexEq] using below
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) α impossible).elim
    · exact proper
  obtain_dep ⟨O, Rₒ, _, ownerModel, owner⟩ :=
    (tree.sources i b ownerRow).mem_l Z (literal i b ownerRow)
  have loc := active.local_mem_l Z owner.omega owner.transitive ownerModel payload
  obtain_dep ⟨hw, hκ, hL, hF, sat⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp loc
  let nx : Nonempty {x // M.mem x O} := ⟨⟨ω, hw⟩⟩
  let N := rt_model_l O nx
  let w : N.Domain := ⟨ω, hw⟩
  let k : N.Domain := ⟨κ, hκ⟩
  let l : N.Domain := ⟨L, hL⟩
  let ef : N.Domain := ⟨F, hF⟩
  let J := rt_pair_l owner.transitive nx Z.1 (owner.algebra_l (ZF.modelsKP Z)).pair
  let ρ : Env N 4 := ⟨Fin.cases ef (Fin.cases l (Fin.cases k (fun _ => w))), fun _ => w⟩
  have pre : Ex_short_d J w k l ef :=
    (ex_short_sat_l J (rt_model_ext_l Z.1 owner.transitive nx) ρ
      (.bound 3) (.bound 2) (.bound 1) .newest).mp sat
  obtain_dep ⟨n, hnum⟩ := num_exists_l (ZF.modelsKP Z) 0
  have hn : M.mem n ω := num_mem_l Z.1 owner.omega hnum
  have ωκ : M.mem ω κ := pre.uncountable
  have κL : M.mem κ L := pre.above
  have ord := loc.ordinals_l (ZF.modelsKP Z) owner.transitive owner.code
  obtainₛ v, fn, _ := ⟪n ↦ ω⟫ using (kp_pair_l (ZF.modelsKP Z)) via ωκ
  have vκ := fn0_of_function_l (ZF.modelsKP Z) fn
  have vFnL := vκ.mono_target_l (ord.2.transitive κ κL)
  have hv := sc_finite_function_l (ZF.modelsKP Z) owner.omega owner.transitive (owner.algebra_l (ZF.modelsKP Z)).pair
    (owner.algebra_l (ZF.modelsKP Z)).union hw (owner.transitive κ hκ) hn vκ
  let n' : N.Domain := ⟨n, owner.transitive ω hw n hn⟩
  let v' : N.Domain := ⟨v, hv⟩
  obtain_dep ⟨U, vU⟩ := pre.measures.total n' v' hn
    ((rt_fn_l owner.transitive nx Z.1 n' l v').mpr vFnL)
  have supportRow : Rd_entry_d v U.val F :=
    (rt_entry_l owner.transitive nx Z.1 v' U ef).mp vU
  exact ⟨{
    base := {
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
      short := short
    }
    exactOrShort := restricted
    support := n
    supportFunction := v
    supportImage := U.val
    supportMem := hn
    supportFn := vFnL
    supportRow := supportRow
  }⟩

/-- The actual old-root consumer, with both Round 92 inputs recovered from
    the retained application.  The fixed support row is reused, and the
    resulting length case and completed row are passed to the existing
    actual-cut contradiction. -/
theoremₛ js_local_core_old_root_indexed_length_contradiction_l
    {ω zero one β treeTable modelTable mapTable extenderTable
      collapseTable t g
      rootCode W R tipCode Y S stageCode X P κ image α
      stageDefault stageCodes stageParams stageRuleGraph
      reflectedParams reflectedDomain stageGraph
      seed targetSeed hull hullTable sourceAllowed targetAllowed rootRangeSet : M.Domain}
    (selected : Js_local_core_right_indexed_length_witness_d ω κ α)
    (maps : Js_phalanx_actual_maps_d Z ω one treeTable modelTable mapTable collapseTable)
    (start : Js_cover_branch_start_d one β treeTable mapTable extenderTable zero t
      selected.base.stage selected.base.moveIndex selected.base.operation
      selected.base.firstMap selected.base.tailMap)
    (terminal : It_map_d mapTable zero t g)
    (rootRow : Rd_entry_d zero rootCode modelTable)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (rootTransitive : M.TransitiveSet W)
    (tipRow : Rd_entry_d t tipCode modelTable)
    (tipModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y S) (tipTransitive : M.TransitiveSet Y)
    (stageRow : Rd_entry_d selected.base.stage stageCode modelTable)
    (stageModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P) (stageTransitive : M.TransitiveSet X)
    (terminalCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W g κ image)
    (tailFixed : Rd_entry_d κ κ selected.base.tailMap)
    (sourceRowDef : It_payload_d selected.base.operation κ selected.base.length selected.base.extender →
      Rd_triple_d selected.base.row selected.base.index κ selected.base.full →
      ∀ v U, Rd_entry_d v U selected.base.extender →
        (selected.base.length = α ∨ M.mem selected.base.length α) →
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
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) selected.base.tailMap seed targetSeed)
    (sourceHull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable stageGraph seed hull)
    (sourceSeedMem : M.mem seed sourceAllowed)
    (targetSeedMem : M.mem targetSeed targetAllowed)
    (rootRange : ∀ y, M.mem y rootRangeSet → ∃ x, Rd_entry_d x y g)
    (reflectionHullRange : ∀ tipDomain' tipGraph',
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) tipGraph' tipDomain' Y →
      M.mem targetSeed targetAllowed →
      ∀ imageSet, Ev_image_d (kp_pair_l (ZF.modelsKP Z)) selected.base.tailMap hull imageSet →
        Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y hullTable tipGraph' targetSeed imageSet →
        M.mem κ imageSet → M.mem κ rootRangeSet) :
    False := by
  have lengthCase : (selected.base.length = selected.base.index ∧
      selected.base.extender = selected.base.full) ∨ M.mem selected.base.length α :=
    selected.length_case_l
  have fullRow : ∃ n v U, M.mem n ω ∧ Fn0_d n selected.base.length v ∧
      Rd_entry_d v U selected.base.full := selected.full_row_l
  exact js_local_core_old_root_actual_indexed_cut_contradiction_l Z
    selected.base maps start terminal rootRow rootModel rootTransitive
    tipRow tipModel tipTransitive stageRow stageModel stageTransitive
    terminalCritical tailFixed lengthCase fullRow sourceRowDef stageRule
    hωX stagePair stageUnion reflectedDomainSpec reflectedSpace stageGraphFn
    reflectedFinite seedImage sourceHull sourceSeedMem targetSeedMem rootRange
    reflectionHullRange

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
