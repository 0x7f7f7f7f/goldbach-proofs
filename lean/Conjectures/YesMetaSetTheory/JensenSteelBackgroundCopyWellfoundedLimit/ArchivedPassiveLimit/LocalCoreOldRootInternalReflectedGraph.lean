import Conjectures.YesMetaSetTheory.JensenSteelBackgroundCopyWellfoundedLimit.ArchivedPassiveLimit.LocalCoreOldRootRange

/-! # The old-root contradiction from the internal reflected hull graph

The tail Skolem table is reflected through the actual typed tail map.  Its
functional image supplies the target graph and the exact two-way row
membership needed by the old-root contradiction.  The root-hull row transport
is retained as the precise conditional input on that constructed graph.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Construct the reflected tail graph and its exact rows internally.  Given
    the root-hull row transport on this constructed graph, the old-root
    contradiction closes without a `rowMem` premise or a range premise for
    the critical point. -/
theoremₛ js_local_core_weasel_old_root_internal_reflected_graph_contradiction_l
    {ω zero one β treeTable modelTable mapTable extenderTable auxiliary
      degreesTable exchangeTable lambdaTable collapseTable terminalNode f
      rootCode W R tipCode Y S s i p e h κ ℓ F κImage image stageCode X P
      seed targetSeed rootHullDomain rootHullSeq rootHullGraph
      hullTable hullDomain hullSeq hullGraph
      sourceAllowed targetAllowed tailDefault tailCodeSet tailTupleSpace
      : M.Domain}
    (maps : Js_phalanx_actual_maps_d Z ω one treeTable modelTable mapTable collapseTable)
    (start : Js_cover_branch_start_d one β treeTable mapTable extenderTable zero
      terminalNode s i p e h)
    (terminalMap : It_map_d mapTable zero terminalNode f)
    (rootRow : Rd_entry_d zero rootCode modelTable)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (rootTransitive : M.TransitiveSet W)
    (tipRow : Rd_entry_d terminalNode tipCode modelTable)
    (tipModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y S) (tipTransitive : M.TransitiveSet Y)
    (stageRow : Rd_entry_d s stageCode modelTable)
    (stageModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P) (stageTransitive : M.TransitiveSet X)
    (terminalCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f κ image)
    (tailFixed : Rd_entry_d κ κ h)
    (rootSeedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) f seed targetSeed)
    (seedRoot : M.MemberSubset seed W)
    (rootGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) rootHullGraph rootHullDomain W)
    (rootTuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω W rootHullSeq)
    (rootTableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) rootHullDomain hullTable rootHullSeq)
    (tailRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault tailCodeSet tailTupleSpace
      hullTable hullDomain hullGraph)
    (hωX : M.mem ω X)
    (pair : ∀ a b, M.mem a X → M.mem b X →
      ∃ code, M.mem code X ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value X →
      ∃ code, M.mem code X ∧ M.IsUnionOf code value)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) h seed targetSeed)
    (seedStage : M.MemberSubset seed X)
    (sourceDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph sourceAllowed κ)
    (sourceSeedMem : M.mem seed sourceAllowed)
    (targetSeedMem : M.mem targetSeed targetAllowed) :
    ∃ reflectedDomain reflectedGraph,
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) reflectedGraph reflectedDomain Y ∧
      Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y hullTable hullGraph reflectedGraph h ∧
      (∀ q y, M.PairMember (kp_pair_l (ZF.modelsKP Z)) q y reflectedGraph ↔
        ∃ p x, M.mem p hullDomain ∧ M.mem x X ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) p x hullGraph ∧
          Rd_entry_d p q h ∧ Rd_entry_d x y h) ∧
      (Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω W Y hullTable rootHullGraph reflectedGraph f → False) := by
  have tailArrow := maps.typed s terminalNode h stageCode X P tipCode Y S
    start.tail_map stageRow tipRow stageModel.1 tipModel.1
  obtain_dep ⟨tailDefault', _, tailDefaultImage⟩ :=
    tailArrow.1.1.2.2 tailDefault tailRule.point
  obtain_dep ⟨finiteMem, codeMem, valueBound⟩ :=
    js_skolem_finite_source_inputs_of_pair_union_l Z maps.omega stageTransitive
      pair union hωX tailRule
  have ruleFixed := js_skolem_rule_fixed_of_syntax_pair_union_l Z maps.omega
    stageTransitive tipTransitive stageModel tipModel tailArrow tailRule hωX pair union
  obtain_dep ⟨_, D', K', _, _, _, reflectedGraph, _, rowMem⟩ :=
    js_skolem_reflected_rule_from_table_l Z maps.omega stageTransitive
      tipTransitive stageModel tipModel tailArrow tailRule hωX tailDefaultImage
      finiteMem codeMem valueBound ruleFixed
  have tailRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y hullTable hullGraph K' h :=
    js_skolem_reflected_hull_rows_l Z maps.omega stageTransitive
      tipTransitive stageModel tipModel tailArrow tailRule rowMem hωX finiteMem
      codeMem valueBound ruleFixed
  refine ⟨D', K', reflectedGraph, tailRows, rowMem, ?_⟩
  intro rootRows
  exact js_local_core_weasel_old_root_reflected_table_contradiction_l Z
    (auxiliary := auxiliary) (degreesTable := degreesTable) (exchangeTable := exchangeTable)
    (lambdaTable := lambdaTable) (ℓ := ℓ) (F := F) (κImage := κImage) (hullSeq := hullSeq)
    maps start terminalMap
    rootRow rootModel rootTransitive tipRow tipModel tipTransitive stageRow stageModel
    stageTransitive terminalCritical tailFixed rootSeedImage seedRoot rootGraph rootTuples
    rootTableDomain rootRows reflectedGraph tailRule rowMem hωX pair union seedImage seedStage
    sourceDef sourceSeedMem targetSeedMem

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
