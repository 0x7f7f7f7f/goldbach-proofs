import Conjectures.YesMetaSetTheory.JensenSteelReflectedFinitaryHullRootRange.LocalCoreDefinabilityOldRoot

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_finitary_hull_root_range_l
    {ω W Y f T D F K D' K' A B H J : M.Domain}
    (arrow : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f W Y)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K D W)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K' D' Y)
    (tuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω W F)
    (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D T F)
    (rows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω W Y T K K' f)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) f A B)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω W T K A H)
    (targetHull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y T K' B J) :
    ∀ value, M.mem value J → ∃ preimage, Rd_entry_d preimage value f := by
  obtain ⟨imageSet, hullImage, imageHull⟩ :=
    js_finitary_hull_iteration_image_l (kp_pair_l (ZF.modelsKP Z)) Z arrow sourceGraph targetGraph
      tuples tableDomain rows seedImage hull
  have same : J = imageSet := fc_hull_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 targetHull imageHull
  intro value hvalue
  obtain ⟨preimage, _, entry⟩ := (hullImage value).mp (same ▸ hvalue)
  exact ⟨preimage, entry⟩

theoremₛ js_local_core_weasel_old_root_reflection_hull_contradiction_l
    {ω zero one β treeTable modelTable mapTable extenderTable auxiliary
      degreesTable exchangeTable lambdaTable collapseTable terminalNode f
      rootCode W R tipCode Y S s i p e h κ ℓ F κImage image stageCode X P
      seed targetSeed hull rootHullDomain rootHullSeq rootHullGraph
      hullTable hullDomain hullDomain' hullSeq hullGraph hullGraph'
      sourceAllowed targetAllowed : M.Domain}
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
    (rootRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω W Y hullTable rootHullGraph hullGraph' f)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) hullGraph hullDomain X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) hullGraph' hullDomain' Y)
    (tuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X hullSeq)
    (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) hullDomain hullTable hullSeq)
    (rows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y hullTable hullGraph hullGraph' h)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) h seed targetSeed)
    (sourceHull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph seed hull)
    (sourceDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph sourceAllowed κ)
    (sourceSeedMem : M.mem seed sourceAllowed)
    (targetSeedMem : M.mem targetSeed targetAllowed) :
    False := by
  have rootArrow := maps.typed zero terminalNode f rootCode W R tipCode Y S
    terminalMap rootRow tipRow rootModel.1 tipModel.1
  obtain_dep ⟨_, _, _, _, _, _, _, _, rootSourceHull⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega (T := hullTable) rootGraph seedRoot
  obtainₛ rootRangeSet, rootRangeSpec :=
    ⟪value ∈ Y | ∃ preimage ∈ W, Formula.satisfies_orderedPairMem_iff(preimage, value, f)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have rootRange : ∀ value, M.mem value rootRangeSet →
      ∃ preimage, Rd_entry_d preimage value f := by
    intro value hvalue
    obtain ⟨_, preimage, _, entry⟩ := (rootRangeSpec value).mp hvalue
    exact ⟨preimage, entry⟩
  have reflectionHullRange : M.mem targetSeed targetAllowed →
      ∀ imageSet, Ev_image_d (kp_pair_l (ZF.modelsKP Z)) h hull imageSet →
      Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y hullTable hullGraph' targetSeed imageSet →
      M.mem κ imageSet → M.mem κ rootRangeSet := by
    intro _ imageSet _ targetHull κInImage
    obtain ⟨preimage, entry⟩ :=
      js_finitary_hull_root_range_l Z rootArrow.1 rootGraph targetGraph
        rootTuples rootTableDomain rootRows rootSeedImage rootSourceHull targetHull κ κInImage
    exact (rootRangeSpec κ).mpr
      ⟨targetHull.2.1 κ κInImage, preimage, rootArrow.1.1.input_mem_of_pairMember entry, entry⟩
  exact js_local_core_weasel_old_root_reflection_contradiction_l Z
    (auxiliary := auxiliary) (degreesTable := degreesTable) (exchangeTable := exchangeTable)
    (lambdaTable := lambdaTable) (ℓ := ℓ) (F := F) (κImage := κImage) maps start terminalMap
    rootRow rootModel rootTransitive tipRow tipModel tipTransitive stageRow stageModel
    stageTransitive terminalCritical tailFixed sourceGraph targetGraph tuples tableDomain rows
    seedImage sourceHull sourceDef sourceSeedMem targetSeedMem rootRange reflectionHullRange

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
