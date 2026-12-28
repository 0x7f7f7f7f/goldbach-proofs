import Conjectures.YesMetaSetTheory.JensenSteelReflectedFinitaryHullRootRange.LocalCoreFirstCriticalExact
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison.ThickDefComparison

/-! # Lemma 6.1: the definable old-root exchange point

The original first active row has critical point below the exchange cut.
When that point is below `τ` and `τ ⊆ Def^W`, it is an actual definable
ordinal.  The original tail fixes it, whereas the terminal root map misses
it from its range.  A reflection leg which puts the transported thick hull
into the terminal root range therefore contradicts the terminal critical
point.

This file isolates the no-dropping old-root branch.  It does not assume
that comparison ends above the second root, and it does not assume
nondefinability at the exchange point.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The critical point of an actual elementary arrow is not in its range. -/
theoremₛ js_local_core_weasel_critical_not_in_range_l
    {ω sourceCode targetCode X R Y S arrowGraph κ image : M.Domain}
    (hω : M.IsOmega ω)
    (sourceTransitive : M.TransitiveSet X) (targetTransitive : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) sourceCode X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) targetCode Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω sourceCode targetCode X Y arrowGraph)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X arrowGraph κ image) :
    ¬ ∃ preimage, Rd_entry_d preimage κ arrowGraph := by
  rintro ⟨preimage, entry⟩
  have preimageOrdinal : M.IsOrdinal preimage := by
    have transfer := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hω sourceTransitive targetTransitive
      source target arrow (n := 1) (KP.ord0_m .newest)
      (by simp -implicitDefEqProofs) (KP.ord0_delta_l ..)
      ⟨fun _ => preimage, fun _ => preimage⟩
      ⟨fun _ => κ, fun _ => κ⟩ (fun _ => entry)
    simp only [KP.ord0_sat_l (ZF.modelsKP Z)] at transfer
    exact transfer.mpr critical.ordinal
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) preimageOrdinal critical.ordinal with
    same | below | above
  · subst preimage
    have imageEq := arrow.1.1.1.2 κ image κ critical.image entry
    exact critical.moved imageEq.symm
  · have fixed := critical.fixed preimage below
    have same' := arrow.1.1.1.2 preimage preimage κ fixed entry
    exact KP.mem_irrefl_d (ZF.modelsKP Z) κ (same' ▸ below)
  · have downward := arrow.ordinal_le_l Z hω sourceTransitive targetTransitive
      source target entry preimageOrdinal
    exact KP.mem_irrefl_d (ZF.modelsKP Z) κ (downward κ above)

/-- A tail-fixed definable ordinal transported through a thick hull cannot
    lie in the range of the terminal root map when that range has the
    reflection-leg hull property. -/
theoremₛ js_local_core_weasel_tail_hull_root_exchange_l
    {ω tailCode tipCode tailRel tipRel tailMap rootCode rootRel rootMap
      X Y W seed targetSeed hull hullTable hullDomain hullDomain' hullSeq hullGraph
      hullGraph' sourceAllowed targetAllowed rootRangeSet κ rootImage : M.Domain}
    (hω : M.IsOmega ω)
    (tailTransitive : M.TransitiveSet X) (tipTransitive : M.TransitiveSet Y)
    (rootTransitive : M.TransitiveSet W)
    (tailSource : Smem_d (kp_pair_l (ZF.modelsKP Z)) tailCode X tailRel)
    (tipTarget : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y tipRel)
    (rootSource : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W rootRel)
    (tailArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω tailCode tipCode X Y tailMap)
    (rootArrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode tipCode W Y rootMap)
    (rootCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W rootMap κ rootImage)
    (tailFixed : Rd_entry_d κ κ tailMap)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) hullGraph hullDomain X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) hullGraph' hullDomain' Y)
    (tuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X hullSeq)
    (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) hullDomain hullTable hullSeq)
    (rows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y hullTable hullGraph hullGraph' tailMap)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) tailMap seed targetSeed)
    (sourceHull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph seed hull)
    (sourceDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph sourceAllowed κ)
    (sourceSeedMem : M.mem seed sourceAllowed)
    (targetSeedMem : M.mem targetSeed targetAllowed)
    (rootRange : ∀ y, M.mem y rootRangeSet → ∃ x, Rd_entry_d x y rootMap)
    (reflectionHullRange : M.mem targetSeed targetAllowed →
      ∀ imageSet, Ev_image_d (kp_pair_l (ZF.modelsKP Z)) tailMap hull imageSet →
      Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y hullTable hullGraph' targetSeed imageSet →
      M.mem κ imageSet → M.mem κ rootRangeSet) :
    False := by
  obtain ⟨imageSet, hullImage, targetHull⟩ :=
    js_finitary_hull_iteration_image_l (kp_pair_l (ZF.modelsKP Z)) Z tailArrow.1 sourceGraph targetGraph
      tuples tableDomain rows seedImage sourceHull
  have sourceContains := sourceDef.2 seed sourceSeedMem hull sourceHull
  have κInImage : M.mem κ imageSet :=
    (hullImage κ).mpr ⟨κ, sourceContains, tailFixed⟩
  have κInRootRange := reflectionHullRange targetSeedMem imageSet hullImage
    targetHull κInImage
  obtain ⟨preimage, rootEntry⟩ := rootRange κ κInRootRange
  exact js_local_core_weasel_critical_not_in_range_l Z hω rootTransitive
    tipTransitive rootSource tipTarget rootArrow rootCritical ⟨preimage, rootEntry⟩

/-- The exact original first active row, together with `τ ⊆ Def^W`, gives
    an actual definable exchange point fixed by the original tail and
    omitted by the terminal root range. -/
theoremₛ js_local_core_weasel_definable_exchange_point_l
    {ω zero one β treeTable modelTable mapTable extenderTable auxiliary
      degreesTable exchangeTable lambdaTable collapseTable α terminalNode f
      rootCode W R tipCode Y S τ allowed hullTable hullGraph : M.Domain}
    (tree : Js_phalanx_tables_d Z one β treeTable modelTable mapTable extenderTable
      auxiliary degreesTable exchangeTable lambdaTable collapseTable)
    (maps : Js_phalanx_actual_maps_d Z ω one treeTable modelTable mapTable collapseTable)
    (steps : ∀ i s, M.mem s β → M.mem one s → M.SuccessorOf s i →
      It_step_d Z ω treeTable modelTable mapTable extenderTable i s)
    (limits : ∀ s, M.mem s β → M.mem one s → M.IsLimitOrdinal s →
      It_limit_d treeTable modelTable mapTable s)
    (sources : ∀ h v, Rd_entry_d h v modelTable → It_source_d Z ω v)
    (literal : ∀ h v, Rd_entry_d h v modelTable → It_mem_d (kp_pair_l (ZF.modelsKP Z)) v)
    (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d treeTable extenderTable exchangeTable)
    (exchange : Rd_entry_d zero α exchangeTable)
    (oα : M.IsOrdinal α) (afterRoots : M.mem one terminalNode)
    (terminalMap : It_map_d mapTable zero terminalNode f)
    (rootRow : Rd_entry_d zero rootCode modelTable)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (rootTransitive : M.TransitiveSet W)
    (tipRow : Rd_entry_d terminalNode tipCode modelTable)
    (tipModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y S) (tipTransitive : M.TransitiveSet Y)
    (defW : ∀ ξ, M.mem ξ τ →
      Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω W hullTable hullGraph allowed ξ)
    (oτ : M.IsOrdinal τ) (ατ : α = τ ∨ M.mem α τ) :
    ∃ s i p e h κ ℓ F κImage image,
      Js_cover_branch_start_d one β treeTable mapTable extenderTable zero
        terminalNode s i p e h ∧
      It_payload_d p κ ℓ F ∧ M.mem κ α ∧ M.mem κ τ ∧
      Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω W hullTable hullGraph allowed κ ∧
      Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W e κ κImage ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f κ image ∧
      Rd_entry_d κ κ h ∧ (∀ x, M.mem x κ → Rd_entry_d x x h) ∧
      ¬ ∃ x, Rd_entry_d x κ f := by
  obtain_dep ⟨s, i, p, e, h, κ, ℓ, F, κImage, image, start, payload, below,
      firstCritical, terminalCritical, tailFixed, tailStays⟩ :=
    js_local_core_weasel_exact_terminal_critical_l Z tree maps steps limits sources
      literal empty second first exchange oα afterRoots terminalMap rootRow rootModel
      rootTransitive tipRow tipModel tipTransitive
  have κτ : M.mem κ τ := ατ.elim (fun same => same ▸ below)
    (fun h => oτ.transitive α h κ below)
  have rootArrow := maps.typed zero terminalNode f rootCode W R tipCode Y S
    terminalMap rootRow tipRow rootModel.1 tipModel.1
  have notInRange := js_local_core_weasel_critical_not_in_range_l Z maps.omega
    rootTransitive tipTransitive rootModel tipModel rootArrow terminalCritical
  exact ⟨s, i, p, e, h, κ, ℓ, F, κImage, image, start, payload, below, κτ,
    defW κ κτ, firstCritical, terminalCritical, tailFixed, tailStays, notInRange⟩

/-- Old-root exclusion interface for the actual no-dropping branch.  The
    only reflection-leg input is range membership for the one transported
    thick hull; nondefinability at `κ` is not an input. -/
theoremₛ js_local_core_weasel_old_root_reflection_contradiction_l
    {ω zero one β treeTable modelTable mapTable extenderTable auxiliary
      degreesTable exchangeTable lambdaTable collapseTable terminalNode f
      rootCode W R tipCode Y S s i p e h κ ℓ F κImage image stageCode X P
      seed targetSeed hull hullTable hullDomain hullDomain' hullSeq hullGraph hullGraph'
      sourceAllowed targetAllowed rootRangeSet : M.Domain}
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
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) hullGraph hullDomain X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) hullGraph' hullDomain' Y)
    (tuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X hullSeq)
    (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) hullDomain hullTable hullSeq)
    (rows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y hullTable hullGraph hullGraph' h)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) h seed targetSeed)
    (sourceHull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph seed hull)
    (sourceDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph sourceAllowed κ)
    (sourceSeedMem : M.mem seed sourceAllowed)
    (targetSeedMem : M.mem targetSeed targetAllowed)
    (rootRange : ∀ y, M.mem y rootRangeSet → ∃ x, Rd_entry_d x y f)
    (reflectionHullRange : M.mem targetSeed targetAllowed →
      ∀ imageSet, Ev_image_d (kp_pair_l (ZF.modelsKP Z)) h hull imageSet →
      Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y hullTable hullGraph' targetSeed imageSet →
      M.mem κ imageSet → M.mem κ rootRangeSet) :
    False := by
  have tailArrow := maps.typed s terminalNode h stageCode X P tipCode Y S
    start.tail_map stageRow tipRow stageModel.1 tipModel.1
  have rootArrow := maps.typed zero terminalNode f rootCode W R tipCode Y S
    terminalMap rootRow tipRow rootModel.1 tipModel.1
  exact js_local_core_weasel_tail_hull_root_exchange_l Z maps.omega stageTransitive
    tipTransitive rootTransitive stageModel tipModel rootModel tailArrow rootArrow
    terminalCritical tailFixed sourceGraph targetGraph tuples tableDomain rows
    seedImage sourceHull sourceDef sourceSeedMem targetSeedMem rootRange reflectionHullRange

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
