import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroFilterExtension.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverOwnerRelativePowerOrderFromSource

/-! # Relative-power rank enumeration at a source cut

For an ambient rank source, two higher layers below the limit critical point
contain every actual relative power.  Ambient inaccessibility supplies the
shorter ordinal enumeration of that layer.  Rank closure returns the
enumeration graph to the source.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {host : Structure.{u}} (ambient : host.Models ZFC)

/-- The exact small-rank cut needed for source relative powers.  This predicate
asserts neither a numbering of the cut layer nor a bijection of the relative
power itself. -/
noncomputable def Sc_source_power_rank_cut_d
    (interpretation : kpair_convention_l.Interpretation host)
    (sourceSet limit : host.Domain) : Prop :=
  ∀ delta powerSet, host.mem delta limit → Source_d sourceSet delta powerSet →
    ∃ alpha layer,
      host.mem alpha limit ∧ host.IsOrdinal alpha ∧
      V_d interpretation alpha layer ∧ host.mem powerSet layer

theoremₛ js_owner_source_power_rank_cut_of_limit_l
    {sourceSet mu : host.Domain} (muLimit : host.IsLimitOrdinal mu) :
    Sc_source_power_rank_cut_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceSet mu := by
  intro delta powerSet deltaMem power
  obtain_dep ⟨beta, betaMem, deltaBelow⟩ := muLimit.2.2 delta deltaMem
  obtain_dep ⟨alpha, alphaMem, betaBelow⟩ := muLimit.2.2 beta betaMem
  have alphaOrdinal := muLimit.1.mem alphaMem
  obtain_dep ⟨deltaLayer, deltaRank⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) (muLimit.1.mem deltaMem)
  obtain_dep ⟨betaLayer, betaRank⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) (muLimit.1.mem betaMem)
  obtain_dep ⟨alphaLayer, alphaRank⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) alphaOrdinal
  refine ⟨alpha, alphaLayer, alphaMem, alphaOrdinal, alphaRank, ?_⟩
  apply (ZF.v_unfold_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) alphaRank powerSet).mpr
  refine ⟨beta, betaLayer, betaBelow, betaRank, ?_⟩
  intro subset subsetMem
  have contained := ((power subset).mp subsetMem).2
  apply (ZF.v_unfold_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) betaRank subset).mpr
  refine ⟨delta, deltaLayer, deltaBelow, deltaRank, ?_⟩
  exact fun x hx => ZF.v_ordinal_subset_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) deltaRank x (contained x hx)

private theoremₛ source_cut_relative_power_mem_l
    {height sourceSet delta powerSet : host.Domain}
    (heightLimit : host.IsLimitOrdinal height)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) height sourceSet)
    (deltaMem : host.mem delta sourceSet)
    (power : Source_d sourceSet delta powerSet) :
    host.mem powerSet sourceSet := by
  obtainₛ ambientPower, ambientPowerSpec := ⟪𝒫(delta)⟫ via (ZFC.models_zf_l ambient)
  have ambientPowerMem := v_power_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceRank heightLimit deltaMem ambientPowerSpec
  have same : powerSet = ambientPower := (ZFC.models_zf_l ambient).1.eq_of_same_members powerSet ambientPower fun element => by
    constructor
    · intro elementMem
      exact (ambientPowerSpec element).mpr ((power element).mp elementMem).2
    · intro elementMem
      exact (power element).mpr
        ⟨v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceRank ambientPower ambientPowerMem element elementMem,
          (ambientPowerSpec element).mp elementMem⟩
  exact same.symm ▸ ambientPowerMem

private theoremₛ source_cut_rank_bijection_graph_mem_l
    {height sourceSet ordinalTarget range numbering : host.Domain}
    (heightLimit : host.IsLimitOrdinal height)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) height sourceSet)
    (ordinalMem : host.mem ordinalTarget sourceSet)
    (rangeMem : host.mem range sourceSet)
    (bijection : host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) numbering ordinalTarget range) :
    host.mem numbering sourceSet := by
  obtain_dep ⟨bound, boundMem, ordinalBelow, rangeBelow⟩ :=
    v_joint_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceRank ordinalMem rangeMem
  apply v_relation_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceRank heightLimit boundMem
  intro pair pairMem
  obtain_dep ⟨input, inputMem, output, outputMem, pairCode⟩ :=
    (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l ambient)) bijection.1.1).1 pair pairMem
  exact ⟨input, ordinalBelow input inputMem, output, rangeBelow output outputMem,
    pairCode⟩

/-- Produce the source rank-enumeration fragment for an ambient rank source
whose actual relative powers satisfy the small-rank cut.  The enumeration
length is obtained from the ambient cardinal bound, not from a source-local
power bijection or from the final critical rank-size statement. -/
theoremₛ js_owner_source_power_rank_enumeration_of_power_cut_l
    {omega mu cover sourceSet sourceRel height : host.Domain}
    (omegaSpec : host.IsOmega omega)
    (heightLimit : host.IsLimitOrdinal height)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) height sourceSet)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) omega mu cover sourceSet sourceRel)
    (muOrdinal : host.IsOrdinal mu)
    (regular : host.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) mu)
    (strong : host.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) mu)
    (omegaMem : host.mem omega mu) :
    Sc_source_power_rank_enumeration_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceSet mu := by
  intro delta powerSet deltaMem power
  have deltaSource := source.transitive mu source.cardinal_mem delta deltaMem
  have powerMem := source_cut_relative_power_mem_l ambient heightLimit sourceRank
    deltaSource power
  obtain_dep ⟨alpha, layer, alphaMem, alphaOrdinal, ambientLayerRank, powerInLayer⟩ :=
    js_owner_source_power_rank_cut_of_limit_l ambient regular.isLimitOrdinal delta powerSet deltaMem power
  have muHeight := ZF.v_ordinal_height_l (ZFC.models_zf_l ambient) sourceRank muOrdinal source.cardinal_mem
  have alphaHeight := heightLimit.1.transitive mu muHeight alpha alphaMem
  have layerMem := ZF.v_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) ambientLayerRank sourceRank alphaHeight
  obtain_dep ⟨B, F, hB, hF, cert, _⟩ :=
    vr_source_l (ZFC.models_zf_l ambient) sourceRank heightLimit alphaHeight ambientLayerRank
  have layerRank : Vr_d sourceSet alpha layer :=
    ⟨B, F, hB, hF, fun t _ => cert t⟩
  obtain_dep ⟨xi, xiMem, bound⟩ :=
    ZFC.inaccessible_level_small_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ambient omegaSpec omegaMem regular strong
      alphaMem ambientLayerRank
  obtain_dep ⟨gamma, enumeration, gammaMem, gammaCardinal, numbered⟩ :=
    ZF.small_enumeration_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) regular.isCardinal xiMem bound
  have gammaSource := source.transitive mu source.cardinal_mem gamma gammaMem
  have enumerationSource := source_cut_rank_bijection_graph_mem_l ambient heightLimit
    sourceRank gammaSource layerMem numbered
  exact ⟨alpha, gamma, layer, enumeration, powerMem, alphaMem, alphaOrdinal,
    gammaMem, gammaCardinal.1, layerMem, layerRank, enumerationSource, numbered,
    powerInLayer⟩

/-- Actual Round 85 consumer: turn the cut-produced source rank enumerations
into local bijective orders, then invoke the existing local-order theorem to
produce the lower-power enumerations used by the critical-rank bound. -/
theoremₛ js_cover_critical_power_enumerations_of_source_power_cut_l
    {omega mu cover sourceSet sourceRel sourceCode targetCode targetSet targetRel
      compareGraph criticalImage height : host.Domain}
    (omegaSpec : host.IsOmega omega)
    (heightLimit : host.IsLimitOrdinal height)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) height sourceSet)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) omega mu cover sourceSet sourceRel)
    (regular : host.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) mu)
    (strong : host.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) mu)
    (omegaMem : host.mem omega mu)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode sourceSet sourceRel)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) targetCode targetSet targetRel)
    (targetTransitive : host.TransitiveSet targetSet)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) omega sourceCode targetCode sourceSet targetSet compareGraph)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceSet compareGraph mu criticalImage) :
    ∀ delta, host.mem delta mu → ∃ powerSet beta numbering,
      host.mem powerSet sourceSet ∧ Source_d sourceSet delta powerSet ∧
      host.mem beta mu ∧ host.mem numbering sourceSet ∧
      Fn0_d beta powerSet numbering ∧
      host.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) numbering beta powerSet := by
  have ranked := js_owner_source_power_rank_enumeration_of_power_cut_l ambient
    omegaSpec heightLimit sourceRank source critical.ordinal regular strong omegaMem
  have localOrders := js_cover_critical_local_orders_of_source_rank_l ambient
    heightLimit sourceRank source critical ranked
  have sourceTransitive := v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceRank
  have sourcePower : Sc_power_d sourceSet := by
    intro delta deltaSource
    obtainₛ powerSet, powerSpec := ⟪𝒫(delta)⟫ via (ZFC.models_zf_l ambient)
    have powerSource := v_power_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceRank heightLimit deltaSource powerSpec
    exact ⟨powerSet, powerSource, fun element => ⟨fun elementMem =>
      ⟨sourceTransitive powerSet powerSource element elementMem,
        (powerSpec element).mp elementMem⟩,
      fun member => (powerSpec element).mpr member.2⟩⟩
  have noNewSubsets delta element (deltaMem : host.mem delta mu)
      (_ : host.mem element targetSet) (elementSubset : host.MemberSubset element delta) :
      host.mem element sourceSet := by
    have deltaSource := sourceTransitive mu source.cardinal_mem delta deltaMem
    obtainₛ powerSet, powerSpec := ⟪𝒫(delta)⟫ via (ZFC.models_zf_l ambient)
    exact sourceTransitive powerSet
      (v_power_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceRank heightLimit deltaSource powerSpec) element
      ((powerSpec element).mpr elementSubset)
  exact js_cover_critical_power_enumerations_of_local_orders_l ambient source
    sourceModel target targetTransitive compare critical omegaMem sourcePower
    noNewSubsets localOrders

/-- The final critical-rank bound obtained from the cut producer through the
Round 85 local-order consumer.  No critical rank-size certificate is an
input to this theorem. -/
theoremₛ js_cover_critical_power_bound_of_source_power_cut_l
    {omega mu cover sourceSet sourceRel sourceCode targetCode targetSet targetRel
      compareGraph criticalImage height : host.Domain}
    (omegaSpec : host.IsOmega omega)
    (heightLimit : host.IsLimitOrdinal height)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) height sourceSet)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) omega mu cover sourceSet sourceRel)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode sourceSet sourceRel)
    (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) targetCode targetSet targetRel)
    (targetTransitive : host.TransitiveSet targetSet)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) omega sourceCode targetCode sourceSet targetSet compareGraph)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceSet compareGraph mu criticalImage)
    (regular : host.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) mu)
    (strong : host.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) mu)
    (omegaMem : host.mem omega mu) :
    Sc_regular_d sourceSet mu ∧ Sc_rank_size_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceSet mu := by
  have enumerated := js_cover_critical_power_enumerations_of_source_power_cut_l ambient
    omegaSpec heightLimit sourceRank source regular strong omegaMem sourceModel target
    targetTransitive compare critical
  exact js_cover_critical_power_bound_l ambient omegaSpec heightLimit sourceRank source
    sourceModel target targetTransitive compare critical regular omegaMem enumerated

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
