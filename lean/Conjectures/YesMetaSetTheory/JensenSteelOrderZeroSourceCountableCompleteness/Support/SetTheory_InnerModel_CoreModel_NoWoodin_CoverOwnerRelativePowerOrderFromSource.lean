import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverOwnerCriticalRankFromLocalChoice

/-! # Source-owned local orders for actual relative powers

The fragment below asks only for a source-owned canonical rank enumeration
containing the actual source relative power.  The producer scans that rank by
the existing source-uniformization construction, bounds the cardinal
representative of the relative power, and transfers the resulting bijection
graph by the existing rank-closure lemmas.  It never replaces `Source_d` by
the ambient powerset and never assumes a numbering of the relative power.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {host : Structure.{u}} (ambient : host.Models ZFC)

/-- A source fragment for local orders.  For each actual source relative power
    it supplies a source-owned rank containing that power and a source-owned
    ordinal enumeration of the rank.  No enumeration of the power itself is a
    field of this fragment. -/
noncomputable def Sc_source_power_rank_enumeration_d
    (interpretation : kpair_convention_l.Interpretation host)
    (sourceSet limit : host.Domain) : Prop :=
  ∀ delta powerSet, host.mem delta limit → Source_d sourceSet delta powerSet →
    ∃ alpha gamma layer enumeration,
      host.mem powerSet sourceSet ∧
      host.mem alpha limit ∧ host.IsOrdinal alpha ∧
      host.mem gamma limit ∧ host.IsOrdinal gamma ∧
      host.mem layer sourceSet ∧ Vr_d sourceSet alpha layer ∧
      host.mem enumeration sourceSet ∧
      host.IsSetBijectionFromTo interpretation enumeration gamma layer ∧
      host.mem powerSet layer

/-- Rank closure retains a bijection graph whose domain and range are already
    in the actual rank model. -/
private theoremₛ source_rank_bijection_graph_mem_l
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

/-- Turn the source rank-enumeration fragment into the actual local ordinal
    bijection of a source relative power.  The scanned surjection bounds the
    ambient cardinal representative; rank closure then puts its graph in the
    source. -/
theoremₛ js_owner_relative_power_local_bijection_of_source_rank_l
    {omega mu cover sourceSet sourceRel delta powerSet height : host.Domain}
    (heightLimit : host.IsLimitOrdinal height)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) height sourceSet)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) omega mu cover sourceSet sourceRel)
    (muOrdinal : host.IsOrdinal mu)
    (deltaMem : host.mem delta mu)
    (power : Source_d sourceSet delta powerSet)
    (ranked : Sc_source_power_rank_enumeration_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceSet mu) :
    ∃ gamma numbering, host.IsOrdinal gamma ∧ host.mem gamma sourceSet ∧
      host.mem numbering sourceSet ∧
      host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) numbering gamma powerSet := by
  obtain_dep ⟨_alpha, gamma, layer, enumeration, powerMem, _alphaMem, _alphaOrdinal,
    gammaMem, gammaOrdinal, layerMem, layerRank, enumerationMem, numbered,
    powerInLayer⟩ := ranked delta powerSet deltaMem power
  have gammaSource : host.mem gamma sourceSet :=
    source.transitive mu source.cardinal_mem gamma gammaMem
  obtain_dep ⟨empty, emptySpec, emptyOmega⟩ := source.omega.1.1
  have emptySource := source.transitive omega source.omega_mem empty emptyOmega
  have emptyPower : host.mem empty powerSet :=
    (power empty).mpr ⟨emptySource, fun element elementMem =>
      (emptySpec element elementMem).elim⟩
  obtain_dep ⟨scan, _, _, _scanMem, scanNumber, scanOnto⟩ :=
    js_owner_relative_power_default_enumeration_at_l ambient source layerMem layerRank
      gammaSource enumerationMem numbered powerInLayer power emptyPower
  obtain ⟨preimage, preimageInjection⟩ :=
    ZFC.surjection_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ambient scanNumber scanOnto
  obtain_dep ⟨cardinal, cardinalSpec, numbering, numberingSpec⟩ :=
    ZFC.cardinal_rep_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ambient powerSet
  have cardinalOrdinal := cardinalSpec.1
  have cardinalToGamma :=
    ZF.exists_compositionInjection (ZFC.models_zf_l ambient) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) numberingSpec.1 preimageInjection
  have cardinalMem : host.mem cardinal mu := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l ambient)) cardinalOrdinal gammaOrdinal with same | below | above
    · subst cardinal
      exact gammaMem
    · exact muOrdinal.transitive gamma gammaMem cardinal below
    · exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) cardinalSpec above cardinalToGamma).elim
  have cardinalSource := source.transitive mu source.cardinal_mem cardinal cardinalMem
  have numberingSource := source_rank_bijection_graph_mem_l ambient heightLimit sourceRank
    cardinalSource powerMem numberingSpec
  exact ⟨cardinal, numbering, cardinalOrdinal, cardinalSource, numberingSource,
    numberingSpec⟩

/-- The precise `localOrders` input required by
    `js_cover_critical_power_enumerations_of_local_orders_l`, produced from the
    weaker source rank-enumeration fragment. -/
theoremₛ js_cover_critical_local_orders_of_source_rank_l
    {omega mu cover sourceSet sourceRel compareGraph criticalImage height : host.Domain}
    (heightLimit : host.IsLimitOrdinal height)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) height sourceSet)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) omega mu cover sourceSet sourceRel)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceSet compareGraph mu criticalImage)
    (ranked : Sc_source_power_rank_enumeration_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceSet mu) :
    ∀ delta powerSet, host.mem delta mu → Source_d sourceSet delta powerSet →
      ∃ gamma numbering, host.IsOrdinal gamma ∧ host.mem gamma sourceSet ∧
        host.mem numbering sourceSet ∧
        host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) numbering gamma powerSet := by
  intro delta powerSet deltaMem power
  exact js_owner_relative_power_local_bijection_of_source_rank_l ambient heightLimit
    sourceRank source critical.ordinal deltaMem power ranked

/-- Feed the source-produced local orders to the existing critical-rank
    consumer.  The ambient powerset is used only to establish the pre-existing
    source power-closure facts; every enumerated object remains the actual
    `Source_d` relative power. -/
theoremₛ js_cover_critical_power_bound_of_source_rank_l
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
    (omegaMem : host.mem omega mu)
    (ranked : Sc_source_power_rank_enumeration_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceSet mu) :
    Sc_regular_d sourceSet mu ∧ Sc_rank_size_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceSet mu := by
  obtain_dep ⟨empty, _, emptyOmega⟩ := omegaSpec.1.1
  have emptyMu := critical.ordinal.transitive omega omegaMem empty emptyOmega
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
  have localOrders := js_cover_critical_local_orders_of_source_rank_l ambient heightLimit
    sourceRank source critical ranked
  have enumerated := js_cover_critical_power_enumerations_of_local_orders_l ambient source
    sourceModel target targetTransitive compare critical emptyMu sourcePower noNewSubsets
    localOrders
  exact js_cover_critical_power_bound_l ambient omegaSpec heightLimit sourceRank source
    sourceModel target targetTransitive compare critical regular omegaMem enumerated

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
