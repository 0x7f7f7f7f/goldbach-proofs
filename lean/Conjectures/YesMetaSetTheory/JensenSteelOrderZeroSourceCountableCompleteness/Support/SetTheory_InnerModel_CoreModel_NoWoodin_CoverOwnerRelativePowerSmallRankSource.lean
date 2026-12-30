import YesMetaZFC.Model.SetTheory.Source.RankClosure
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverOwnerRelativePowerOrderFromSource

/-! # Source-owned numberings from small relative rank sources

The owner supplies rank enumerations for its actual relative powers.  A nested
comparison source inherits the relative power, the rank layer, and the actual
enumeration graph by relative rank closure.  Source uniformization then
constructs the numbering graph in the nested source.  No ambient powerset,
ambient cardinal representative, or ambient graph-transport step is used.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {host : Structure.{u}} (ambient : host.Models ZFC)

/-- Source-owned small-rank data for every actual relative power below `limit`.
    The rank height and the enumeration length are both below `limit`; the
    enumerated layer and its bijection graph belong to the actual source. -/
noncomputable def Sc_source_power_small_rank_d
    (interpretation : kpair_convention_l.Interpretation host)
    (sourceSet limit : host.Domain) : Prop :=
  ∀ delta, host.mem delta limit →
    ∃ powerSet rankHeight ordinalLength layer enumeration,
      host.mem powerSet sourceSet ∧ Source_d sourceSet delta powerSet ∧
      host.mem rankHeight limit ∧ host.IsOrdinal rankHeight ∧
      host.mem ordinalLength limit ∧ host.IsOrdinal ordinalLength ∧
      host.mem layer sourceSet ∧ Vr_d sourceSet rankHeight layer ∧
      host.mem enumeration sourceSet ∧
      host.IsSetBijectionFromTo interpretation enumeration ordinalLength layer ∧
      host.mem powerSet layer

/-- Inherit the owner's actual rank enumeration through a nested relative rank
    source.  The relative power is unchanged because every owner-member subset
    of `delta` enters the nested source by `Vr_d.subset_mem_l`. -/
theoremₛ js_owner_source_power_rank_enumeration_of_rank_segment_l
    {omega mu cover ownerSet ownerRel sourceSet rankHeight : host.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) omega mu cover ownerSet ownerRel)
    (ownerRanked : Sc_source_power_rank_enumeration_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ownerSet mu)
    (sourceMem : host.mem sourceSet ownerSet)
    (sourceRank : Vr_d ownerSet rankHeight sourceSet)
    (rankHeightLimit : host.IsLimitOrdinal rankHeight)
    (muMem : host.mem mu sourceSet) :
    Sc_source_power_rank_enumeration_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceSet mu := by
  have sourceTransitive := sourceRank.transitive_l owner.transitive sourceMem
  intro delta powerSet deltaMem power
  have deltaSource := sourceTransitive mu muMem delta deltaMem
  have powerOwner : Source_d ownerSet delta powerSet := by
    intro element
    constructor
    · intro elementMem
      obtain_dep ⟨elementSource, elementDelta⟩ := (power element).mp elementMem
      exact ⟨owner.transitive sourceSet sourceMem element elementSource, elementDelta⟩
    · rintro ⟨elementOwner, elementDelta⟩
      exact (power element).mpr
        ⟨sourceRank.subset_mem_l owner.transitive sourceMem
          deltaSource elementOwner elementDelta, elementDelta⟩
  obtain_dep ⟨alpha, gamma, layer, enumeration, _powerOwnerMem, alphaMem,
    alphaOrdinal, gammaMem, gammaOrdinal, layerOwner, layerRank,
    enumerationOwner, numbered, powerInLayer⟩ :=
    ownerRanked delta powerSet deltaMem powerOwner
  have alphaSource := sourceTransitive mu muMem alpha alphaMem
  have gammaSource := sourceTransitive mu muMem gamma gammaMem
  obtain_dep ⟨layerSource, layerSourceRank⟩ :=
    Vr_d.rank_l (ZFC.models_zf_l ambient) owner.transitive sourceMem sourceRank rankHeightLimit
      alphaSource layerOwner layerRank
  have enumerationSource := sourceRank.relation_mem_l owner.transitive sourceMem
    rankHeightLimit gammaSource layerSource enumerationOwner
    (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l ambient)) numbered.1.1).1
  have powerSource := sourceTransitive layer layerSource powerSet powerInLayer
  exact ⟨alpha, gamma, layer, enumeration, powerSource, alphaMem, alphaOrdinal,
    gammaMem, gammaOrdinal, layerSource, layerSourceRank, enumerationSource,
    numbered, powerInLayer⟩

/-- Combine source power closure with the source-owned rank-enumeration
    fragment.  This packages the actual relative power rather than postulating
    a numbering of that power. -/
theoremₛ js_owner_source_power_small_rank_of_power_closure_l
    {omega mu cover sourceSet sourceRel : host.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) omega mu cover sourceSet sourceRel)
    (sourcePower : Sc_power_d sourceSet)
    (ranked : Sc_source_power_rank_enumeration_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceSet mu) :
    Sc_source_power_small_rank_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceSet mu := by
  intro delta deltaMem
  have deltaSource := source.transitive mu source.cardinal_mem delta deltaMem
  obtain_dep ⟨powerSet, powerMem, power⟩ := sourcePower delta deltaSource
  obtain_dep ⟨rankHeight, ordinalLength, layer, enumeration, _powerMem,
    rankHeightMem, rankHeightOrdinal, ordinalLengthMem, ordinalLengthOrdinal,
    layerMem, layerRank, enumerationMem, numbered, powerInLayer⟩ :=
    ranked delta powerSet deltaMem power
  exact ⟨powerSet, rankHeight, ordinalLength, layer, enumeration, powerMem, power,
    rankHeightMem, rankHeightOrdinal, ordinalLengthMem, ordinalLengthOrdinal,
    layerMem, layerRank, enumerationMem, numbered, powerInLayer⟩

/-- A strict relative rank segment of a power-closed owner is power-closed,
    and it inherits the owner's rank enumerations by the preceding theorem.
    Thus the nested comparison source obtains the small-rank data without any
    rank-enumeration premise for the source itself. -/
theoremₛ js_owner_source_power_small_rank_of_rank_segment_l
    {omega mu cover ownerSet ownerRel sourceSet sourceRel rankHeight : host.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) omega mu cover ownerSet ownerRel)
    (ownerPower : Sc_power_d ownerSet)
    (ownerRanked : Sc_source_power_rank_enumeration_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ownerSet mu)
    (sourceMem : host.mem sourceSet ownerSet)
    (sourceRank : Vr_d ownerSet rankHeight sourceSet)
    (rankHeightLimit : host.IsLimitOrdinal rankHeight)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) omega mu cover sourceSet sourceRel)
    (muMem : host.mem mu sourceSet) :
    Sc_source_power_small_rank_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceSet mu := by
  have ranked := js_owner_source_power_rank_enumeration_of_rank_segment_l ambient
    owner ownerRanked sourceMem sourceRank rankHeightLimit muMem
  have sourcePower : Sc_power_d sourceSet :=
    ownerPower.rank_l owner.transitive sourceMem sourceRank rankHeightLimit
  exact js_owner_source_power_small_rank_of_power_closure_l ambient source
    sourcePower ranked

/-- Build the actual lower-power numbering in the source.  The enumeration of
    the containing rank layer is collapsed onto the actual relative power by
    source uniformization, with the empty subset absorbing the complement. -/
theoremₛ js_cover_critical_power_enumerations_of_small_rank_source_l
    {omega mu cover sourceSet sourceRel : host.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) omega mu cover sourceSet sourceRel)
    (smallRank : Sc_source_power_small_rank_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceSet mu) :
    ∀ delta, host.mem delta mu → ∃ powerSet beta numbering,
      host.mem powerSet sourceSet ∧ Source_d sourceSet delta powerSet ∧
      host.mem beta mu ∧ host.mem numbering sourceSet ∧
      Fn0_d beta powerSet numbering ∧
      host.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) numbering beta powerSet := by
  intro delta deltaMem
  obtain_dep ⟨powerSet, rankHeight, beta, layer, enumeration, powerMem, power,
    _rankHeightMem, _rankHeightOrdinal, betaMem, _betaOrdinal, layerMem,
    layerRank, enumerationMem, numbered, powerInLayer⟩ := smallRank delta deltaMem
  have betaSource := source.transitive mu source.cardinal_mem beta betaMem
  obtain_dep ⟨empty, emptySpec, emptyOmega⟩ := source.omega.1.1
  have emptySource := source.transitive omega source.omega_mem empty emptyOmega
  have emptyPower : host.mem empty powerSet :=
    (power empty).mpr ⟨emptySource, fun element elementMem =>
      (emptySpec element elementMem).elim⟩
  obtain_dep ⟨numbering, _returnedPower, _layerPower, numberingMem, number, onto⟩ :=
    js_owner_relative_power_default_enumeration_at_l ambient source layerMem layerRank
      betaSource enumerationMem numbered powerInLayer power emptyPower
  exact ⟨powerSet, beta, numbering, powerMem, power, betaMem, numberingMem,
    fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l ambient)) number, onto⟩

/-- Pass the non-ambient small-rank producer to the existing critical-rank
    consumer.  The ambient rank hypothesis is used only by that final
    rank-size consumer, not by the numbering construction. -/
theoremₛ js_cover_critical_power_bound_of_small_rank_source_l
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
    (smallRank : Sc_source_power_small_rank_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceSet mu) :
    Sc_regular_d sourceSet mu ∧ Sc_rank_size_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceSet mu := by
  have enumerated := js_cover_critical_power_enumerations_of_small_rank_source_l
    ambient source smallRank
  exact js_cover_critical_power_bound_l ambient omegaSpec heightLimit sourceRank
    source sourceModel target targetTransitive compare critical regular omegaMem
    enumerated

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
