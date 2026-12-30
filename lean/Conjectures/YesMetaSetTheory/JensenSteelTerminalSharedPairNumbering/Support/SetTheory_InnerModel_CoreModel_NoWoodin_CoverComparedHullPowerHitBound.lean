import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullRankCardinalBound
import YesMetaZFC.SetTheory.Card.SmallBound
import YesMetaZFC.SetTheory.Card.Properties.Basic

/-! # Ordinal bounds for comparison-hull power hits

The cardinal inequality for the source relative power gives an injection from
the hit indices to the numbering length.  To turn that into an ordinal bound,
the length must be strictly below the cofinality of the enumeration domain.
This file keeps that sufficient cofinality hypothesis explicit.  The rank
layer is an actual `V_d` layer supplied by the caller; in particular, the
relative power is assumed to be a member of the layer, not inferred to be a
member of a layer of its own height.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {host : Structure.{u}} (ambient : host.Models ZFC)

/-- Separate the indices whose strict-rank enumeration value belongs to the
    source relative power.  If the power injects into `length` and `length`
    is below `cf beta`, the hit set has a strict ordinal bound below `beta`.
    The same construction gives the upper injection consumed by the existing
    strict-rank Cantor--Bernstein numbering theorem. -/
theoremₛ js_cover_compared_hull_power_hits_bounded_of_cofinality_l
    {ω μ cover sourceSet sourceRel height rankIndex layer length power
      beta enumeration cf : host.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω μ cover sourceSet sourceRel)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) height sourceSet)
    (rankIndexMem : host.mem rankIndex height)
    (layerRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) rankIndex layer)
    (powerInLayer : host.mem power layer)
    (betaMem : host.mem beta sourceSet)
    (enumerationMem : host.mem enumeration sourceSet)
    (numbered : host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) enumeration beta layer)
    (powerLength : host.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) power length)
    (cofinality : host.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) cf beta)
    (lengthCf : host.mem length cf) :
    ∃ hits bound, host.mem hits sourceSet ∧
      (∀ index, host.mem index hits ↔ host.mem index beta ∧
        ∃ value, host.mem value power ∧ Rd_entry_d index value enumeration) ∧
      host.IsOrdinal bound ∧ host.mem bound beta ∧ host.MemberSubset hits bound ∧
      (∀ other, (∀ index, host.mem index other ↔ host.mem index beta ∧
        ∃ value, host.mem value power ∧ Rd_entry_d index value enumeration) →
        ∃ upperGraph, host.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) upperGraph other length) := by
  have layerMem := ZF.v_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) layerRank sourceRank rankIndexMem
  have powerMem := source.transitive layer layerMem power powerInLayer
  obtain_dep ⟨_, model⟩ := source.code
  let φ : UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 2) (rd_entry0_m (.bound 1) .newest (.bound 2)) }
  let ρ : Env host 2 := ⟨Fin.cases enumeration (fun _ => power), fun _ => power⟩
  have readHits index : φ.denote ρ index ↔
      ∃ value, host.mem value power ∧ Rd_entry_d index value enumeration := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, rd_entry0_sat_l (ZFC.models_zf_l ambient).1] <;> rfl
  obtain_dep ⟨hits, hitsMem, separated⟩ := sc_separate_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient)
    source.omega source.transitive model source.theory φ
    (by
      simp only [schema_read, φ]
      exact .existsMem _ (rd_entry0_delta_l ..))
    ρ (Fin.cases enumerationMem (fun _ => powerMem)) betaMem
  have hitSpec index : host.mem index hits ↔ host.mem index beta ∧
      ∃ value, host.mem value power ∧ Rd_entry_d index value enumeration :=
    (separated index).trans (and_congr_right fun _ => readHits index)
  let ψ : BinarySchema 1 := { code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2) }
  let η : Env host 1 := ⟨fun _ => enumeration, fun _ => enumeration⟩
  have readValue index value : ψ.denote η index value ↔ Rd_entry_d index value enumeration :=
    readₛ rd_entry0_sat_l (ZFC.models_zf_l ambient).1 ..
  have totalHit : ∀ index, host.mem index hits →
      ∃ value, host.mem value power ∧ ψ.denote η index value := by
    intro index indexMem
    obtain_dep ⟨value, valueMem, edge⟩ := ((hitSpec index).mp indexMem).2
    exact ⟨value, valueMem, (readValue index value).mpr edge⟩
  obtain_dep ⟨hitValueGraph, _, hitValueFn, selectedHit⟩ := sc_uniform_source_l (ZFC.models_zf_l ambient)
    source.omega source.transitive model source.theory ψ
    (by
      simp only [schema_read, ψ]
      exact rd_entry0_delta_l ..)
    η (fun _ => enumerationMem) hitsMem powerMem totalHit
  have hitValueInj : host.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) hitValueGraph hits power := by
    refine ⟨fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ambient)) hitValueFn, ?_⟩
    intro index other value indexEdge otherEdge
    exact numbered.1.2 index other value
      ((readValue index value).mp (selectedHit index value indexEdge))
      ((readValue other value).mp (selectedHit other value otherEdge))
  obtain_dep ⟨powerLengthGraph, powerLengthInj⟩ := powerLength
  obtain_dep ⟨upperGraph, upperInj⟩ :=
    ZF.exists_compositionInjection (ZFC.models_zf_l ambient) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) hitValueInj powerLengthInj
  have hitsSubset : host.MemberSubset hits beta :=
    fun index indexMem => ((hitSpec index).mp indexMem).1
  have bounded : host.IsBoundedSubsetOfOrdinal hits beta :=
    ZF.small_subset_bounded_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) cofinality hitsSubset lengthCf ⟨upperGraph, upperInj⟩
  obtain_dep ⟨bound, boundMem, boundHits⟩ := bounded.exists_bound
  obtain ⟨_, sequenceSpec⟩ := cofinality.hasCofinalSequence
  have betaLimit := sequenceSpec.isLimitOrdinal
  obtain_dep ⟨strictBound, strictBoundMem, boundStrict⟩ := betaLimit.2.2 bound boundMem
  have hitsBelow : host.MemberSubset hits strictBound := by
    intro index indexMem
    rcases boundHits index indexMem with same | indexBound
    · exact same.symm ▸ boundStrict
    · exact (betaLimit.1.mem strictBoundMem).transitive bound boundStrict index indexBound
  have strictBoundOrdinal : host.IsOrdinal strictBound := betaLimit.1.mem strictBoundMem
  refine ⟨hits, strictBound, hitsMem, hitSpec, strictBoundOrdinal, strictBoundMem, hitsBelow, ?_⟩
  intro other otherSpec
  have same : other = hits := (ZFC.models_zf_l ambient).1.eq_of_same_members other hits fun index =>
    (otherSpec index).trans (hitSpec index).symm
  subst other
  exact ⟨upperGraph, upperInj⟩

/-- Regular enumeration domains are a useful special case: the required
    cofinality inequality is just `length < beta`. -/
theoremₛ js_cover_compared_hull_power_hits_bounded_of_regular_l
    {ω μ cover sourceSet sourceRel height rankIndex layer length power
      beta enumeration : host.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω μ cover sourceSet sourceRel)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) height sourceSet)
    (rankIndexMem : host.mem rankIndex height)
    (layerRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) rankIndex layer)
    (powerInLayer : host.mem power layer)
    (betaMem : host.mem beta sourceSet)
    (enumerationMem : host.mem enumeration sourceSet)
    (numbered : host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) enumeration beta layer)
    (powerLength : host.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) power length)
    (betaRegular : host.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) beta)
    (lengthBeta : host.mem length beta) :
    ∃ hits bound, host.mem hits sourceSet ∧
      (∀ index, host.mem index hits ↔ host.mem index beta ∧
        ∃ value, host.mem value power ∧ Rd_entry_d index value enumeration) ∧
      host.IsOrdinal bound ∧ host.mem bound beta ∧ host.MemberSubset hits bound ∧
      (∀ other, (∀ index, host.mem index other ↔ host.mem index beta ∧
        ∃ value, host.mem value power ∧ Rd_entry_d index value enumeration) →
        ∃ upperGraph, host.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) upperGraph other length) :=
  js_cover_compared_hull_power_hits_bounded_of_cofinality_l ambient source
    sourceRank rankIndexMem layerRank powerInLayer betaMem enumerationMem numbered
    powerLength betaRegular lengthBeta

/-- Regular-domain consumer of the preceding hit-bound producer. -/
theoremₛ js_cover_compared_hull_numbering_of_regular_power_hit_bound_l
    {ω μ cover sourceSet sourceRel height rankIndex layer length power
      beta enumeration lowerGraph : host.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω μ cover sourceSet sourceRel)
    (heightLimit : host.IsLimitOrdinal height)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) height sourceSet)
    (rankIndexMem : host.mem rankIndex height)
    (layerRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) rankIndex layer)
    (lengthMem : host.mem length sourceSet)
    (powerInLayer : host.mem power layer)
    (betaMem : host.mem beta sourceSet)
    (enumerationMem : host.mem enumeration sourceSet)
    (numbered : host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) enumeration beta layer)
    (powerLength : host.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) power length)
    (betaRegular : host.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) beta)
    (lengthBeta : host.mem length beta)
    (lower : host.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) lowerGraph length power) :
    ∃ numbering, host.mem numbering sourceSet ∧
      host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) numbering length power := by
  obtain_dep ⟨hits, bound, hitsMem, hitSpec, boundOrdinal, boundMem, hitsBelow, upper⟩ :=
    js_cover_compared_hull_power_hits_bounded_of_regular_l ambient source
      sourceRank rankIndexMem layerRank powerInLayer betaMem enumerationMem numbered
      powerLength betaRegular lengthBeta
  exact js_cover_compared_hull_numbering_of_strict_source_rank_l ambient source
    heightLimit sourceRank rankIndexMem layerRank lengthMem powerInLayer betaMem
    enumerationMem numbered upper lower

/-- Feed the bounded-hit upper injection to the actual strict-rank numbering
    theorem in `CoverComparedHullRankCardinalBound`. -/
theoremₛ js_cover_compared_hull_numbering_of_power_hit_bound_l
    {ω μ cover sourceSet sourceRel height rankIndex layer length power
      beta enumeration cf lowerGraph : host.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω μ cover sourceSet sourceRel)
    (heightLimit : host.IsLimitOrdinal height)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) height sourceSet)
    (rankIndexMem : host.mem rankIndex height)
    (layerRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) rankIndex layer)
    (lengthMem : host.mem length sourceSet)
    (powerInLayer : host.mem power layer)
    (betaMem : host.mem beta sourceSet)
    (enumerationMem : host.mem enumeration sourceSet)
    (numbered : host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) enumeration beta layer)
    (powerLength : host.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) power length)
    (cofinality : host.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) cf beta)
    (lengthCf : host.mem length cf)
    (lower : host.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) lowerGraph length power) :
    ∃ numbering, host.mem numbering sourceSet ∧
      host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) numbering length power := by
  obtain_dep ⟨hits, bound, hitsMem, hitSpec, boundOrdinal, boundMem, hitsBelow, upper⟩ :=
    js_cover_compared_hull_power_hits_bounded_of_cofinality_l ambient source
      sourceRank rankIndexMem layerRank powerInLayer betaMem enumerationMem numbered
      powerLength cofinality lengthCf
  exact js_cover_compared_hull_numbering_of_strict_source_rank_l ambient source
    heightLimit sourceRank rankIndexMem layerRank lengthMem powerInLayer betaMem
    enumerationMem numbered upper lower

/-- The final comparison-hull collapse consumer.  Its only additional
    cardinal/cofinality input is the precise sufficient inequality
    `|power| <= length < cf beta`; no boundedness is inferred from a global
    cardinal inequality at a singular enumeration length. -/
theoremₛ js_cover_compared_hull_source_numbering_to_collapse_of_power_hit_bound_l
    {ω μ cover sourceSet sourceRel sourceCode hullCode hullSet rel length power
      collapsed graph base' length' power' height rankIndex layer beta enumeration
      cf lowerGraph : host.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω μ cover sourceSet sourceRel)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode sourceSet sourceRel)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode hullCode sourceSet sourceRel hullSet rel)
    (elementary : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω sourceCode hullCode)
    (sourcePower : FilterZF.Source_d sourceSet μ power)
    (iso : Wc_iso_d hullSet rel collapsed graph)
    (hullMem : host.mem hullSet sourceSet) (relMem : host.mem rel sourceSet)
    (hb : Rd_entry_d μ base' graph) (hl : Rd_entry_d length length' graph)
    (hp : Rd_entry_d power power' graph)
    (heightLimit : host.IsLimitOrdinal height)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) height sourceSet)
    (rankIndexMem : host.mem rankIndex height)
    (layerRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) rankIndex layer)
    (powerInLayer : host.mem power layer)
    (betaMem : host.mem beta sourceSet)
    (enumerationMem : host.mem enumeration sourceSet)
    (numbered : host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) enumeration beta layer)
    (powerLength : host.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) power length)
    (cofinality : host.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) cf beta)
    (lengthCf : host.mem length cf)
    (lower : host.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) lowerGraph length power)
    (ordinalClosure : host.MemberSubset length hullSet)
    (graphMem : host.mem graph sourceSet)
    (length'Mem : host.mem length' sourceSet) (power'Mem : host.mem power' sourceSet) :
    ∃ transported, host.mem transported sourceSet ∧
      host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) transported length' power' ∧
      FilterZF.Source_d collapsed base' power' := by
  obtain_dep ⟨hits, bound, hitsMem, hitSpec, boundOrdinal, boundMem, hitsBelow, upper⟩ :=
    js_cover_compared_hull_power_hits_bounded_of_cofinality_l ambient source
      sourceRank rankIndexMem layerRank powerInLayer betaMem enumerationMem numbered
      powerLength cofinality lengthCf
  exact js_cover_compared_hull_source_numbering_to_collapse_of_strict_source_rank_l
    ambient source sourceModel sub elementary sourcePower iso hullMem relMem hb hl hp
    heightLimit sourceRank rankIndexMem layerRank powerInLayer betaMem enumerationMem
    numbered upper lower ordinalClosure graphMem length'Mem power'Mem

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
