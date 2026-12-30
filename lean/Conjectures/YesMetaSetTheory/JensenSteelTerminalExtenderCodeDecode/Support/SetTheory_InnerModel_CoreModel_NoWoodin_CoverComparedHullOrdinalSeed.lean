import Conjectures.YesMetaSetTheory.JensenSteelTerminalExtenderCodeDecode.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullRankCardinalBound
import Conjectures.YesMetaSetTheory.JensenSteelComparisonExtenderOverlap.CoverComparisonHull

/-! # Ordinal seeds in the genuine comparison hull

The seed is a set of points.  Once every ordinal below the cut is one of those
points, the hull contains the whole cut and hence every smaller ordinal.  A
source Skolem value computed from a finite seed tuple enters the same hull by
the original finitary closure rule.  The strict-rank collapse theorem is the
consumer of the resulting ordinal-closure premise.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {host : Structure.{u}} (ambient : host.Models ZFC)

/-- Every point of the seeded ordinal cut belongs to the actual hull.  This
    uses membership of each point in the seed, not membership of the cut as a
    single seed element. -/
theoremₛ js_cover_compared_hull_ordinal_cut_subset_l
    {ω X T K seed hullSet cut : host.Domain}
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω X T K seed hullSet)
    (seedCut : host.MemberSubset cut seed) :
    host.MemberSubset cut hullSet := by
  intro ordinal ordinalCut
  exact hull.1 ordinal (seedCut ordinal ordinalCut)

/-- An ordinal below the seeded cut has all its points in the hull. -/
theoremₛ js_cover_compared_hull_ordinal_length_subset_l
    {ω X T K seed hullSet cut length : host.Domain}
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω X T K seed hullSet)
    (cutOrdinal : host.IsOrdinal cut)
    (seedCut : host.MemberSubset cut seed)
    (lengthCut : host.mem length cut) :
    host.MemberSubset length hullSet := by
  have cutHull := js_cover_compared_hull_ordinal_cut_subset_l ambient hull seedCut
  intro ordinal ordinalLength
  exact cutHull ordinal (cutOrdinal.transitive length lengthCut ordinal ordinalLength)

/-- A value of the source Skolem graph on a finite seed tuple enters the
    genuine hull by the same finitary closure rule that constructed it. -/
theoremₛ js_cover_compared_hull_seed_value_mem_l
    {ω X T K seed hullSet node : host.Domain}
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω X T K seed hullSet)
    (rule : ∃ n s t p, host.mem n ω ∧
      host.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) s n seed ∧ host.mem t T ∧
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))).Codes p t s ∧ host.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) p node K) :
    host.mem node hullSet := by
  obtain_dep ⟨n, s, t, p, hn, hs, ht, hcode, hnode⟩ := rule
  exact hull.2.2.1 node (fc_value_mono_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) hull.1
    ⟨n, s, t, p, hn, hs, ht, hcode, hnode⟩)

/-- Discharge the ordinal-closure premise of the strict-rank comparison-hull
    collapse from an actual ordinal-seeded hull.  The fixed enumeration length
    lies in the cut of ordinals fixed by the comparison. The power node
    enters the same hull as a seed point or through the source Skolem rule. -/
theoremₛ js_cover_compared_hull_source_numbering_to_collapse_of_ordinal_seed_l
    {ω μ cover sourceSet sourceRel sourceCode hullCode hullSet rel length power
      collapsed graph base' length' power' height rankIndex layer beta enumeration
      lowerGraph T K seed cut common comparison : host.Domain}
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
    (upper : ∀ hits, (∀ index, host.mem index hits ↔ host.mem index beta ∧
        ∃ value, host.mem value power ∧ Rd_entry_d index value enumeration) →
      ∃ upperGraph, host.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) upperGraph hits length)
    (lower : host.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) lowerGraph length power)
    (hull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω sourceSet T K seed hullSet)
    (cutOrdinal : host.IsOrdinal cut)
    (readSeed : ∀ x, host.mem x seed ↔ ∃ y,
      (host.mem y common ∨ host.mem y cut) ∧ host.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) x y comparison)
    (fixed : ∀ x, host.mem x cut → host.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) x x comparison)
    (lengthCut : host.mem length cut)
    (powerSeedOrRule : host.mem power seed ∨ ∃ n s t p, host.mem n ω ∧
      host.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) s n seed ∧ host.mem t T ∧
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))).Codes p t s ∧ host.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) p power K)
    (graphMem : host.mem graph sourceSet)
    (length'Mem : host.mem length' sourceSet) (power'Mem : host.mem power' sourceSet) :
    ∃ transported, host.mem transported sourceSet ∧
      host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) transported length' power' ∧
      FilterZF.Source_d collapsed base' power' ∧
      host.mem length hullSet ∧ host.mem power hullSet ∧
      host.MemberSubset length hullSet := by
  have seedCut : host.MemberSubset cut seed := fun x hx =>
    (readSeed x).mpr ⟨x, Or.inr hx, fixed x hx⟩
  have ordinalClosure :=
    js_cover_compared_hull_ordinal_length_subset_l ambient hull cutOrdinal seedCut lengthCut
  have lengthHull : host.mem length hullSet := hull.1 length (seedCut length lengthCut)
  have powerHull : host.mem power hullSet := by
    rcases powerSeedOrRule with powerSeed | powerValue
    · exact hull.1 power powerSeed
    · exact js_cover_compared_hull_seed_value_mem_l ambient hull powerValue
  obtain_dep ⟨transported, transportedMem, transportedBij, transportedPower⟩ :=
    js_cover_compared_hull_source_numbering_to_collapse_of_strict_source_rank_l
      ambient source sourceModel sub elementary sourcePower iso hullMem relMem hb hl hp
      heightLimit sourceRank rankIndexMem layerRank powerInLayer betaMem enumerationMem
      numbered upper lower ordinalClosure graphMem length'Mem power'Mem
  exact ⟨transported, transportedMem, transportedBij, transportedPower,
    lengthHull, powerHull, ordinalClosure⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
