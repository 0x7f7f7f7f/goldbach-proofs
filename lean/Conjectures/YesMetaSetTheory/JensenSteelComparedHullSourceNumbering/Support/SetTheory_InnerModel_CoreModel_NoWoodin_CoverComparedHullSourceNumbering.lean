import Conjectures.YesMetaSetTheory.JensenSteelComparedHullSourceNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullRelativePower
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullSourceNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverOwnerRelativePowerSmallRankSource

import YesMetaZFC.SetTheory.Card.CantorBernstein

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {host : Structure.{u}} (ambient : host.Models ZFC)

private theoremₛ compared_hull_source_rank_bijection_graph_mem_l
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

theoremₛ js_cover_compared_hull_numbering_of_source_rank_l
    {ω μ limit cover sourceSet sourceRel length power height
      beta layer enumeration lengthBetaGraph lowerGraph : host.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω μ cover sourceSet sourceRel)
    (limitMem : host.mem limit sourceSet)
    (heightLimit : host.IsLimitOrdinal height)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) height sourceSet)
    (lengthMem : host.mem length sourceSet)
    (powerMem : host.mem power sourceSet)
    (powerSpec : FilterZF.Source_d sourceSet μ power)
    (betaMem : host.mem beta limit)
    (layerMem : host.mem layer sourceSet)
    (layerRank : Vr_d sourceSet height layer)
    (enumerationMem : host.mem enumeration sourceSet)
    (numbered : host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) enumeration beta layer)
    (powerInLayer : host.mem power layer)
    (lengthBeta : host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) lengthBetaGraph length beta)
    (lower : host.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) lowerGraph length power) :
    ∃ numbering, host.mem numbering sourceSet ∧
      host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) numbering length power := by
  have betaSource := source.transitive limit limitMem beta betaMem
  obtain_dep ⟨empty, emptySpec, emptyOmega⟩ := source.omega.1.1
  have emptySource := source.transitive ω source.omega_mem empty emptyOmega
  have emptyPower : host.mem empty power :=
    (powerSpec empty).mpr ⟨emptySource, fun element elementMem =>
      (emptySpec element elementMem).elim⟩
  obtain_dep ⟨scan, _returnedPower, _layerPower, _scanMem, scanNumber, scanOnto⟩ :=
    js_owner_relative_power_default_enumeration_at_l ambient source layerMem layerRank
      betaSource enumerationMem numbered powerInLayer powerSpec emptyPower
  obtain ⟨_, scanPreimageInjection⟩ :=
    ZFC.surjection_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ambient scanNumber scanOnto
  obtain ⟨_, lengthPreimageInjection⟩ :=
    ZFC.surjection_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ambient lengthBeta.1.1 lengthBeta.2
  obtain_dep ⟨_, powerToLength⟩ :=
    ZF.exists_compositionInjection (ZFC.models_zf_l ambient) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) scanPreimageInjection lengthPreimageInjection
  obtain_dep ⟨numbering, numberingSpec⟩ :=
    ZF.equinumerous_of_injections (ZFC.models_zf_l ambient) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) lower powerToLength
  exact ⟨numbering, compared_hull_source_rank_bijection_graph_mem_l ambient
    heightLimit sourceRank lengthMem powerMem numberingSpec, numberingSpec⟩

theoremₛ js_cover_compared_hull_source_numbering_to_collapse_l
    {ω μ limit cover sourceSet sourceRel sourceCode hullCode hullSet rel
      base length power collapsed graph base' length' power' height
      beta layer enumeration lengthBetaGraph lowerGraph : host.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω μ cover sourceSet sourceRel)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode sourceSet sourceRel)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode hullCode sourceSet sourceRel hullSet rel)
    (elementary : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω sourceCode hullCode)
    (sourcePower : FilterZF.Source_d sourceSet μ power)
    (iso : Wc_iso_d hullSet rel collapsed graph)
    (hullMem : host.mem hullSet sourceSet) (relMem : host.mem rel sourceSet)
    (lengthMem : host.mem length sourceSet)
    (hb : Rd_entry_d base base' graph) (hl : Rd_entry_d length length' graph)
    (hp : Rd_entry_d power power' graph) (baseEq : base = μ)
    (limitMem : host.mem limit sourceSet)
    (heightLimit : host.IsLimitOrdinal height)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) height sourceSet)
    (powerMem : host.mem power sourceSet)
    (betaMem : host.mem beta limit)
    (layerMem : host.mem layer sourceSet) (layerRank : Vr_d sourceSet height layer)
    (enumerationMem : host.mem enumeration sourceSet)
    (numbered : host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) enumeration beta layer)
    (powerInLayer : host.mem power layer)
    (lengthBeta : host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) lengthBetaGraph length beta)
    (lower : host.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) lowerGraph length power)
    (indexSpec : ∀ input,
      (host.mem input hullSet ∧ Rd_entry_d input length rel) ↔ host.mem input length)
    (valueSpec : ∀ output,
      (host.mem output hullSet ∧ Rd_entry_d output power rel) ↔ host.mem output power)
    (graphMem : host.mem graph sourceSet)
    (length'Mem : host.mem length' sourceSet) (power'Mem : host.mem power' sourceSet) :
    ∃ transported, host.mem transported sourceSet ∧
      host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) transported length' power' ∧
      FilterZF.Source_d collapsed base' power' := by
  obtain_dep ⟨numbering, numberingMem, numberingBij⟩ :=
    js_cover_compared_hull_numbering_of_source_rank_l ambient source limitMem
      heightLimit sourceRank lengthMem powerMem sourcePower betaMem
      layerMem layerRank enumerationMem numbered powerInLayer lengthBeta lower
  have hullNumber : Sc_coded_hull_power_numbering_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) hullSet rel length power numbering := by
    refine ⟨⟨length, power, numberingBij⟩, ?_, ?_, ?_⟩
    · intro input output edge
      have inputMem := ((fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l ambient)) numberingBij.1.1).bound_l edge).1
      have outputMem := ((fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l ambient)) numberingBij.1.1).bound_l edge).2
      exact ⟨((indexSpec input).mpr inputMem).1, ((indexSpec input).mpr inputMem).2,
        ((valueSpec output).mpr outputMem).1, ((valueSpec output).mpr outputMem).2⟩
    · intro input inputHull inputLength
      have inputMem := (indexSpec input).mp ⟨inputHull, inputLength⟩
      obtain_dep ⟨output, outputMem, edge⟩ := numberingBij.1.1.2.2 input inputMem
      exact ⟨output, ((valueSpec output).mpr outputMem).1,
        ((valueSpec output).mpr outputMem).2, edge⟩
    · intro output outputHull outputPower
      have outputMem := (valueSpec output).mp ⟨outputHull, outputPower⟩
      obtain_dep ⟨input, inputMem, edge⟩ := numberingBij.2 output outputMem
      exact ⟨input, ((indexSpec input).mpr inputMem).1,
        ((indexSpec input).mpr inputMem).2, edge⟩
  exact js_cover_owner_power_numbering_to_collapse_of_compared_hull_l ambient
    source sourceModel sub elementary powerMem sourcePower iso hullMem relMem lengthMem
    hb hl hp baseEq numberingMem hullNumber graphMem length'Mem power'Mem

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
