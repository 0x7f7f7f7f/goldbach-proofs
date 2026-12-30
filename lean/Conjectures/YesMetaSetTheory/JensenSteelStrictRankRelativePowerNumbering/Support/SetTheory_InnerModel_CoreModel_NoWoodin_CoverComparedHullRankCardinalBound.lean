import YesMetaZFC.Model.SetTheory.Internal.SmallSkolemSyntax
import YesMetaZFC.Model.SetTheory.Source.Cantor
import YesMetaZFC.Model.SetTheory.Source.Elementary
import YesMetaZFC.SetTheory.CumulativeClosure
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparedHullRelativePower

/-! # Closure of the comparison hull under the source numbering

Separate the indices where the enumeration of a strict rank layer hits the
source relative power. A bound on those indices gives the source numbering.
Reflect the source bijection into the literal elementary substructure. When
every index belongs to that hull, uniqueness of the reflected graph values
puts every member of the source relative power in the hull.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {host : Structure.{u}} (ambient : host.Models ZFC)

private theoremₛ compared_hull_rank_function_graph_mem_l
    {height sourceSet domain range graph : host.Domain}
    (heightLimit : host.IsLimitOrdinal height) (sourceRank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) height sourceSet)
    (domainMem : host.mem domain sourceSet) (rangeMem : host.mem range sourceSet)
    (functionSpec : host.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) graph domain range) :
    host.mem graph sourceSet := by
  obtain_dep ⟨bound, boundMem, domainBelow, rangeBelow⟩ :=
    v_joint_bound_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceRank domainMem rangeMem
  apply v_relation_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceRank heightLimit boundMem
  intro pair pairMem
  obtain_dep ⟨input, inputMem, output, outputMem, pairCode⟩ :=
    (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l ambient)) functionSpec).1 pair pairMem
  exact ⟨input, domainBelow input inputMem, output, rangeBelow output outputMem, pairCode⟩

/-- Use the actual rank enumeration to select the unique index of every
    value in the fixed relative power. The bound concerns these hit indices. -/
theoremₛ js_cover_compared_hull_numbering_of_strict_source_rank_l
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
    (upper : ∀ hits, (∀ index, host.mem index hits ↔ host.mem index beta ∧
        ∃ value, host.mem value power ∧ Rd_entry_d index value enumeration) →
      ∃ upperGraph, host.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) upperGraph hits length)
    (lower : host.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) lowerGraph length power) :
    ∃ numbering, host.mem numbering sourceSet ∧
      host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) numbering length power := by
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
  let ψ : BinarySchema 1 := { code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2) }
  let η : Env host 1 := ⟨fun _ => enumeration, fun _ => enumeration⟩
  have readSection value index : ψ.denote η value index ↔ Rd_entry_d index value enumeration :=
    readₛ rd_entry0_sat_l (ZFC.models_zf_l ambient).1 ..
  have total : ∀ value, host.mem value power →
      ∃ index, host.mem index hits ∧ ψ.denote η value index := by
    intro value valueMem
    have valueLayer := v_transitive_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) layerRank power powerInLayer value valueMem
    obtain_dep ⟨index, indexBeta, edge⟩ := numbered.2 value valueLayer
    exact ⟨index, (hitSpec index).mpr ⟨indexBeta, value, valueMem, edge⟩,
      (readSection value index).mpr edge⟩
  obtain_dep ⟨sectionGraph, _, sectionFn, selected⟩ := sc_uniform_source_l (ZFC.models_zf_l ambient)
    source.omega source.transitive model source.theory ψ
    (by
      simp only [schema_read, ψ]
      exact rd_entry0_delta_l ..)
    η (fun _ => enumerationMem) powerMem hitsMem total
  have sectionInj : host.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sectionGraph power hits := by
    refine ⟨fn0_function_l (ZF.modelsKP (ZFC.models_zf_l ambient)) sectionFn, ?_⟩
    intro value other index valueEdge otherEdge
    exact numbered.1.1.1.2 index value other
      ((readSection value index).mp (selected value index valueEdge))
      ((readSection other index).mp (selected other index otherEdge))
  obtain_dep ⟨_, hitBound⟩ := upper hits hitSpec
  obtain_dep ⟨reverse, reverseInj⟩ := ZF.exists_compositionInjection (ZFC.models_zf_l ambient) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sectionInj hitBound
  have lowerMem := compared_hull_rank_function_graph_mem_l ambient
    heightLimit sourceRank lengthMem powerMem lower.1
  have reverseMem := compared_hull_rank_function_graph_mem_l ambient
    heightLimit sourceRank powerMem lengthMem reverseInj.1
  exact sc_cantor_bernstein_l (ZFC.models_zf_l ambient) source.omega source.transitive model source.theory
    lengthMem powerMem lowerMem reverseMem lower reverseInj

private theoremₛ compared_hull_delta_witness_l
    {ω sourceSet sourceRel sourceCode hullSet rel hullCode : host.Domain}
    (omega : host.IsOmega ω) (transitive : host.TransitiveSet sourceSet)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode sourceSet sourceRel)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode hullCode sourceSet sourceRel hullSet rel)
    (elementary : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω sourceCode hullCode) {n : Nat}
    (φ : Delta0UnarySchema n)
    (hullEnv : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (R := rel) sub.target.2.1) n)
    {x : host.Domain} (xSource : host.mem x sourceSet)
    (truth : φ.toUnarySchema.denote (image_env_l (N := host) Subtype.val hullEnv) x) :
    ∃ y, host.mem y hullSet ∧ φ.toUnarySchema.denote
      (image_env_l (N := host) Subtype.val hullEnv) y := by
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (R := sourceRel) sub.source.2.1
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (R := rel) sub.target.2.1
  let lift (v : N.Domain) : L.Domain := ⟨v.val, sub.subset v.val v.property⟩
  let sourceEnv := image_env_l lift hullEnv
  have read (v : L.Domain) : φ.toUnarySchema.denote sourceEnv v ↔
      φ.toUnarySchema.denote (image_env_l (N := host) Subtype.val hullEnv) v.val := by
    apply (UnarySchema.denote_iff _ sourceEnv v).trans
    apply Iff.trans _ (UnarySchema.denote_iff _ _ v.val).symm
    exact (smem_delta_image_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceModel transitive φ.delta0 (sourceEnv.push v)).trans
      (Formula.closed_env_l _ φ.toUnarySchema.code.closed
        (funext (Fin.cases rfl (fun _ => rfl))))
  obtain_dep ⟨v, hv⟩ := selem_witness_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) omega sub elementary φ.toUnarySchema
    sourceEnv hullEnv (fun _ => rfl) ⟨⟨x, xSource⟩, (read _).mpr truth⟩
  exact ⟨v.val, v.property, (read _).mp hv⟩

/-- The actual hull contains a source bijection. Its unique values give the
    membership rows over the full length and full source relative power. -/
theoremₛ js_cover_compared_hull_numbering_specs_of_ordinal_closure_l
    {ω sourceSet sourceRel sourceCode hullCode hullSet rel length power : host.Domain}
    (omega : host.IsOmega ω) (transitive : host.TransitiveSet sourceSet)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode sourceSet sourceRel)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode hullCode sourceSet sourceRel hullSet rel)
    (elementary : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω sourceCode hullCode)
    (lengthHull : host.mem length hullSet) (powerHull : host.mem power hullSet)
    (ordinalClosure : host.MemberSubset length hullSet)
    (sourceNumbering : ∃ numbering, host.mem numbering sourceSet ∧
      host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) numbering length power) :
    ∃ numbering, host.mem numbering hullSet ∧
      host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) numbering length power ∧
      (∀ input, (host.mem input hullSet ∧ Rd_entry_d input length rel) ↔
        host.mem input length) ∧
      ∀ output, (host.mem output hullSet ∧ Rd_entry_d output power rel) ↔
        host.mem output power := by
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (R := rel) sub.target.2.1
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ sh_bijection_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ sh_bijection_delta_l .. }
  let ρ : Env N 2 := ⟨Fin.cases ⟨length, lengthHull⟩ (fun _ => ⟨power, powerHull⟩),
    fun _ => ⟨length, lengthHull⟩⟩
  have readNumbering f : φ.toUnarySchema.denote (image_env_l (N := host) Subtype.val ρ) f ↔
      host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) f length power := by
    apply (UnarySchema.read_open _ _ _ f).trans
    exact sh_bijection_sat_l (ZF.modelsKP (ZFC.models_zf_l ambient)) ..
  obtain_dep ⟨sourceGraph, graphSource, sourceBij⟩ := sourceNumbering
  obtain_dep ⟨numbering, numberingHull, reflected⟩ :=
    compared_hull_delta_witness_l ambient omega transitive sourceModel sub elementary
      φ ρ graphSource ((readNumbering sourceGraph).mpr sourceBij)
  have bijection := (readNumbering numbering).mp reflected
  have powerSubset : host.MemberSubset power hullSet := by
    intro output outputMem
    obtain_dep ⟨input, inputMem, edge⟩ := bijection.2 output outputMem
    have inputHull := ordinalClosure input inputMem
    let ψ : Delta0UnarySchema 2 := {
      code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)
      delta0 := deltaₛ rd_entry0_delta_l .. }
    let η : Env N 2 := ⟨Fin.cases ⟨input, inputHull⟩ (fun _ => ⟨numbering, numberingHull⟩),
      fun _ => ⟨input, inputHull⟩⟩
    have readValue y : ψ.toUnarySchema.denote (image_env_l (N := host) Subtype.val η) y ↔
        Rd_entry_d input y numbering := by
      apply (UnarySchema.read_open _ _ _ y).trans
      exact rd_entry0_sat_l (ZFC.models_zf_l ambient).1 ..
    have outputSource := transitive power (sub.subset power powerHull) output outputMem
    obtain_dep ⟨value, valueHull, valueTruth⟩ :=
      compared_hull_delta_witness_l ambient omega transitive sourceModel sub elementary
        ψ η outputSource ((readValue output).mpr edge)
    have same := bijection.1.1.1.2 input value output ((readValue value).mp valueTruth) edge
    exact same ▸ valueHull
  have hullModel := smem_sub_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceModel sub
  have memberSpec {node} (nodeHull : host.mem node hullSet)
      (subset : host.MemberSubset node hullSet) :
      ∀ x, (host.mem x hullSet ∧ Rd_entry_d x node rel) ↔ host.mem x node := by
    intro x
    refine ⟨fun edge => ((hullModel.2 x node).mp edge.2).2.2, ?_⟩
    intro xMem
    have xHull := subset x xMem
    exact ⟨xHull, (hullModel.2 x node).mpr ⟨xHull, nodeHull, xMem⟩⟩
  exact ⟨numbering, numberingHull, bijection, memberSpec lengthHull ordinalClosure,
    memberSpec powerHull powerSubset⟩

/-- Send the reflected numbering and its derived rows through the existing
    collapse of the actual comparison hull. -/
theoremₛ js_cover_compared_hull_source_numbering_to_collapse_of_ordinal_closure_l
    {ω μ cover sourceSet sourceRel sourceCode hullCode hullSet rel
      length power collapsed graph base' length' power' : host.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω μ cover sourceSet sourceRel)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode sourceSet sourceRel)
    (sub : Ssub_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) sourceCode hullCode sourceSet sourceRel hullSet rel)
    (elementary : Selem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω sourceCode hullCode)
    (sourcePower : FilterZF.Source_d sourceSet μ power)
    (iso : Wc_iso_d hullSet rel collapsed graph)
    (hullMem : host.mem hullSet sourceSet) (relMem : host.mem rel sourceSet)
    (hb : Rd_entry_d μ base' graph) (hl : Rd_entry_d length length' graph)
    (hp : Rd_entry_d power power' graph)
    (sourceNumbering : ∃ numbering, host.mem numbering sourceSet ∧
      host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) numbering length power)
    (ordinalClosure : host.MemberSubset length hullSet)
    (graphMem : host.mem graph sourceSet)
    (length'Mem : host.mem length' sourceSet) (power'Mem : host.mem power' sourceSet) :
    ∃ transported, host.mem transported sourceSet ∧
      host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) transported length' power' ∧
      FilterZF.Source_d collapsed base' power' := by
  have lengthHull := (iso.function.bound_l hl).1
  have powerHull := (iso.function.bound_l hp).1
  have lengthMem := sub.subset length lengthHull
  have powerMem := sub.subset power powerHull
  obtain_dep ⟨numbering, numberingHull, bijection, indexSpec, valueSpec⟩ :=
    js_cover_compared_hull_numbering_specs_of_ordinal_closure_l ambient source.omega
      source.transitive sourceModel sub elementary lengthHull powerHull ordinalClosure sourceNumbering
  have numberingFunction := fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l ambient)) bijection.1.1
  have hullNumber : Sc_coded_hull_power_numbering_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) hullSet rel length power numbering := by
    refine ⟨⟨length, power, bijection⟩, ?_, ?_, ?_⟩
    · intro input output edge
      obtain_dep ⟨inputHull, inputLength⟩ := (indexSpec input).mpr (numberingFunction.bound_l edge).1
      obtain_dep ⟨outputHull, outputPower⟩ := (valueSpec output).mpr (numberingFunction.bound_l edge).2
      exact ⟨inputHull, inputLength, outputHull, outputPower⟩
    · intro input inputHull inputLength
      obtain_dep ⟨output, outputMem, edge⟩ :=
        bijection.1.1.2.2 input ((indexSpec input).mp ⟨inputHull, inputLength⟩)
      exact ⟨output, ((valueSpec output).mpr outputMem).1, ((valueSpec output).mpr outputMem).2, edge⟩
    · intro output outputHull outputPower
      obtain_dep ⟨input, inputMem, edge⟩ :=
        bijection.2 output ((valueSpec output).mp ⟨outputHull, outputPower⟩)
      exact ⟨input, ((indexSpec input).mpr inputMem).1, ((indexSpec input).mpr inputMem).2, edge⟩
  exact js_cover_owner_power_numbering_to_collapse_of_compared_hull_l ambient
    source sourceModel sub elementary powerMem sourcePower iso hullMem relMem lengthMem
    hb hl hp rfl (sub.subset numbering numberingHull) hullNumber graphMem length'Mem power'Mem

/-- Apply the strict-rank numbering to the same comparison hull and collapse. -/
theoremₛ js_cover_compared_hull_source_numbering_to_collapse_of_strict_source_rank_l
    {ω μ cover sourceSet sourceRel sourceCode hullCode hullSet rel length power
      collapsed graph base' length' power' height rankIndex layer beta enumeration lowerGraph : host.Domain}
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
    (ordinalClosure : host.MemberSubset length hullSet)
    (graphMem : host.mem graph sourceSet)
    (length'Mem : host.mem length' sourceSet) (power'Mem : host.mem power' sourceSet) :
    ∃ transported, host.mem transported sourceSet ∧
      host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) transported length' power' ∧
      FilterZF.Source_d collapsed base' power' := by
  have lengthMem := sub.subset length (iso.function.bound_l hl).1
  have sourceNumbering := js_cover_compared_hull_numbering_of_strict_source_rank_l ambient
    source heightLimit sourceRank rankIndexMem layerRank lengthMem powerInLayer
    betaMem enumerationMem numbered upper lower
  exact js_cover_compared_hull_source_numbering_to_collapse_of_ordinal_closure_l ambient
    source sourceModel sub elementary sourcePower iso hullMem relMem hb hl hp
    sourceNumbering ordinalClosure graphMem length'Mem power'Mem

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
