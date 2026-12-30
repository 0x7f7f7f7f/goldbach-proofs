import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackSourceRecordRankSegment
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource

/-! # 可容许源内记录点初段秩图的极限并

输入是源内已收集的入口标记族。先由源自身的分离模式取出实际的秩图并，
再把每个真初段的规范秩与极限初段的背景规范秩逐点比较。所得实际并图就是
极限规范秩图，且并图和高度都留在原可容许源中。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {ambient : Structure.{u}}

private set_predicate Js_tagged_union_d / js_tagged_union_m
    (taggedFamily cutOrdinal pairCode) in ambient :=
  ⟪∃ tag ∈ taggedFamily, ∃ index ∈ cutOrdinal,
      kpair0_sat_l(tag, pairCode, index)⟫

private theoremₛ js_tagged_union_delta_l {depth}
    (taggedFamily cutOrdinal pairCode : Term depth) :
    (js_tagged_union_m taggedFamily cutOrdinal pairCode).IsDelta0 := by
  exact .existsMem _ (.existsMem _ (kpair0_delta_l ..))

/-- 源内收集到的初段秩图族，以 `(entry, index)` 标记每个实际图入口。 -/
structure Js_source_segment_rank_family_d
    (zf : ambient.Models ZF)
    (layer recordSet boundOrdinal taggedFamily : ambient.Domain) : Prop where
  ranks : ∀ index, ambient.mem index boundOrdinal →
    ∃ segment segmentHeight segmentGraph,
      ambient.mem segment layer ∧
      ambient.mem segmentHeight layer ∧
      ambient.mem segmentGraph layer ∧
      (∀ point, ambient.mem point segment ↔
        ambient.mem point recordSet ∧ ambient.mem point index) ∧
      Or_subset_rank_d (kp_pair_l (ZF.modelsKP zf)) segment segmentHeight segmentGraph ∧
      (∀ pairCode, ambient.mem pairCode segmentGraph ↔
        ∃ tag, ambient.mem tag taggedFamily ∧
          KPair_d ambient tag pairCode index)

/-- 极限序数处的实际秩图并给出同一源内的规范秩。 -/
theoremₛ js_source_limit_segment_rank_union_l
    (zf : ambient.Models ZF)
    {omega code relation predicate height layer boundOrdinal recordSet taggedFamily : ambient.Domain}
    (homega : ambient.IsOmega omega)
    (smem : Smem_d (kp_pair_l (ZF.modelsKP zf)) code layer relation)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP zf)) omega layer relation)
    (ordinalHeight : ambient.IsOrdinal height)
    (layerValue : Ja_value_d predicate height layer)
    (limitBound : ambient.IsLimitOrdinal boundOrdinal)
    (boundInLayer : ambient.mem boundOrdinal layer)
    (recordsInLayer : ambient.mem recordSet layer)
    (familyInLayer : ambient.mem taggedFamily layer)
    (recordsBelow : ambient.MemberSubset recordSet boundOrdinal)
    (segmentFamily : Js_source_segment_rank_family_d zf layer recordSet boundOrdinal taggedFamily) :
    ∃ rankHeight rankGraph,
      ambient.mem rankHeight layer ∧ ambient.mem rankGraph layer ∧
      Or_subset_rank_d (kp_pair_l (ZF.modelsKP zf)) recordSet rankHeight rankGraph ∧
      (∀ pairCode, ambient.mem pairCode rankGraph ↔
        ∃ index, ambient.mem index boundOrdinal ∧
          ∃ tag, ambient.mem tag taggedFamily ∧
            KPair_d ambient tag pairCode index) := by
  let kp := ZF.modelsKP zf
  let pairing := kp_pair_l kp
  have transitiveLayer := ja_value_trans_l (ZF.models_kpi_l zf) layerValue
  obtain_dep ⟨canonicalHeight, canonicalGraph, canonicalRank⟩ :=
    or_subset_rank_l pairing zf limitBound.1 recordsBelow
  let algebra := theory.algebra_l _ kp transitiveLayer smem
  obtain_dep ⟨pairBound, pairBoundInLayer, coordinates⟩ := algebra.envelope_l familyInLayer
  let unionSchema : UnarySchema 2 := {
    code := closedₛ js_tagged_union_m (.bound 1) (.bound 2) .newest }
  let unionEnv : Env ambient 2 :=
    ⟨Fin.cases taggedFamily (fun _ => boundOrdinal), fun _ => taggedFamily⟩
  have unionRead pairCode : unionSchema.denote unionEnv pairCode ↔
      ∃ tag, ambient.mem tag taggedFamily ∧
        ∃ index, ambient.mem index boundOrdinal ∧
          KPair_d ambient tag pairCode index := by
    simp only [unionSchema, schema_eval, js_tagged_union_m,
      Formula.satisfies_existsMem_iff, kpair0_sat_l zf.1]
    rfl
  have unionDelta : Formula.IsDelta0 unionSchema.code.erase := by
    simp only [schema_read, unionSchema]
    exact js_tagged_union_delta_l ..
  have unionParams : ∀ parameter, ambient.mem (unionEnv.bound parameter) layer :=
    Fin.cases familyInLayer (fun _ => boundInLayer)
  obtain_dep ⟨rankGraph, rankGraphInLayer, rankGraphSpec⟩ :=
    sc_separate_source_l pairing zf homega transitiveLayer smem theory
      unionSchema unionDelta unionEnv unionParams pairBoundInLayer
  have unionCharacterization pairCode : ambient.mem pairCode rankGraph ↔
      ∃ index, ambient.mem index boundOrdinal ∧
        ∃ tag, ambient.mem tag taggedFamily ∧
          KPair_d ambient tag pairCode index := by
    rw [rankGraphSpec pairCode, unionRead pairCode]
    constructor
    · rintro ⟨_, tag, tagIn, index, indexIn, pairTag⟩
      exact ⟨index, indexIn, tag, tagIn, pairTag⟩
    · rintro ⟨index, indexIn, tag, tagIn, pairTag⟩
      have pairEntry : Rd_entry_d pairCode index taggedFamily :=
        ⟨tag, pairTag, tagIn⟩
      exact ⟨(coordinates pairCode index pairEntry).1,
        tag, tagIn, index, indexIn, pairTag⟩
  have unionEqCanonical : rankGraph = canonicalGraph := by
    apply zf.1.eq_of_same_members
    intro pairCode
    constructor
    · intro pairInUnion
      obtain ⟨index, indexIn, tag, tagIn, pairTag⟩ :=
        (unionCharacterization pairCode).mp pairInUnion
      obtain ⟨segment, segmentHeight, segmentGraph, segmentInLayer, segmentHeightInLayer,
        segmentGraphInLayer, segmentCut, segmentRank, segmentTags⟩ :=
        segmentFamily.ranks index indexIn
      have pairInSegment : ambient.mem pairCode segmentGraph :=
        (segmentTags pairCode).mpr ⟨tag, tagIn, pairTag⟩
      obtain ⟨point, value, pairCoordinates⟩ :=
        segmentRank.2.1.1.1.1.1 pairCode pairInSegment
      have pointInSegment : ambient.mem point segment :=
        segmentRank.2.1.1.1.input_mem_of_pairMember
          ⟨pairCode, pairCoordinates, pairInSegment⟩
      have pointInRecords : ambient.mem point recordSet :=
        ((segmentCut point).mp pointInSegment).1
      obtain ⟨canonicalValue, _, canonicalEntry⟩ :=
        canonicalRank.2.1.1.1.2.2 point pointInRecords
      have valueEq : canonicalValue = value :=
        or_subset_rank_restrict_l pairing zf (limitBound.1.mem indexIn)
          segmentCut canonicalRank segmentRank canonicalEntry
          ⟨pairCode, pairCoordinates, pairInSegment⟩
      subst canonicalValue
      obtain ⟨canonicalPair, canonicalCoordinates, canonicalPairIn⟩ := canonicalEntry
      have pairEq : pairCode = canonicalPair :=
        kpair_unique_l ambient zf.1 pairCoordinates canonicalCoordinates
      rw [pairEq]
      exact canonicalPairIn
    · intro pairInCanonical
      obtain ⟨point, value, pairCoordinates⟩ :=
        canonicalRank.2.1.1.1.1.1 pairCode pairInCanonical
      have pointInRecords : ambient.mem point recordSet :=
        canonicalRank.2.1.1.1.input_mem_of_pairMember
          ⟨pairCode, pairCoordinates, pairInCanonical⟩
      have pointBelow : ambient.mem point boundOrdinal := recordsBelow point pointInRecords
      obtain ⟨index, indexIn, pointInIndex⟩ := limitBound.2.2 point pointBelow
      obtain ⟨segment, segmentHeight, segmentGraph, segmentInLayer, segmentHeightInLayer,
        segmentGraphInLayer, segmentCut, segmentRank, segmentTags⟩ :=
        segmentFamily.ranks index indexIn
      have pointInSegment : ambient.mem point segment :=
        (segmentCut point).mpr ⟨pointInRecords, pointInIndex⟩
      obtain ⟨segmentValue, _, segmentEntry⟩ :=
        segmentRank.2.1.1.1.2.2 point pointInSegment
      have valueEq : value = segmentValue :=
        or_subset_rank_restrict_l pairing zf (limitBound.1.mem indexIn)
          segmentCut canonicalRank segmentRank
          ⟨pairCode, pairCoordinates, pairInCanonical⟩ segmentEntry
      subst segmentValue
      obtain ⟨segmentPair, segmentCoordinates, segmentPairIn⟩ := segmentEntry
      have pairEq : pairCode = segmentPair :=
        kpair_unique_l ambient zf.1 pairCoordinates segmentCoordinates
      subst segmentPair
      obtain ⟨tag, tagIn, pairTag⟩ := (segmentTags pairCode).mp segmentPairIn
      exact (unionCharacterization pairCode).mpr ⟨index, indexIn, tag, tagIn, pairTag⟩
  have limitRank : Or_subset_rank_d pairing recordSet canonicalHeight rankGraph := by
    rw [unionEqCanonical]
    exact canonicalRank
  have heightBelowBound :=
    (or_subset_rank_below_l pairing zf limitBound.1 recordsBelow canonicalRank).2
  have canonicalHeightInLayer : ambient.mem canonicalHeight layer := by
    rcases KP.ordinal_trichotomy_l kp canonicalRank.1 limitBound.1 with
      heightEq | heightLt | heightGt
    · exact heightEq ▸ boundInLayer
    · exact transitiveLayer boundOrdinal boundInLayer canonicalHeight heightLt
    · exact (KP.mem_irrefl_d kp boundOrdinal
        (heightBelowBound boundOrdinal heightGt)).elim
  exact ⟨canonicalHeight, rankGraph, canonicalHeightInLayer, rankGraphInLayer,
    limitRank, unionCharacterization⟩

/-- 极限并秩直接进入第 76 轮的记录点严格共尾序型消费者。 -/
theoremₛ js_source_record_strict_order_type_eq_of_limit_rank_l
    (zf : ambient.Models ZF)
    {omega code relation predicate height layer domainOrdinal targetOrdinal
      cofinalGraph recordSet taggedFamily : ambient.Domain}
    (homega : ambient.IsOmega omega)
    (smem : Smem_d (kp_pair_l (ZF.modelsKP zf)) code layer relation)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP zf)) omega layer relation)
    (ordinalHeight : ambient.IsOrdinal height)
    (layerValue : Ja_value_d predicate height layer)
    (domainInLayer : ambient.mem domainOrdinal layer)
    (targetInLayer : ambient.mem targetOrdinal layer)
    (cofinalGraphInLayer : ambient.mem cofinalGraph layer)
    (recordsInLayer : ambient.mem recordSet layer)
    (familyInLayer : ambient.mem taggedFamily layer)
    (limitTarget : ambient.IsLimitOrdinal targetOrdinal)
    (internalCofinality : Js_internal_cofinality_d layer domainOrdinal targetOrdinal)
    (cofinalMap : Js_cofinal_map_d cofinalGraph domainOrdinal targetOrdinal)
    (recordsBelow : ambient.MemberSubset recordSet domainOrdinal)
    (recordSpec : ∀ point, ambient.mem point recordSet ↔
      ambient.mem point domainOrdinal ∧ Js_record_d cofinalGraph point targetOrdinal)
    (limitDomain : ambient.IsLimitOrdinal domainOrdinal)
    (segmentFamily : Js_source_segment_rank_family_d zf layer recordSet domainOrdinal taggedFamily) :
    ∃ enumeration rankHeight,
      ambient.mem enumeration layer ∧ ambient.mem rankHeight layer ∧
      Js_cofinal_map_d enumeration rankHeight targetOrdinal ∧
      ambient.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP zf))
        enumeration rankHeight targetOrdinal ∧
      rankHeight = domainOrdinal := by
  obtain ⟨rankHeight, rankGraph, rankHeightInLayer, rankGraphInLayer, limitRank, _⟩ :=
    js_source_limit_segment_rank_union_l zf homega smem theory ordinalHeight layerValue
      limitDomain domainInLayer recordsInLayer familyInLayer recordsBelow segmentFamily
  obtain ⟨enumeration, enumerationInLayer, enumerationMap, enumerationSequence, heightEq⟩ :=
    js_jensen_record_strict_order_type_eq_of_rank_l zf ordinalHeight layerValue
      domainInLayer targetInLayer cofinalGraphInLayer recordsInLayer limitTarget
      limitDomain.1 internalCofinality cofinalMap recordsBelow recordSpec limitRank rankGraphInLayer
  exact ⟨enumeration, rankHeight, enumerationInLayer, rankHeightInLayer,
    enumerationMap, enumerationSequence, heightEq⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
