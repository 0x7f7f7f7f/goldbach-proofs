import Conjectures.YesMetaSetTheory.JensenSteelNumberedPowersetReturn.Support.StackSourceRecordRankLimit

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {ambient : Structure.{u}}
variable (k : ambient.Models KP)

def Js_source_packet_rank_values_d
    (zf : ambient.Models ZF)
    (layer boundOrdinal recordSet F : ambient.Domain) : Prop :=
  ∀ β, ambient.mem β boundOrdinal →
    ∃ E τ r p,
      ambient.mem E layer ∧ ambient.mem τ layer ∧ ambient.mem r layer ∧
      ambient.mem p layer ∧ Rd_entry_d β p F ∧
      ambient.mem E p ∧ ambient.mem τ p ∧ ambient.mem r p ∧
      (∀ a, ambient.mem a E ↔ ambient.mem a recordSet ∧ ambient.mem a β) ∧
      ambient.mem τ boundOrdinal ∧
      Or_subset_rank_d (kp_pair_l (ZF.modelsKP zf)) E τ r

private set_predicate Js_family_cut_d / js_family_cut_m (D β E) in ambient :=
  ⟪(∀ a ∈ E, a ∈ D ∧ a ∈ β) ∧ (∀ a ∈ D, a ∈ β → a ∈ E)⟫

private theoremₛ js_family_cut_delta_l {d} (D β E : Term d) :
    (js_family_cut_m D β E).IsDelta0 :=
  .conj (.forallMem _ (.conj (.mem ..) (.mem ..)))
    (.forallMem _ (.imp (.mem ..) (.mem ..)))

private theoremₛ js_family_cut_iff_l {D β E : ambient.Domain} :
    Js_family_cut_d D β E ↔
      ∀ a, ambient.mem a E ↔ ambient.mem a D ∧ ambient.mem a β := by
  constructor
  · intro h a
    exact ⟨h.1 a, fun ⟨ha, hb⟩ => h.2 a ha hb⟩
  · intro h
    exact ⟨fun a => (h a).mp, fun a ha hb => (h a).mpr ⟨ha, hb⟩⟩

private set_predicate Js_family_rank_d / js_family_rank_m (E τ r) in ambient
    using k, k.1 :=
  ⟪KP.ord0_sat_l(τ) ∧ sh_bijection_sat_l(r, E, τ) ∧
      (∀ a ∈ E, ∀ i ∈ τ, rd_entry0_sat_l(a, i, r) →
        (∀ j ∈ i, ∃ v ∈ E, v ∈ a ∧ rd_entry0_sat_l(v, j, r)) ∧
        (∀ v ∈ E, v ∈ a → ∀ j ∈ τ, rd_entry0_sat_l(v, j, r) → j ∈ i))⟫

private theoremₛ js_family_rank_delta_l {d} (E τ r : Term d) :
    (js_family_rank_m E τ r).IsDelta0 :=
  .conj (KP.ord0_delta_l _) (.conj (sh_bijection_delta_l ..)
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
      (.conj (.forallMem _ (.existsMem _ (.conj (.mem ..) (rd_entry0_delta_l ..))))
        (.forallMem _ (.imp (.mem ..)
          (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem ..))))))))))

private theoremₛ js_family_rank_iff_l {E τ r : ambient.Domain} :
    Js_family_rank_d k E τ r ↔ Or_subset_rank_d (kp_pair_l k) E τ r := by
  constructor
  · rintro ⟨ord, bij, property⟩
    refine ⟨ord, bij, fun a i ai j => ?_⟩
    have step := property a (bij.1.1.input_mem_of_pairMember ai)
      i (bij.1.1.output_mem_of_pairMember ai) ai
    exact ⟨step.1 j, fun ⟨v, hv, va, vj⟩ =>
      step.2 v hv va j (bij.1.1.output_mem_of_pairMember vj) vj⟩
  · rintro ⟨ord, bij, property⟩
    exact ⟨ord, bij, fun a _ i _ ai =>
      ⟨fun j hj => (property a i ai j).mp hj,
        fun v hv va j _ vj => (property a i ai j).mpr ⟨v, hv, va, vj⟩⟩⟩

private set_predicate Js_indexed_entry_family_d / js_indexed_entry_family_m
    (D γ U B F tag) in ambient using k, k.1 :=
  ⟪∃ index ∈ γ, ∃ pairCode ∈ U,
      kpair0_sat_l(tag, pairCode, index) ∧
      ∃ p ∈ B, rd_entry0_sat_l(index, p, F) ∧
      ∃ E ∈ p, ∃ τ ∈ p, ∃ r ∈ p,
        pairCode ∈ r ∧ Js_family_cut_d(D, index, E) ∧
        τ ∈ γ ∧ Js_family_rank_d(E, τ, r)⟫

private theoremₛ js_indexed_entry_family_delta_l {d}
    (D γ U B F tag : Term d) :
    (js_indexed_entry_family_m D γ U B F tag).IsDelta0 := by
  exact .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.existsMem _ (.existsMem _ (.existsMem _
        (.conj (.mem ..) (.conj (js_family_cut_delta_l ..)
          (.conj (.mem ..) (js_family_rank_delta_l ..)))))))))))

theoremₛ js_source_packet_rank_entry_unique_l
    (zf : ambient.Models ZF) {C β E τ σ r s pairCode : ambient.Domain}
    (oβ : ambient.IsOrdinal β)
    (cut : ∀ a, ambient.mem a E ↔ ambient.mem a C ∧ ambient.mem a β)
    (rankR : Or_subset_rank_d (kp_pair_l (ZF.modelsKP zf)) E τ r)
    (rankS : Or_subset_rank_d (kp_pair_l (ZF.modelsKP zf)) E σ s)
    (hpairCode : ambient.mem pairCode s) : ambient.mem pairCode r := by
  let pairing := kp_pair_l (ZF.modelsKP zf)
  obtain_dep ⟨point, value, pairCoordinates⟩ :=
    rankS.2.1.1.1.1.1 pairCode hpairCode
  have pointInE : ambient.mem point E :=
    rankS.2.1.1.1.input_mem_of_pairMember
      ⟨pairCode, pairCoordinates, hpairCode⟩
  obtain_dep ⟨canonicalValue, _, canonicalEntry⟩ :=
    rankR.2.1.1.1.2.2 point pointInE
  have selfCut : ∀ a, ambient.mem a E ↔ ambient.mem a E ∧ ambient.mem a β := by
    intro a
    exact ⟨fun ha => ⟨ha, ((cut a).mp ha).2⟩, fun ha => ha.1⟩
  have valueEq : canonicalValue = value :=
    or_subset_rank_restrict_l pairing zf oβ selfCut rankR rankS canonicalEntry
      ⟨pairCode, pairCoordinates, hpairCode⟩
  subst canonicalValue
  obtain_dep ⟨canonicalPair, canonicalCoordinates, canonicalPairIn⟩ := canonicalEntry
  have pairEq : pairCode = canonicalPair :=
    kpair_unique_l ambient zf.1 pairCoordinates canonicalCoordinates
  rw [pairEq]
  exact canonicalPairIn

theoremₛ js_source_tagged_segment_rank_family_l
    (zf : ambient.Models ZF)
    {omega code relation predicate height layer boundOrdinal recordSet W F : ambient.Domain}
    (homega : ambient.IsOmega omega)
    (smem : Smem_d (kp_pair_l (ZF.modelsKP zf)) code layer relation)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP zf)) omega layer relation)
    (ordinalBound : ambient.IsOrdinal boundOrdinal)
    (layerValue : Ja_value_d predicate height layer)
    (boundInLayer : ambient.mem boundOrdinal layer)
    (recordsInLayer : ambient.mem recordSet layer)
    (hF : ambient.mem F layer)
    (hfn : Fn0_d boundOrdinal W F)
    (packetValues : Js_source_packet_rank_values_d zf layer boundOrdinal recordSet F) :
    ∃ taggedFamily, ambient.mem taggedFamily layer ∧
      (∀ tag, ambient.mem tag taggedFamily ↔
        ∃ index, ambient.mem index boundOrdinal ∧
        ∃ pairCode, KPair_d ambient tag pairCode index ∧
        ∃ p, Rd_entry_d index p F ∧
        ∃ E τ r,
          ambient.mem E p ∧ ambient.mem τ p ∧ ambient.mem r p ∧
          ambient.mem pairCode r ∧
          (∀ a, ambient.mem a E ↔ ambient.mem a recordSet ∧ ambient.mem a index) ∧
          ambient.mem τ boundOrdinal ∧
          Or_subset_rank_d (kp_pair_l (ZF.modelsKP zf)) E τ r) ∧
      Js_source_segment_rank_family_d zf layer recordSet boundOrdinal taggedFamily := by
  let kp := ZF.modelsKP zf
  let pairing := kp_pair_l kp
  have transitiveLayer := ja_value_trans_l (ZF.models_kpi_l zf) layerValue
  let algebra := theory.algebra_l _ kp transitiveLayer smem
  obtain_dep ⟨graphBound, hGraphBound, graphCoordinates⟩ := algebra.envelope_l hF
  obtain_dep ⟨elementBound, hElementBound, elementUnion⟩ :=
    algebra.union graphBound hGraphBound
  obtain_dep ⟨codeBound, hCodeBound, codeUnion⟩ :=
    algebra.union elementBound hElementBound
  obtain_dep ⟨pairBound, hPairBound, pairProduct⟩ :=
    algebra.product codeBound boundOrdinal hCodeBound boundInLayer
  let familySchema : Delta0UnarySchema 5 := {
    code := closedₛ js_indexed_entry_family_m
      (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := by
      rw [Definitional.ClosedFormula.erase_of_open]
      exact js_indexed_entry_family_delta_l .. }
  let familyEnv : Env ambient 5 :=
    ⟨Fin.cases recordSet (Fin.cases boundOrdinal (Fin.cases codeBound
      (Fin.cases graphBound (fun _ => F)))), fun _ => recordSet⟩
  have familyParams : ∀ i, ambient.mem (familyEnv.bound i) layer :=
    Fin.cases recordsInLayer (Fin.cases boundInLayer (Fin.cases hCodeBound
      (Fin.cases hGraphBound (fun _ => hF))))
  obtain_dep ⟨taggedFamily, hTaggedFamily, taggedSpec⟩ :=
    sc_separate_source_l pairing zf homega transitiveLayer smem theory
      familySchema.toUnarySchema familySchema.delta0 familyEnv familyParams hPairBound
  have readFamily tag : familySchema.toUnarySchema.denote familyEnv tag ↔
      Js_indexed_entry_family_d kp recordSet boundOrdinal codeBound graphBound F tag := by
    unfold familySchema
    exact readₛ js_indexed_entry_family_sat_l kp ..
  have memFamily tag : ambient.mem tag taggedFamily ↔
      Js_indexed_entry_family_d kp recordSet boundOrdinal codeBound graphBound F tag := by
    rw [taggedSpec tag, readFamily tag]
    constructor
    · exact And.right
    · intro h
      refine ⟨?_, h⟩
      obtain_dep ⟨index, hindex, pairCode, hPairCode, htag, _⟩ := h
      exact (pairProduct tag).mpr ⟨pairCode, hPairCode, index, hindex, htag⟩
  have familyCharacterization tag : ambient.mem tag taggedFamily ↔
      ∃ index, ambient.mem index boundOrdinal ∧
      ∃ pairCode, KPair_d ambient tag pairCode index ∧
      ∃ p, Rd_entry_d index p F ∧
      ∃ E τ r,
        ambient.mem E p ∧ ambient.mem τ p ∧ ambient.mem r p ∧
        ambient.mem pairCode r ∧
        (∀ a, ambient.mem a E ↔ ambient.mem a recordSet ∧ ambient.mem a index) ∧
        ambient.mem τ boundOrdinal ∧
        Or_subset_rank_d (kp_pair_l (ZF.modelsKP zf)) E τ r := by
    rw [memFamily tag]
    constructor
    · rintro ⟨index, hindex, pairCode, hPairCode, htag,
        p, hpBound, hpF, E, hEp, τ, hτp, r, hrp, hpairCode, hcut, hτbound, hrank⟩
      exact ⟨index, hindex, pairCode, htag, p, hpF, E, τ, r, hEp, hτp, hrp,
        hpairCode, (js_family_cut_iff_l).mp hcut, hτbound,
        (js_family_rank_iff_l kp).mp hrank⟩
    · rintro ⟨index, hindex, pairCode, htag, p, hpF, E, τ, r,
        hEp, hτp, hrp, hpairCode, hcut, hτbound, hrank⟩
      have hpBound : ambient.mem p graphBound := (graphCoordinates index p hpF).2
      have hrElement : ambient.mem r elementBound :=
        (elementUnion r).mpr ⟨p, hpBound, hrp⟩
      have hPairCode : ambient.mem pairCode codeBound :=
        (codeUnion pairCode).mpr ⟨r, hrElement, hpairCode⟩
      exact ⟨index, hindex, pairCode, hPairCode, htag, p, hpBound, hpF,
        E, hEp, τ, hτp, r, hrp, hpairCode, (js_family_cut_iff_l).mpr hcut,
        hτbound, (js_family_rank_iff_l kp).mpr hrank⟩
  refine ⟨taggedFamily, hTaggedFamily, familyCharacterization, ?_⟩
  refine ⟨?_⟩
  intro index hindex
  obtain_dep ⟨E, τ, r, p, hE, hτ, hr, hp, hindexp, hEp, hτp, hrp,
    hcut, hτbound, hrank⟩ := packetValues index hindex
  refine ⟨E, τ, r, hE, hτ, hr, hcut, hrank, ?_⟩
  intro pairCode
  constructor
  · intro hpairCode
    obtain_dep ⟨tag, htag⟩ := pairing.total pairCode index
    refine ⟨tag, ?_, htag⟩
    exact (familyCharacterization tag).mpr
      ⟨index, hindex, pairCode, htag, p, hindexp, E, τ, r, hEp, hτp, hrp,
        hpairCode, hcut, hτbound, hrank⟩
  · rintro ⟨tag, htagFamily, htag⟩
    obtain_dep ⟨index', hindex', pairCode', htag', p', hpF', E', τ', r',
      hE'p, hτ'p, hr'p, hpairCode', hcut', hτ'bound, hrank'⟩ :=
      (familyCharacterization tag).mp htagFamily
    obtain ⟨codeEq, indexEq⟩ := kpair_injective_l ambient htag' htag
    subst pairCode'
    subst index' 
    have hpEq : p' = p :=
      (fn0_function_l kp hfn).1.2 index p' p hpF' hindexp
    subst p'
    have hE'E : E' = E := zf.1.eq_of_same_members E' E (fun a => by
      rw [hcut' a, hcut a])
    subst E'
    exact js_source_packet_rank_entry_unique_l zf (ordinalBound.mem hindex)
      hcut hrank hrank' hpairCode'

theoremₛ js_source_limit_segment_rank_union_of_packet_values_l
    (zf : ambient.Models ZF)
    {omega code relation predicate height layer boundOrdinal recordSet W F : ambient.Domain}
    (homega : ambient.IsOmega omega)
    (smem : Smem_d (kp_pair_l (ZF.modelsKP zf)) code layer relation)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP zf)) omega layer relation)
    (ordinalHeight : ambient.IsOrdinal height)
    (layerValue : Ja_value_d predicate height layer)
    (limitBound : ambient.IsLimitOrdinal boundOrdinal)
    (boundInLayer : ambient.mem boundOrdinal layer)
    (recordsInLayer : ambient.mem recordSet layer)
    (hF : ambient.mem F layer)
    (hfn : Fn0_d boundOrdinal W F)
    (packetValues : Js_source_packet_rank_values_d zf layer boundOrdinal recordSet F)
    (recordsBelow : ambient.MemberSubset recordSet boundOrdinal) :
    ∃ rankHeight rankGraph,
      ambient.mem rankHeight layer ∧ ambient.mem rankGraph layer ∧
      Or_subset_rank_d (kp_pair_l (ZF.modelsKP zf)) recordSet rankHeight rankGraph ∧
      (∀ pairCode, ambient.mem pairCode rankGraph ↔
        ∃ index, ambient.mem index boundOrdinal ∧
        ∃ p, Rd_entry_d index p F ∧
        ∃ E τ r,
          ambient.mem E p ∧ ambient.mem τ p ∧ ambient.mem r p ∧
          ambient.mem pairCode r ∧
          (∀ a, ambient.mem a E ↔ ambient.mem a recordSet ∧ ambient.mem a index) ∧
          ambient.mem τ boundOrdinal ∧
          Or_subset_rank_d (kp_pair_l (ZF.modelsKP zf)) E τ r) := by
  obtain_dep ⟨taggedFamily, hTaggedFamily, familyCharacterization, segmentFamily⟩ :=
    js_source_tagged_segment_rank_family_l zf homega smem theory limitBound.1 layerValue
      boundInLayer recordsInLayer hF hfn packetValues
  obtain_dep ⟨rankHeight, rankGraph, rankHeightInLayer, rankGraphInLayer, limitRank, rankGraphSpec⟩ :=
    js_source_limit_segment_rank_union_l zf homega smem theory ordinalHeight layerValue
      limitBound boundInLayer recordsInLayer hTaggedFamily recordsBelow segmentFamily
  refine ⟨rankHeight, rankGraph, rankHeightInLayer, rankGraphInLayer, limitRank, ?_⟩
  intro pairCode
  rw [rankGraphSpec pairCode]
  constructor
  · rintro ⟨index, hindex, tag, htagFamily, htag⟩
    obtain_dep ⟨index', hindex', pairCode', htag', p, hpF, E, τ, r,
      hEp, hτp, hrp, hpairCode, hcut, hτbound, hrank⟩ :=
      (familyCharacterization tag).mp htagFamily
    obtain ⟨codeEq, indexEq⟩ := kpair_injective_l ambient htag' htag
    subst pairCode'
    subst index' 
    exact ⟨index, hindex, p, hpF, E, τ, r, hEp, hτp, hrp,
      hpairCode, hcut, hτbound, hrank⟩
  · rintro ⟨index, hindex, p, hpF, E, τ, r, hEp, hτp, hrp,
      hpairCode, hcut, hτbound, hrank⟩
    obtain_dep ⟨tag, htag⟩ := (kp_pair_l (ZF.modelsKP zf)).total pairCode index
    refine ⟨index, hindex, tag, ?_, htag⟩
    exact (familyCharacterization tag).mpr
      ⟨index, hindex, pairCode, htag, p, hpF, E, τ, r, hEp, hτp, hrp,
        hpairCode, hcut, hτbound, hrank⟩

theoremₛ js_source_record_strict_order_type_eq_of_packet_values_l
    (zf : ambient.Models ZF)
    {omega code relation predicate height layer domainOrdinal targetOrdinal
      cofinalGraph recordSet W F : ambient.Domain}
    (homega : ambient.IsOmega omega)
    (smem : Smem_d (kp_pair_l (ZF.modelsKP zf)) code layer relation)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP zf)) omega layer relation)
    (ordinalHeight : ambient.IsOrdinal height)
    (layerValue : Ja_value_d predicate height layer)
    (domainInLayer : ambient.mem domainOrdinal layer)
    (targetInLayer : ambient.mem targetOrdinal layer)
    (cofinalGraphInLayer : ambient.mem cofinalGraph layer)
    (recordsInLayer : ambient.mem recordSet layer)
    (hF : ambient.mem F layer)
    (hfn : Fn0_d domainOrdinal W F)
    (packetValues : Js_source_packet_rank_values_d zf layer domainOrdinal recordSet F)
    (limitTarget : ambient.IsLimitOrdinal targetOrdinal)
    (internalCofinality : Js_internal_cofinality_d layer domainOrdinal targetOrdinal)
    (cofinalMap : Js_cofinal_map_d cofinalGraph domainOrdinal targetOrdinal)
    (recordsBelow : ambient.MemberSubset recordSet domainOrdinal)
    (recordSpec : ∀ point, ambient.mem point recordSet ↔
      ambient.mem point domainOrdinal ∧ Js_record_d cofinalGraph point targetOrdinal)
    (limitDomain : ambient.IsLimitOrdinal domainOrdinal) :
    ∃ enumeration rankHeight,
      ambient.mem enumeration layer ∧ ambient.mem rankHeight layer ∧
      Js_cofinal_map_d enumeration rankHeight targetOrdinal ∧
      ambient.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP zf))
        enumeration rankHeight targetOrdinal ∧
      rankHeight = domainOrdinal := by
  obtain_dep ⟨rankHeight, rankGraph, rankHeightInLayer, rankGraphInLayer, limitRank, _⟩ :=
    js_source_limit_segment_rank_union_of_packet_values_l zf homega smem theory ordinalHeight
      layerValue limitDomain domainInLayer recordsInLayer hF hfn packetValues recordsBelow
  obtain_dep ⟨enumeration, enumerationInLayer, enumerationMap, enumerationSequence, heightEq⟩ :=
    js_jensen_record_strict_order_type_eq_of_rank_l zf ordinalHeight layerValue
      domainInLayer targetInLayer cofinalGraphInLayer recordsInLayer limitTarget
      limitDomain.1 internalCofinality cofinalMap recordsBelow recordSpec limitRank rankGraphInLayer
  exact ⟨enumeration, rankHeight, enumerationInLayer, rankHeightInLayer,
    enumerationMap, enumerationSequence, heightEq⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
