import Conjectures.YesMetaSetTheory.JensenSteelNumberedPowersetReturn.Support.StackSourceRecordRankFamily
import Conjectures.YesMetaSetTheory.JensenSteelNumberedPowersetReturn.Support.StackSourceAmbientCofinality

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}}

section IndexedPackets

variable (Z : M.Models ZF)

/-- 逐索引封套族的弱读法：只要求封套本身在层中，秩证书由封套的成员关系给出。 -/
def Js_source_indexed_packet_rank_values_d
    (layer boundOrdinal recordSet F : M.Domain) : Prop :=
  ∀ β, M.mem β boundOrdinal →
    ∃ E τ r p,
      M.mem p layer ∧ Rd_entry_d β p F ∧
      M.mem E p ∧ M.mem τ p ∧ M.mem r p ∧
      (∀ a, M.mem a E ↔ M.mem a recordSet ∧ M.mem a β) ∧
      M.mem τ boundOrdinal ∧
      Or_subset_rank_d (kp_pair_l (ZF.modelsKP Z)) E τ r

/-- 传递层把弱索引封套族补成 Round 79 消费者要求的完整逐层证书。 -/
theoremₛ js_source_indexed_packet_rank_values_complete_l
    {layer boundOrdinal recordSet F : M.Domain}
    (tr : M.TransitiveSet layer)
    (indexedPackets : Js_source_indexed_packet_rank_values_d Z layer boundOrdinal recordSet F) :
    Js_source_packet_rank_values_d Z layer boundOrdinal recordSet F := by
  intro β hβ
  obtain_dep ⟨E, τ, r, p, hp, hβp, hEp, hτp, hrp, hcut, hτbound, hrank⟩ :=
    indexedPackets β hβ
  exact ⟨E, τ, r, p, tr p hp E hEp, tr p hp τ hτp, tr p hp r hrp, hp,
    hβp, hEp, hτp, hrp, hcut, hτbound, hrank⟩

end IndexedPackets

section PrefixPullbacks

variable (Z : M.Models ZF)

/-- 为最短共尾图的每个真初段构造实际拉回图，并由最短性证明该图的值域有界。 -/
theoremₛ js_source_cofinal_map_prefix_pullback_l
    {ω c X R κ η f : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω X R)
    (hηX : M.mem η X) (hfX : M.mem f X)
    (cf : Js_internal_cofinality_d X κ η)
    (cofinal : Js_cofinal_map_d f κ η) :
    ∀ δ, M.mem δ κ →
      ∃ g, M.mem g X ∧ Fn0_d δ η g ∧
        (∀ i y, Rd_entry_d i y g ↔ M.mem i δ ∧ Rd_entry_d i y f) ∧
        ∃ b, M.mem b η ∧
          ∀ i y, M.mem i δ → Rd_entry_d i y g → y = b ∨ M.mem y b := by
  intro δ hδ
  obtain_dep ⟨g, hgX, hg, edge⟩ :=
    js_source_prefix_graph_l Z hω hX hm theory
      (hX κ cf.member δ hδ) hηX hfX (cf.ordinal.transitive δ hδ) cofinal.1
  refine ⟨g, hgX, hg, edge, ?_⟩
  apply Classical.byContradiction
  intro unbounded
  apply cf.least δ g hδ hgX
  refine ⟨hg, ?_⟩
  intro b hb
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨b', hb', hbb'⟩ := cf.limit.2.2 b hb
  apply unbounded
  refine ⟨b', hb', ?_⟩
  intro i y hi iy
  have hy : M.mem y η := (hg.bound_l iy).2
  rcases cf.limit.1.compare_eq_l Z.1 hy hb' with he | hyb' | hb'y
  · subst y
    exact (no ⟨i, hi, b', hb', iy, hbb'⟩).elim
  · exact Or.inr hyb'
  · exact (no ⟨i, hi, y, hy, iy,
      (cf.limit.1.mem hy).transitive b' hb'y b hbb'⟩).elim

end PrefixPullbacks

section ExternalCofinality

variable (Z : M.Models ZF)

/-- Round 79 的严格记录序型把目标的环境共尾数传回实际输入序数。 -/
theoremₛ js_source_rank_record_ambient_cofinality_l
    {ω code relation predicate height layer domainOrdinal targetOrdinal
      cofinalGraph recordSet W F : M.Domain}
    (homega : M.IsOmega ω)
    (smem : Smem_d (kp_pair_l (ZF.modelsKP Z)) code layer relation)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω layer relation)
    (ordinalHeight : M.IsOrdinal height)
    (layerValue : Ja_value_d predicate height layer)
    (domainInLayer : M.mem domainOrdinal layer)
    (targetInLayer : M.mem targetOrdinal layer)
    (cofinalGraphInLayer : M.mem cofinalGraph layer)
    (recordsInLayer : M.mem recordSet layer)
    (hF : M.mem F layer)
    (hfn : Fn0_d domainOrdinal W F)
    (indexedPackets : Js_source_indexed_packet_rank_values_d Z layer domainOrdinal recordSet F)
    (limitTarget : M.IsLimitOrdinal targetOrdinal)
    (internalCofinality : Js_internal_cofinality_d layer domainOrdinal targetOrdinal)
    (cofinalMap : Js_cofinal_map_d cofinalGraph domainOrdinal targetOrdinal)
    (recordsBelow : M.MemberSubset recordSet domainOrdinal)
    (recordSpec : ∀ point, M.mem point recordSet ↔
      M.mem point domainOrdinal ∧ Js_record_d cofinalGraph point targetOrdinal)
    (limitDomain : M.IsLimitOrdinal domainOrdinal) :
    ∀ τ, M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ targetOrdinal → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ domainOrdinal := by
  have tr : M.TransitiveSet layer := ja_value_trans_l (ZF.models_kpi_l Z) layerValue
  have packetValues : Js_source_packet_rank_values_d Z layer domainOrdinal recordSet F :=
    js_source_indexed_packet_rank_values_complete_l Z tr indexedPackets
  obtain_dep ⟨enumeration, rankHeight, enumerationInLayer, _rankHeightInLayer,
    enumerationMap, _enumerationSequence, heightEq⟩ :=
    js_source_record_strict_order_type_eq_of_packet_values_l Z homega smem theory
      ordinalHeight layerValue domainInLayer targetInLayer cofinalGraphInLayer
      recordsInLayer hF hfn packetValues limitTarget internalCofinality cofinalMap
      recordsBelow recordSpec limitDomain
  have cofinal : Js_cofinal_map_d enumeration domainOrdinal targetOrdinal := by
    rw [← heightEq]
    exact enumerationMap
  have bounded : ∀ δ, M.mem δ domainOrdinal → ∃ β, M.mem β targetOrdinal ∧
      ∀ i y, M.mem i δ → Rd_entry_d i y enumeration → y = β ∨ M.mem y β := by
    intro δ hδ
    obtain_dep ⟨prefixGraph, _prefixInLayer, _prefixFn, prefixEdge, b, hb, hbound⟩ :=
      js_source_cofinal_map_prefix_pullback_l Z homega tr smem theory
        targetInLayer enumerationInLayer internalCofinality cofinal δ hδ
    exact ⟨b, hb, fun i y hi iy =>
      hbound i y hi ((prefixEdge i y).mpr ⟨hi, iy⟩)⟩
  intro τ hτ
  obtain_dep ⟨σ, hσ⟩ := ZF.cofinality_exists_l (kp_pair_l (ZF.modelsKP Z)) Z limitDomain
  have same : σ = τ :=
    js_cofinal_map_ambient_cofinality_eq_l Z limitDomain limitTarget.1 cofinal bounded
      σ τ hσ hτ
  exact same ▸ hσ

/-- 若环境共尾数 `τ` 已禁止出现在输入序数上，则索引限位秩图路线产生严格反制。 -/
theoremₛ js_source_rank_record_forbidden_ambient_cofinality_l
    {ω code relation predicate height layer domainOrdinal targetOrdinal
      cofinalGraph recordSet W F τ : M.Domain}
    (homega : M.IsOmega ω)
    (smem : Smem_d (kp_pair_l (ZF.modelsKP Z)) code layer relation)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω layer relation)
    (ordinalHeight : M.IsOrdinal height)
    (layerValue : Ja_value_d predicate height layer)
    (domainInLayer : M.mem domainOrdinal layer)
    (targetInLayer : M.mem targetOrdinal layer)
    (cofinalGraphInLayer : M.mem cofinalGraph layer)
    (recordsInLayer : M.mem recordSet layer)
    (hF : M.mem F layer)
    (hfn : Fn0_d domainOrdinal W F)
    (indexedPackets : Js_source_indexed_packet_rank_values_d Z layer domainOrdinal recordSet F)
    (limitTarget : M.IsLimitOrdinal targetOrdinal)
    (internalCofinality : Js_internal_cofinality_d layer domainOrdinal targetOrdinal)
    (cofinalMap : Js_cofinal_map_d cofinalGraph domainOrdinal targetOrdinal)
    (recordsBelow : M.MemberSubset recordSet domainOrdinal)
    (recordSpec : ∀ point, M.mem point recordSet ↔
      M.mem point domainOrdinal ∧ Js_record_d cofinalGraph point targetOrdinal)
    (limitDomain : M.IsLimitOrdinal domainOrdinal)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ targetOrdinal)
    (forbidden : ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ domainOrdinal) : False := by
  exact forbidden (js_source_rank_record_ambient_cofinality_l Z homega smem theory
    ordinalHeight layerValue domainInLayer targetInLayer cofinalGraphInLayer
    recordsInLayer hF hfn indexedPackets limitTarget internalCofinality cofinalMap
    recordsBelow recordSpec limitDomain τ ambient)

end ExternalCofinality

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
