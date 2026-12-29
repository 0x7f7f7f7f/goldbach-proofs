import YesMetaZFC.SetTheory.Ideal.Nonstationary

/-! # 4.31 中可数回归序列的编码与 Fodor 薄化

先把每个实际 `ω` 序列编码成一个严格小于其定义域上界的序数，再对计算得到
的回归图使用现有的 `ns_normal_l`。编码覆盖由调用方显式提供；这里不把
`ν^ω` 单射到 `ν` 当作正则不可数性的推论。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 一个回归码行：码小于定义域点，并解码到该点的实际 `ω` 序列。 -/
set_predicate Js_robust_countable_code_row_d / js_robust_countable_code_row_m
    (values decoder ν code) in M :=
  ⟪code ∈ ν ∧ ∃ sequence, rd_entry0_sat_l(ν, sequence, values) ∧
    rd_entry0_sat_l(code, sequence, decoder)⟫

set_predicate Js_robust_countable_least_code_d / js_robust_countable_least_code_m
    (values decoder ν code) in M :=
  ⟪Js_robust_countable_code_row_d(values, decoder, ν, code) ∧
    ∀ c ∈ code, ¬ Js_robust_countable_code_row_d(values, decoder, ν, c)⟫

/-- 从实际回归 `ω` 序列构造编码回归图，并保留精确的序列读回。

`codeCover` 是允许显式给出的初始段编码覆盖：在共同尾数为 `τ` 的点，
每个 `ω → ν` 序列都有小于 `ν` 的码。每个序列选取小于 ν 的最小码。
-/
theoremₛ js_robust_countable_sequence_code_graph_l
    {ω κ Codes Q S T values decoder : M.Domain}
    (hκ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ)
    (hTκ : M.MemberSubset T κ) (hTS : M.MemberSubset T S)
    (hvalues : Fn0_d S Q values) (hdecoder : Fn0_d Codes Q decoder)
    (seqBound : ∀ ν sequence, Rd_entry_d ν sequence values → Fn0_d ω ν sequence)
    (codeCover : ∀ ν sequence, M.mem ν T → Rd_entry_d ν sequence values →
      Fn0_d ω ν sequence → ∃ code, M.mem code ν ∧ Rd_entry_d code sequence decoder) :
    ∃ graph, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) graph T κ ∧
      (∀ ν code, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν code graph ↔
        M.mem ν T ∧ Js_robust_countable_least_code_d values decoder ν code) ∧
      ∀ ν code sequence, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν code graph →
        Rd_entry_d ν sequence values → Rd_entry_d code sequence decoder := by
  obtainₛ graph, hgraph, readGraph :=
    ⟪ν ∈ T ↦ code ∈ κ | Js_robust_countable_least_code_d(values, decoder, ν, code)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total =>
    intro ν hν
    have order := hκ.isCardinal.1.mem (hTκ ν hν)
    obtain_dep ⟨sequence, _, hνsequence⟩ := hvalues.2.1 ν (hTS ν hν)
    obtain_dep ⟨code, hcodeν, hcodesequence⟩ :=
      codeCover ν sequence hν hνsequence (seqBound ν sequence hνsequence)
    obtainₛ allowed, readAllowed := ⟪c ∈ ν | Js_robust_countable_code_row_d(values, decoder, ν, c)⟫ via (ZFC.models_zf_l V)
    have nonempty : ∃ c, M.mem c allowed :=
      ⟨code, (readAllowed code).mpr ⟨hcodeν, hcodeν, sequence, hνsequence, hcodesequence⟩⟩
    obtain_dep ⟨least, hleast, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP (ZFC.models_zf_l V)) nonempty
    obtain ⟨hleastν, hrow⟩ := (readAllowed least).mp hleast
    exact ⟨least, hrow, fun c hc hcode =>
        minimal c ((readAllowed c).mpr ⟨order.transitive least hleastν c hc, hcode⟩) hc⟩
  case unique =>
    intro ν hν a b ha hb
    rcases (hκ.isCardinal.1.mem (hTκ ν hν)).compare_eq_l (ZFC.models_zf_l V).1 ha.1.1 hb.1.1 with eq | ab | ba
    · exact eq
    · exact (hb.2 a ab ha.1).elim
    · exact (ha.2 b ba hb.1).elim
  case bound =>
    intro ν code hν hcode
    exact hκ.isCardinal.1.transitive ν (hTκ ν hν) code hcode.1.1
  refine ⟨graph, hgraph, readGraph, ?_⟩
  intro ν code sequence hgraphrow hνsequence
  obtain_dep ⟨_, sequence', hνsequence', hcodesequence'⟩ :=
    ((readGraph ν code).mp hgraphrow).2.1
  have hsequence : sequence = sequence' :=
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hvalues).1.2 ν sequence sequence' hνsequence hνsequence'
  exact hsequence.symm ▸ hcodesequence'

/-- 在共同尾数大于 `ω` 的 club 限制平稳集上，薄化整个回归 `ω` 序列。

先与调用方给出的 club 相交，再对编码图调用 `ns_normal_l`。返回的平稳纤维
由 Fodor 产生；没有把该纤维或常值序列作为假设。
-/
theoremₛ js_robust_countable_sequence_thinning_l
    {ω κ τ Codes Q S D values decoder : M.Domain}
    (hω : M.IsOmega ω) (ωκ : M.mem ω κ)
    (hκ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ)
    (hτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ) (ωτ : M.mem ω τ)
    (hS : Oc_stationary_d κ S)
    (hcfS : ∀ ν, M.mem ν S → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ ν)
    (hD : Oc_club_d κ D)
    (hvalues : Fn0_d S Q values) (hdecoder : Fn0_d Codes Q decoder)
    (seqBound : ∀ ν sequence, Rd_entry_d ν sequence values → Fn0_d ω ν sequence)
    (codeCover : ∀ ν sequence, M.mem ν κ → M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ ν →
      Fn0_d ω ν sequence → ∃ code, M.mem code ν ∧ Rd_entry_d code sequence decoder) :
    ∃ T code fibre graph,
      Oc_stationary_d κ T ∧ M.MemberSubset T S ∧ M.MemberSubset T D ∧
      M.mem code κ ∧ Oc_stationary_d κ fibre ∧ M.MemberSubset fibre T ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) graph T κ ∧
      (∀ ν candidate, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν candidate graph ↔
        M.mem ν T ∧ Js_robust_countable_least_code_d values decoder ν candidate) ∧
      (∀ ν, M.mem ν fibre → Rd_entry_d ν code graph) ∧
      (∀ ν ξ sequence sequence', M.mem ν fibre → M.mem ξ fibre →
        Rd_entry_d ν sequence values → Rd_entry_d ξ sequence' values →
        sequence = sequence') := by
  obtainₛ T, readT := ⟪ν ∈ S | ν ∈ D⟫ via (ZFC.models_zf_l V)
  have hT : Oc_stationary_d κ T := by
    refine ⟨fun ν hν => hS.1 ν ((readT ν).mp hν).1, fun E hE => ?_⟩
    obtain_dep ⟨H, hH, both⟩ := oc_inter_club_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω ωκ hκ hD hE
    obtain_dep ⟨ν, hνS, hνH⟩ := hS.2 H hH
    exact ⟨ν, (readT ν).mpr ⟨hνS, ((both ν).mp hνH).1⟩, ((both ν).mp hνH).2⟩
  have hTS : M.MemberSubset T S := fun ν hν => ((readT ν).mp hν).1
  have hTD : M.MemberSubset T D := fun ν hν => ((readT ν).mp hν).2
  obtain_dep ⟨graph, hgraph, readGraph, decodeGraph⟩ :=
    js_robust_countable_sequence_code_graph_l V hκ hT.1 hTS hvalues hdecoder seqBound
      (fun ν sequence hν hνsequence hbound =>
        codeCover ν sequence (hT.1 ν hν) (hcfS ν (hTS ν hν)) hbound)
  have hgraph0 : Fn0_d T κ graph := fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hgraph
  obtain_dep ⟨J, hJ⟩ := ns_ideal_exists_l (ZFC.models_zf_l V) κ
  obtain_dep ⟨code, fibre, codeκ, hfibre, readFibre⟩ :=
    ns_normal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) V hω ωκ hκ hJ T graph ((ns_pos_iff_stationary_l hJ T).mpr hT)
      hgraph0 (fun ν candidate _ hνcandidate => ((readGraph ν candidate).mp hνcandidate).2.1.1)
  refine ⟨T, code, fibre, graph, hT, hTS, hTD, codeκ,
    (ns_pos_iff_stationary_l hJ fibre).mp hfibre,
    fun ν hν => ((readFibre ν).mp hν).1, hgraph, readGraph,
    fun ν hν => ((readFibre ν).mp hν).2, ?_⟩
  intro ν ξ sequence sequence' hν hξ hνsequence hξsequence'
  have hνrow := (readFibre ν).mp hν
  have hξrow := (readFibre ξ).mp hξ
  have pairEntry (x y f : M.Domain) : Rd_entry_d x y f ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) x y f := by
    let ρ : Env M 3 := ⟨fun i => [x, y, f].get i, fun _ => x⟩
    exact (rd_entry_sat_l (ZFC.models_zf_l V).1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      (Formula.satisfies_orderedPairMem_iff (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ρ (.bound 0) (.bound 1) (.bound 2))
  have hνgraph := (pairEntry ν code graph).mp hνrow.2
  have hξgraph := (pairEntry ξ code graph).mp hξrow.2
  exact (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hdecoder).1.2 code sequence sequence'
    (decodeGraph ν code sequence hνgraph hνsequence)
    (decodeGraph ξ code sequence' hξgraph hξsequence')

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
