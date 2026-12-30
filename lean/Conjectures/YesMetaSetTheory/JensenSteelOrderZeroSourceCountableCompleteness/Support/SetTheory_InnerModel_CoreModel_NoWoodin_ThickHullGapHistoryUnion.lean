import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapRecursion

/-! # 厚壳遗漏历史的非零短极限装配

本模块从一张对象层历史链分离种子、壳和遗漏点三列，并分别取三张图的
值域并。链图只定义在独立的非零极限共尾索引 `index` 上；每个索引值编码
一个阶段长度及该阶段的三张图。较早索引的阶段长度严格增加，三张图是
较晚阶段的子图，且阶段长度在目标极限 `length` 中共尾。

因此这里不假设任何定义域为 `length` 的函数图，也不假设极限强厚见证。
三张极限图由 `index` 上的投影列取并得到，随后直接交给
`js_thick_hull_limit_gap_of_history_l` 产生极限行。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 一个历史阶段用三层有序对编码 `(stage, G, H, B)`。 -/
def Js_thick_gap_row_d (row stage G H B : M.Domain) : Prop :=
  ∃ tail graphs, KPair_d M row stage tail ∧ KPair_d M tail G graphs ∧
    KPair_d M graphs H B

/-- 三层有序对编码在四个分量上都是单值的。 -/
theoremₛ js_thick_gap_row_unique_l
    {row stage₁ G₁ H₁ B₁ stage₂ G₂ H₂ B₂ : M.Domain}
    (first : Js_thick_gap_row_d row stage₁ G₁ H₁ B₁)
    (second : Js_thick_gap_row_d row stage₂ G₂ H₂ B₂) :
    stage₁ = stage₂ ∧ G₁ = G₂ ∧ H₁ = H₂ ∧ B₁ = B₂ := by
  obtain_dep ⟨tail₁, graphs₁, rowPair₁, graphPair₁, hullPair₁⟩ := first
  obtain_dep ⟨tail₂, graphs₂, rowPair₂, graphPair₂, hullPair₂⟩ := second
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M rowPair₁ rowPair₂
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M graphPair₁ graphPair₂
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M hullPair₁ hullPair₂
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 对象层共尾历史链。`F` 只在 `index` 上定义；其值编码的阶段长度在
    `length` 中共尾，并携带该阶段上的完整历史。 -/
structure Js_thick_gap_history_chain_d
    (I : kpair_convention_l.Interpretation M)
    (ω Ω δ τ X allowed T K Q g index length seedFamily hullFamily gapFamily
      rowFamily graphFamily F : M.Domain) : Prop where
  indexLimit : M.IsLimitOrdinal index
  function : Fn0_d index rowFamily F
  decode : ∀ α row, Rd_entry_d α row F →
    ∃ stage G H B, Js_thick_gap_row_d row stage G H B ∧
      M.mem stage length ∧ M.mem G graphFamily ∧ M.mem H graphFamily ∧
      M.mem B graphFamily ∧
      Js_thick_gap_history_d I ω Ω δ τ X allowed T K Q g stage
        seedFamily hullFamily gapFamily G H B
  extendsHistory : ∀ α β rowα rowβ stageα Gα Hα Bα stageβ Gβ Hβ Bβ,
    M.mem α β → Rd_entry_d α rowα F → Rd_entry_d β rowβ F →
    Js_thick_gap_row_d rowα stageα Gα Hα Bα →
    Js_thick_gap_row_d rowβ stageβ Gβ Hβ Bβ →
    M.mem stageα stageβ ∧ M.MemberSubset Gα Gβ ∧
      M.MemberSubset Hα Hβ ∧ M.MemberSubset Bα Bβ
  cofinal : ∀ x, M.mem x length →
    ∃ α row stage G H B, Rd_entry_d α row F ∧
      Js_thick_gap_row_d row stage G H B ∧ M.mem x stage

private set_predicate Js_thick_gap_seed_column_d / js_thick_gap_seed_column_m
    (F graphFamily α G) in M :=
  ⟪∃ row tail graphs stage H B, rd_entry0_sat_l(α, row, F) ∧
    kpair0_sat_l(row, stage, tail) ∧ kpair0_sat_l(tail, G, graphs) ∧
    kpair0_sat_l(graphs, H, B) ∧ G ∈ graphFamily⟫

private set_predicate Js_thick_gap_hull_column_d / js_thick_gap_hull_column_m
    (F graphFamily α H) in M :=
  ⟪∃ row tail graphs stage G B, rd_entry0_sat_l(α, row, F) ∧
    kpair0_sat_l(row, stage, tail) ∧ kpair0_sat_l(tail, G, graphs) ∧
    kpair0_sat_l(graphs, H, B) ∧ H ∈ graphFamily⟫

private set_predicate Js_thick_gap_gap_column_d / js_thick_gap_gap_column_m
    (F graphFamily α B) in M :=
  ⟪∃ row tail graphs stage G H, rd_entry0_sat_l(α, row, F) ∧
    kpair0_sat_l(row, stage, tail) ∧ kpair0_sat_l(tail, G, graphs) ∧
    kpair0_sat_l(graphs, H, B) ∧ B ∈ graphFamily⟫

/-- 从同一张编码历史链实际分离三张阶段图列；列图只定义在 `index` 上。 -/
private theoremₛ js_thick_gap_history_columns_l
    {ω Ω δ τ X allowed T K Q g index length seedFamily hullFamily gapFamily
      rowFamily graphFamily F : M.Domain}
    (chain : Js_thick_gap_history_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g index length
      seedFamily hullFamily gapFamily rowFamily graphFamily F) :
    ∃ FG FH FB, Fn0_d index graphFamily FG ∧ Fn0_d index graphFamily FH ∧
      Fn0_d index graphFamily FB ∧
      (∀ α G, Rd_entry_d α G FG ↔
        M.mem α index ∧ Js_thick_gap_seed_column_d F graphFamily α G) ∧
      (∀ α H, Rd_entry_d α H FH ↔
        M.mem α index ∧ Js_thick_gap_hull_column_d F graphFamily α H) ∧
      ∀ α B, Rd_entry_d α B FB ↔
        M.mem α index ∧ Js_thick_gap_gap_column_d F graphFamily α B := by
  obtainₛ FG, fG, readG := ⟪α ∈ index ↦ G ∈ graphFamily |
    Js_thick_gap_seed_column_d(F, graphFamily, α, G)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total =>
    intro α hα
    obtain_dep ⟨row, _, hrow⟩ := chain.function.2.1 α hα
    obtain_dep ⟨stage, G, H, B, code, _, Gmem, _, _, _⟩ := chain.decode α row hrow
    obtain_dep ⟨tail, graphs, rowPair, graphPair, hullPair⟩ := code
    exact ⟨G, ⟨row, tail, graphs, stage, H, B, hrow, rowPair, graphPair, hullPair,
      Gmem⟩⟩
  case unique =>
    intro α _ x y first second
    obtain_dep ⟨row₁, tail₁, graphs₁, stage₁, H₁, B₁, hrow₁,
      rowPair₁, graphPair₁, hullPair₁, _⟩ := first
    obtain_dep ⟨row₂, tail₂, graphs₂, stage₂, H₂, B₂, hrow₂,
      rowPair₂, graphPair₂, hullPair₂, _⟩ := second
    have same := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) chain.function).1.2 α row₁ row₂ hrow₁ hrow₂
    subst row₂
    have firstCode : Js_thick_gap_row_d row₁ stage₁ x H₁ B₁ :=
      ⟨tail₁, graphs₁, rowPair₁, graphPair₁, hullPair₁⟩
    have secondCode : Js_thick_gap_row_d row₁ stage₂ y H₂ B₂ :=
      ⟨tail₂, graphs₂, rowPair₂, graphPair₂, hullPair₂⟩
    exact (js_thick_gap_row_unique_l firstCode secondCode).2.1
  case bound =>
    intro α G _ column
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, Gmem⟩ := column
    exact Gmem
  obtainₛ FH, fH, readH := ⟪α ∈ index ↦ H ∈ graphFamily |
    Js_thick_gap_hull_column_d(F, graphFamily, α, H)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total =>
    intro α hα
    obtain_dep ⟨row, _, hrow⟩ := chain.function.2.1 α hα
    obtain_dep ⟨stage, G, H, B, code, _, _, Hmem, _, _⟩ := chain.decode α row hrow
    obtain_dep ⟨tail, graphs, rowPair, graphPair, hullPair⟩ := code
    exact ⟨H, ⟨row, tail, graphs, stage, G, B, hrow, rowPair, graphPair, hullPair,
      Hmem⟩⟩
  case unique =>
    intro α _ x y first second
    obtain_dep ⟨row₁, tail₁, graphs₁, stage₁, G₁, B₁, hrow₁,
      rowPair₁, graphPair₁, hullPair₁, _⟩ := first
    obtain_dep ⟨row₂, tail₂, graphs₂, stage₂, G₂, B₂, hrow₂,
      rowPair₂, graphPair₂, hullPair₂, _⟩ := second
    have same := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) chain.function).1.2 α row₁ row₂ hrow₁ hrow₂
    subst row₂
    have firstCode : Js_thick_gap_row_d row₁ stage₁ G₁ x B₁ :=
      ⟨tail₁, graphs₁, rowPair₁, graphPair₁, hullPair₁⟩
    have secondCode : Js_thick_gap_row_d row₁ stage₂ G₂ y B₂ :=
      ⟨tail₂, graphs₂, rowPair₂, graphPair₂, hullPair₂⟩
    exact (js_thick_gap_row_unique_l firstCode secondCode).2.2.1
  case bound =>
    intro α H _ column
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, Hmem⟩ := column
    exact Hmem
  obtainₛ FB, fB, readB := ⟪α ∈ index ↦ B ∈ graphFamily |
    Js_thick_gap_gap_column_d(F, graphFamily, α, B)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total =>
    intro α hα
    obtain_dep ⟨row, _, hrow⟩ := chain.function.2.1 α hα
    obtain_dep ⟨stage, G, H, B, code, _, _, _, Bmem, _⟩ := chain.decode α row hrow
    obtain_dep ⟨tail, graphs, rowPair, graphPair, hullPair⟩ := code
    exact ⟨B, ⟨row, tail, graphs, stage, G, H, hrow, rowPair, graphPair, hullPair,
      Bmem⟩⟩
  case unique =>
    intro α _ x y first second
    obtain_dep ⟨row₁, tail₁, graphs₁, stage₁, G₁, H₁, hrow₁,
      rowPair₁, graphPair₁, hullPair₁, _⟩ := first
    obtain_dep ⟨row₂, tail₂, graphs₂, stage₂, G₂, H₂, hrow₂,
      rowPair₂, graphPair₂, hullPair₂, _⟩ := second
    have same := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) chain.function).1.2 α row₁ row₂ hrow₁ hrow₂
    subst row₂
    have firstCode : Js_thick_gap_row_d row₁ stage₁ G₁ H₁ x :=
      ⟨tail₁, graphs₁, rowPair₁, graphPair₁, hullPair₁⟩
    have secondCode : Js_thick_gap_row_d row₁ stage₂ G₂ H₂ y :=
      ⟨tail₂, graphs₂, rowPair₂, graphPair₂, hullPair₂⟩
    exact (js_thick_gap_row_unique_l firstCode secondCode).2.2.2
  case bound =>
    intro α B _ column
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, Bmem⟩ := column
    exact Bmem
  exact ⟨FG, FH, FB, fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) fG, fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) fH,
    fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) fB, readG, readH, readB⟩

/-- 函数图值域的并是模型中的实际集合；其条目恰来自某个阶段图。 -/
theoremₛ js_graph_range_union_l
    {index family F : M.Domain} (function : Fn0_d index family F)
    (stageRelation : ∀ α graph, Rd_entry_d α graph F → M.IsSetRelation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) graph) :
    ∃ U, M.IsSetRelation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) U ∧
      ∀ i x, Rd_entry_d i x U ↔
        ∃ α graph, Rd_entry_d α graph F ∧ Rd_entry_d i x graph := by
  have column := fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) function
  obtainₛ D, ran := ⟪ranₛ(F)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) via column
  obtainₛ U, un := ⟪⋃D⟫
  have value i x : Rd_entry_d i x U ↔
      ∃ α graph, Rd_entry_d α graph F ∧ Rd_entry_d i x graph := by
    constructor
    · rintro ⟨pairCode, pair, pairMem⟩
      obtain_dep ⟨graph, graphMem, entryMem⟩ := (un pairCode).mp pairMem
      obtain_dep ⟨α, row⟩ := (ran graph).mp graphMem
      exact ⟨α, graph, row, ⟨pairCode, pair, entryMem⟩⟩
    · rintro ⟨α, graph, row, ⟨pairCode, pair, entryMem⟩⟩
      exact ⟨pairCode, pair, (un pairCode).mpr
        ⟨graph, (ran graph).mpr ⟨α, row⟩, entryMem⟩⟩
  refine ⟨U, ?_, value⟩
  intro pairCode pairMem
  obtain_dep ⟨graph, graphMem, entryMem⟩ := (un pairCode).mp pairMem
  obtain_dep ⟨α, row⟩ := (ran graph).mp graphMem
  exact stageRelation α graph row pairCode entryMem

/-- 非零极限中的任意两个索引都有一个严格更晚的公共索引。 -/
theoremₛ js_limit_above_two_l (hExt : Extensional M) {index α β : M.Domain}
    (limit : M.IsLimitOrdinal index) (hα : M.mem α index) (hβ : M.mem β index) :
    ∃ γ, M.mem γ index ∧ M.mem α γ ∧ M.mem β γ := by
  obtain_dep ⟨α', hα', αα'⟩ := limit.2.2 α hα
  obtain_dep ⟨β', hβ', ββ'⟩ := limit.2.2 β hβ
  rcases limit.1.compare_eq_l hExt hα' hβ' with eq | α'β' | β'α'
  · subst β'
    exact ⟨α', hα', αα', ββ'⟩
  · have β'Ordinal : M.IsOrdinal β' := limit.1.mem hβ'
    exact ⟨β', hβ', β'Ordinal.transitive α' α'β' α αα', ββ'⟩
  · have α'Ordinal : M.IsOrdinal α' := limit.1.mem hα'
    exact ⟨α', hα', αα', α'Ordinal.transitive β' β'α' β ββ'⟩

/-- 图的成员关系沿子图关系保留同一条目。 -/
theoremₛ js_rd_entry_subset_l {A B i x : M.Domain}
    (subset : M.MemberSubset A B) (row : Rd_entry_d i x A) :
    Rd_entry_d i x B := by
  obtain_dep ⟨pairCode, pair, pairMem⟩ := row
  exact ⟨pairCode, pair, subset pairCode pairMem⟩

/-- 索引阶段图的并在整个目标序数上有定义，并保持函数性与目标值域。
    `coverage` 与 `merge` 都由对象层共尾历史链给出，不要求投影列在
    目标序数上有定义。 -/
theoremₛ js_thick_gap_graph_union_l (V : M.Models ZFC)
    {index length graphFamily target projection : M.Domain}
    (lengthOrdinal : M.IsOrdinal length)
    (column : Fn0_d index graphFamily projection)
    (stage : ∀ α graph, Rd_entry_d α graph projection →
      ∃ stageLength, M.mem stageLength length ∧ Fn0_d stageLength target graph)
    (coverage : ∀ i, M.mem i length →
      ∃ α graph, Rd_entry_d α graph projection ∧
        ∃ stageLength, M.mem i stageLength ∧ M.mem stageLength length ∧
          Fn0_d stageLength target graph)
    (merge : ∀ α β graphα graphβ, Rd_entry_d α graphα projection →
      Rd_entry_d β graphβ projection →
      ∃ γ graphγ, Rd_entry_d γ graphγ projection ∧
        M.MemberSubset graphα graphγ ∧ M.MemberSubset graphβ graphγ) :
    ∃ graph, Fn0_d length target graph ∧
      ∀ i x, Rd_entry_d i x graph ↔
        ∃ α stageGraph, Rd_entry_d α stageGraph projection ∧
          Rd_entry_d i x stageGraph := by
  obtain_dep ⟨graph, relation, value⟩ := js_graph_range_union_l V column (fun α graph row => by
    obtain_dep ⟨_, _, stageFunction⟩ := stage α graph row
    exact (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) stageFunction).1.1)
  have domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) length graph := by
    intro i
    constructor
    · intro hi
      obtain_dep ⟨α, stageGraph, hαGraph, stageLength, iStage, stageLengthMem,
        stageFunction⟩ := coverage i hi
      obtain_dep ⟨x, _, hix⟩ := stageFunction.2.1 i iStage
      exact ⟨x, (value i x).mpr ⟨α, stageGraph, hαGraph, hix⟩⟩
    · rintro ⟨x, hix⟩
      obtain_dep ⟨α, stageGraph, hαGraph, hxGraph⟩ := (value i x).mp hix
      obtain_dep ⟨stageLength, stageLengthMem, stageFunction⟩ := stage α stageGraph hαGraph
      have iStage : M.mem i stageLength :=
        (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) stageFunction).input_mem_of_pairMember hxGraph
      exact lengthOrdinal.transitive stageLength stageLengthMem i iStage
  have function : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) graph length target := by
    refine ⟨⟨relation, ?_⟩, domain, ?_⟩
    · intro i a b rowA rowB
      obtain_dep ⟨α, graphα, hαGraphα, rowAα⟩ := (value i a).mp rowA
      obtain_dep ⟨β, graphβ, hβGraphβ, rowBβ⟩ := (value i b).mp rowB
      obtain_dep ⟨γ, graphγ, hγGraphγ, subα, subβ⟩ :=
        merge α β graphα graphβ hαGraphα hβGraphβ
      have rowAγ : Rd_entry_d i a graphγ := js_rd_entry_subset_l subα rowAα
      have rowBγ : Rd_entry_d i b graphγ := js_rd_entry_subset_l subβ rowBβ
      obtain_dep ⟨stageLength, _, stageFunction⟩ := stage γ graphγ hγGraphγ
      exact (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) stageFunction).1.2 i a b rowAγ rowBγ
    · intro i hi
      obtain_dep ⟨x, hix⟩ := (domain i).mp hi
      obtain_dep ⟨α, stageGraph, hαGraph, hxGraph⟩ := (value i x).mp hix
      obtain_dep ⟨stageLength, _, stageFunction⟩ := stage α stageGraph hαGraph
      exact ⟨x, (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) stageFunction).output_mem_of_pairMember hxGraph, hix⟩
  exact ⟨graph, fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) function, value⟩

/-- 在非零极限处从单张共尾编码历史链装配完整历史。三张并图的条目都可
    直接回读为某个编码阶段中的原条目；链图本身不以 `length` 为定义域。 -/
theoremₛ js_thick_gap_history_limit_l
    {ω Ω δ τ X allowed T K Q g index length seedFamily hullFamily gapFamily
      rowFamily graphFamily F : M.Domain}
    (chain : Js_thick_gap_history_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g index length
      seedFamily hullFamily gapFamily rowFamily graphFamily F)
    (limit : M.IsLimitOrdinal length) :
    ∃ G H B, Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
        seedFamily hullFamily gapFamily G H B ∧
      (∀ i x, Rd_entry_d i x G ↔
        ∃ α row stage Gη Hη Bη, Rd_entry_d α row F ∧
          Js_thick_gap_row_d row stage Gη Hη Bη ∧ M.mem Gη graphFamily ∧
          Rd_entry_d i x Gη) ∧
      (∀ i x, Rd_entry_d i x H ↔
        ∃ α row stage Gη Hη Bη, Rd_entry_d α row F ∧
          Js_thick_gap_row_d row stage Gη Hη Bη ∧ M.mem Hη graphFamily ∧
          Rd_entry_d i x Hη) ∧
      ∀ i x, Rd_entry_d i x B ↔
        ∃ α row stage Gη Hη Bη, Rd_entry_d α row F ∧
          Js_thick_gap_row_d row stage Gη Hη Bη ∧ M.mem Bη graphFamily ∧
          Rd_entry_d i x Bη := by
  obtain_dep ⟨FG, FH, FB, hFG, hFH, hFB, readFG, readFH, readFB⟩ :=
    js_thick_gap_history_columns_l V chain
  have seedStage α Gα (hαG : Rd_entry_d α Gα FG) :
      ∃ stage, M.mem stage length ∧ Fn0_d stage seedFamily Gα := by
    obtain_dep ⟨_, row, tail, graphs, stage, Hα, Bα, hrow, rowPair, graphPair,
      hullPair, _⟩ := (readFG α Gα).mp hαG
    obtain_dep ⟨stage', G', H', B', code', stageMem, _, _, _, history⟩ :=
      chain.decode α row hrow
    obtain ⟨eqStage, eqSeed, eqHull, eqGap⟩ := js_thick_gap_row_unique_l code'
      ⟨tail, graphs, rowPair, graphPair, hullPair⟩
    subst stage' G' H' B'
    exact ⟨stage, stageMem, history.seeds⟩
  have hullStage α Hα (hαH : Rd_entry_d α Hα FH) :
      ∃ stage, M.mem stage length ∧ Fn0_d stage hullFamily Hα := by
    obtain_dep ⟨_, row, tail, graphs, stage, Gα, Bα, hrow, rowPair, graphPair,
      hullPair, _⟩ := (readFH α Hα).mp hαH
    obtain_dep ⟨stage', G', H', B', code', stageMem, _, _, _, history⟩ :=
      chain.decode α row hrow
    obtain ⟨eqStage, eqSeed, eqHull, eqGap⟩ := js_thick_gap_row_unique_l code'
      ⟨tail, graphs, rowPair, graphPair, hullPair⟩
    subst stage' G' H' B'
    exact ⟨stage, stageMem, history.hulls⟩
  have gapStage α Bα (hαB : Rd_entry_d α Bα FB) :
      ∃ stage, M.mem stage length ∧ Fn0_d stage gapFamily Bα := by
    obtain_dep ⟨_, row, tail, graphs, stage, Gα, Hα, hrow, rowPair, graphPair,
      hullPair, _⟩ := (readFB α Bα).mp hαB
    obtain_dep ⟨stage', G', H', B', code', stageMem, _, _, _, history⟩ :=
      chain.decode α row hrow
    obtain ⟨eqStage, eqSeed, eqHull, eqGap⟩ := js_thick_gap_row_unique_l code'
      ⟨tail, graphs, rowPair, graphPair, hullPair⟩
    subst stage' G' H' B'
    exact ⟨stage, stageMem, history.gaps⟩
  have seedCoverage i (hi : M.mem i length) :
      ∃ α Gη, Rd_entry_d α Gη FG ∧
        ∃ stage, M.mem i stage ∧ M.mem stage length ∧ Fn0_d stage seedFamily Gη := by
    obtain_dep ⟨α, row, stage, Gη, Hη, Bη, hrow, code, iStage⟩ := chain.cofinal i hi
    obtain_dep ⟨tail, graphs, rowPair, graphPair, hullPair⟩ := code
    obtain_dep ⟨stage', G', H', B', code', stageMem, Gηmem, _, _, history⟩ :=
      chain.decode α row hrow
    obtain ⟨eqStage, eqSeed, eqHull, eqGap⟩ := js_thick_gap_row_unique_l code'
      ⟨tail, graphs, rowPair, graphPair, hullPair⟩
    subst stage' G' H' B'
    have hα : M.mem α index :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) chain.function).input_mem_of_pairMember hrow
    have hαGη : Rd_entry_d α Gη FG := (readFG α Gη).mpr
      ⟨hα, ⟨row, tail, graphs, stage, Hη, Bη, hrow, rowPair, graphPair, hullPair,
        Gηmem⟩⟩
    exact ⟨α, Gη, hαGη, stage, iStage, stageMem, history.seeds⟩
  have hullCoverage i (hi : M.mem i length) :
      ∃ α Hη, Rd_entry_d α Hη FH ∧
        ∃ stage, M.mem i stage ∧ M.mem stage length ∧ Fn0_d stage hullFamily Hη := by
    obtain_dep ⟨α, row, stage, Gη, Hη, Bη, hrow, code, iStage⟩ := chain.cofinal i hi
    obtain_dep ⟨tail, graphs, rowPair, graphPair, hullPair⟩ := code
    obtain_dep ⟨stage', G', H', B', code', stageMem, _, Hηmem, _, history⟩ :=
      chain.decode α row hrow
    obtain ⟨eqStage, eqSeed, eqHull, eqGap⟩ := js_thick_gap_row_unique_l code'
      ⟨tail, graphs, rowPair, graphPair, hullPair⟩
    subst stage' G' H' B'
    have hα : M.mem α index :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) chain.function).input_mem_of_pairMember hrow
    have hαHη : Rd_entry_d α Hη FH := (readFH α Hη).mpr
      ⟨hα, ⟨row, tail, graphs, stage, Gη, Bη, hrow, rowPair, graphPair, hullPair,
        Hηmem⟩⟩
    exact ⟨α, Hη, hαHη, stage, iStage, stageMem, history.hulls⟩
  have gapCoverage i (hi : M.mem i length) :
      ∃ α Bη, Rd_entry_d α Bη FB ∧
        ∃ stage, M.mem i stage ∧ M.mem stage length ∧ Fn0_d stage gapFamily Bη := by
    obtain_dep ⟨α, row, stage, Gη, Hη, Bη, hrow, code, iStage⟩ := chain.cofinal i hi
    obtain_dep ⟨tail, graphs, rowPair, graphPair, hullPair⟩ := code
    obtain_dep ⟨stage', G', H', B', code', stageMem, _, _, Bηmem, history⟩ :=
      chain.decode α row hrow
    obtain ⟨eqStage, eqSeed, eqHull, eqGap⟩ := js_thick_gap_row_unique_l code'
      ⟨tail, graphs, rowPair, graphPair, hullPair⟩
    subst stage' G' H' B'
    have hα : M.mem α index :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) chain.function).input_mem_of_pairMember hrow
    have hαBη : Rd_entry_d α Bη FB := (readFB α Bη).mpr
      ⟨hα, ⟨row, tail, graphs, stage, Gη, Hη, hrow, rowPair, graphPair, hullPair,
        Bηmem⟩⟩
    exact ⟨α, Bη, hαBη, stage, iStage, stageMem, history.gaps⟩
  have seedMerge α β Gα Gβ (hαG : Rd_entry_d α Gα FG)
      (hβG : Rd_entry_d β Gβ FG) :
      ∃ γ Gγ, Rd_entry_d γ Gγ FG ∧
        M.MemberSubset Gα Gγ ∧ M.MemberSubset Gβ Gγ := by
    obtain_dep ⟨hα, rowα, tailα, graphsα, stageα, Hα, Bα, hrowα, rowPairα,
      graphPairα, hullPairα, _⟩ := (readFG α Gα).mp hαG
    obtain_dep ⟨hβ, rowβ, tailβ, graphsβ, stageβ, Hβ, Bβ, hrowβ, rowPairβ,
      graphPairβ, hullPairβ, _⟩ := (readFG β Gβ).mp hβG
    obtain_dep ⟨γ, hγ, αγ, βγ⟩ := js_limit_above_two_l V.1 chain.indexLimit hα hβ
    obtain_dep ⟨rowγ, _, hrowγ⟩ := chain.function.2.1 γ hγ
    obtain_dep ⟨stageγ, Gγ, Hγ, Bγ, codeγ, _, Gγmem, _, _, _⟩ :=
      chain.decode γ rowγ hrowγ
    obtain_dep ⟨tailγ, graphsγ, rowPairγ, graphPairγ, hullPairγ⟩ := codeγ
    have codeγ' : Js_thick_gap_row_d rowγ stageγ Gγ Hγ Bγ :=
      ⟨tailγ, graphsγ, rowPairγ, graphPairγ, hullPairγ⟩
    have hγGγ : Rd_entry_d γ Gγ FG := (readFG γ Gγ).mpr
      ⟨hγ, ⟨rowγ, tailγ, graphsγ, stageγ, Hγ, Bγ, hrowγ, rowPairγ, graphPairγ,
        hullPairγ, Gγmem⟩⟩
    have prefixα := chain.extendsHistory α γ rowα rowγ stageα Gα Hα Bα stageγ Gγ Hγ Bγ αγ
      hrowα hrowγ ⟨tailα, graphsα, rowPairα, graphPairα, hullPairα⟩ codeγ'
    have prefixβ := chain.extendsHistory β γ rowβ rowγ stageβ Gβ Hβ Bβ stageγ Gγ Hγ Bγ βγ
      hrowβ hrowγ ⟨tailβ, graphsβ, rowPairβ, graphPairβ, hullPairβ⟩ codeγ'
    exact ⟨γ, Gγ, hγGγ, prefixα.2.1, prefixβ.2.1⟩
  have hullMerge α β Hα Hβ (hαH : Rd_entry_d α Hα FH)
      (hβH : Rd_entry_d β Hβ FH) :
      ∃ γ Hγ, Rd_entry_d γ Hγ FH ∧
        M.MemberSubset Hα Hγ ∧ M.MemberSubset Hβ Hγ := by
    obtain_dep ⟨hα, rowα, tailα, graphsα, stageα, Gα, Bα, hrowα, rowPairα,
      graphPairα, hullPairα, _⟩ := (readFH α Hα).mp hαH
    obtain_dep ⟨hβ, rowβ, tailβ, graphsβ, stageβ, Gβ, Bβ, hrowβ, rowPairβ,
      graphPairβ, hullPairβ, _⟩ := (readFH β Hβ).mp hβH
    obtain_dep ⟨γ, hγ, αγ, βγ⟩ := js_limit_above_two_l V.1 chain.indexLimit hα hβ
    obtain_dep ⟨rowγ, _, hrowγ⟩ := chain.function.2.1 γ hγ
    obtain_dep ⟨stageγ, Gγ, Hγ, Bγ, codeγ, _, _, Hγmem, _, _⟩ :=
      chain.decode γ rowγ hrowγ
    obtain_dep ⟨tailγ, graphsγ, rowPairγ, graphPairγ, hullPairγ⟩ := codeγ
    have codeγ' : Js_thick_gap_row_d rowγ stageγ Gγ Hγ Bγ :=
      ⟨tailγ, graphsγ, rowPairγ, graphPairγ, hullPairγ⟩
    have hγHγ : Rd_entry_d γ Hγ FH := (readFH γ Hγ).mpr
      ⟨hγ, ⟨rowγ, tailγ, graphsγ, stageγ, Gγ, Bγ, hrowγ, rowPairγ, graphPairγ,
        hullPairγ, Hγmem⟩⟩
    have prefixα := chain.extendsHistory α γ rowα rowγ stageα Gα Hα Bα stageγ Gγ Hγ Bγ αγ
      hrowα hrowγ ⟨tailα, graphsα, rowPairα, graphPairα, hullPairα⟩ codeγ'
    have prefixβ := chain.extendsHistory β γ rowβ rowγ stageβ Gβ Hβ Bβ stageγ Gγ Hγ Bγ βγ
      hrowβ hrowγ ⟨tailβ, graphsβ, rowPairβ, graphPairβ, hullPairβ⟩ codeγ'
    exact ⟨γ, Hγ, hγHγ, prefixα.2.2.1, prefixβ.2.2.1⟩
  have gapMerge α β Bα Bβ (hαB : Rd_entry_d α Bα FB)
      (hβB : Rd_entry_d β Bβ FB) :
      ∃ γ Bγ, Rd_entry_d γ Bγ FB ∧
        M.MemberSubset Bα Bγ ∧ M.MemberSubset Bβ Bγ := by
    obtain_dep ⟨hα, rowα, tailα, graphsα, stageα, Gα, Hα, hrowα, rowPairα,
      graphPairα, hullPairα, _⟩ := (readFB α Bα).mp hαB
    obtain_dep ⟨hβ, rowβ, tailβ, graphsβ, stageβ, Gβ, Hβ, hrowβ, rowPairβ,
      graphPairβ, hullPairβ, _⟩ := (readFB β Bβ).mp hβB
    obtain_dep ⟨γ, hγ, αγ, βγ⟩ := js_limit_above_two_l V.1 chain.indexLimit hα hβ
    obtain_dep ⟨rowγ, _, hrowγ⟩ := chain.function.2.1 γ hγ
    obtain_dep ⟨stageγ, Gγ, Hγ, Bγ, codeγ, _, _, _, Bγmem, _⟩ :=
      chain.decode γ rowγ hrowγ
    obtain_dep ⟨tailγ, graphsγ, rowPairγ, graphPairγ, hullPairγ⟩ := codeγ
    have codeγ' : Js_thick_gap_row_d rowγ stageγ Gγ Hγ Bγ :=
      ⟨tailγ, graphsγ, rowPairγ, graphPairγ, hullPairγ⟩
    have hγBγ : Rd_entry_d γ Bγ FB := (readFB γ Bγ).mpr
      ⟨hγ, ⟨rowγ, tailγ, graphsγ, stageγ, Gγ, Hγ, hrowγ, rowPairγ, graphPairγ,
        hullPairγ, Bγmem⟩⟩
    have prefixα := chain.extendsHistory α γ rowα rowγ stageα Gα Hα Bα stageγ Gγ Hγ Bγ αγ
      hrowα hrowγ ⟨tailα, graphsα, rowPairα, graphPairα, hullPairα⟩ codeγ'
    have prefixβ := chain.extendsHistory β γ rowβ rowγ stageβ Gβ Hβ Bβ stageγ Gγ Hγ Bγ βγ
      hrowβ hrowγ ⟨tailβ, graphsβ, rowPairβ, graphPairβ, hullPairβ⟩ codeγ'
    exact ⟨γ, Bγ, hγBγ, prefixα.2.2.2, prefixβ.2.2.2⟩
  obtain_dep ⟨G, hG, valueG⟩ :=
    js_thick_gap_graph_union_l V limit.1 hFG seedStage seedCoverage seedMerge
  obtain_dep ⟨H, hH, valueH⟩ :=
    js_thick_gap_graph_union_l V limit.1 hFH hullStage hullCoverage hullMerge
  obtain_dep ⟨B, hB, valueB⟩ :=
    js_thick_gap_graph_union_l V limit.1 hFB gapStage gapCoverage gapMerge
  have readG i x : Rd_entry_d i x G ↔
      ∃ α row stage Gη Hη Bη, Rd_entry_d α row F ∧
        Js_thick_gap_row_d row stage Gη Hη Bη ∧ M.mem Gη graphFamily ∧
        Rd_entry_d i x Gη := by
    constructor
    · intro entry
      obtain_dep ⟨α, Gη, hαGη, hx⟩ := (valueG i x).mp entry
      obtain_dep ⟨_, row, tail, graphs, stage, Hη, Bη, hrow, rowPair, graphPair,
        hullPair, Gηmem⟩ := (readFG α Gη).mp hαGη
      exact ⟨α, row, stage, Gη, Hη, Bη, hrow,
        ⟨tail, graphs, rowPair, graphPair, hullPair⟩, Gηmem, hx⟩
    · rintro ⟨α, row, stage, Gη, Hη, Bη, hrow, code, Gηmem, hx⟩
      obtain_dep ⟨tail, graphs, rowPair, graphPair, hullPair⟩ := code
      have hα : M.mem α index :=
        (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) chain.function).input_mem_of_pairMember hrow
      have hαGη : Rd_entry_d α Gη FG := (readFG α Gη).mpr
        ⟨hα, ⟨row, tail, graphs, stage, Hη, Bη, hrow, rowPair, graphPair, hullPair,
          Gηmem⟩⟩
      exact (valueG i x).mpr ⟨α, Gη, hαGη, hx⟩
  have readH i x : Rd_entry_d i x H ↔
      ∃ α row stage Gη Hη Bη, Rd_entry_d α row F ∧
        Js_thick_gap_row_d row stage Gη Hη Bη ∧ M.mem Hη graphFamily ∧
        Rd_entry_d i x Hη := by
    constructor
    · intro entry
      obtain_dep ⟨α, Hη, hαHη, hx⟩ := (valueH i x).mp entry
      obtain_dep ⟨_, row, tail, graphs, stage, Gη, Bη, hrow, rowPair, graphPair,
        hullPair, Hηmem⟩ := (readFH α Hη).mp hαHη
      exact ⟨α, row, stage, Gη, Hη, Bη, hrow,
        ⟨tail, graphs, rowPair, graphPair, hullPair⟩, Hηmem, hx⟩
    · rintro ⟨α, row, stage, Gη, Hη, Bη, hrow, code, Hηmem, hx⟩
      obtain_dep ⟨tail, graphs, rowPair, graphPair, hullPair⟩ := code
      have hα : M.mem α index :=
        (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) chain.function).input_mem_of_pairMember hrow
      have hαHη : Rd_entry_d α Hη FH := (readFH α Hη).mpr
        ⟨hα, ⟨row, tail, graphs, stage, Gη, Bη, hrow, rowPair, graphPair, hullPair,
          Hηmem⟩⟩
      exact (valueH i x).mpr ⟨α, Hη, hαHη, hx⟩
  have readB i x : Rd_entry_d i x B ↔
      ∃ α row stage Gη Hη Bη, Rd_entry_d α row F ∧
        Js_thick_gap_row_d row stage Gη Hη Bη ∧ M.mem Bη graphFamily ∧
        Rd_entry_d i x Bη := by
    constructor
    · intro entry
      obtain_dep ⟨α, Bη, hαBη, hx⟩ := (valueB i x).mp entry
      obtain_dep ⟨_, row, tail, graphs, stage, Gη, Hη, hrow, rowPair, graphPair,
        hullPair, Bηmem⟩ := (readFB α Bη).mp hαBη
      exact ⟨α, row, stage, Gη, Hη, Bη, hrow,
        ⟨tail, graphs, rowPair, graphPair, hullPair⟩, Bηmem, hx⟩
    · rintro ⟨α, row, stage, Gη, Hη, Bη, hrow, code, Bηmem, hx⟩
      obtain_dep ⟨tail, graphs, rowPair, graphPair, hullPair⟩ := code
      have hα : M.mem α index :=
        (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) chain.function).input_mem_of_pairMember hrow
      have hαBη : Rd_entry_d α Bη FB := (readFB α Bη).mpr
        ⟨hα, ⟨row, tail, graphs, stage, Gη, Hη, hrow, rowPair, graphPair, hullPair,
          Bηmem⟩⟩
      exact (valueB i x).mpr ⟨α, Bη, hαBη, hx⟩
  refine ⟨G, H, B, ?_, readG, readH, readB⟩
  refine {
    lengthOrdinal := limit.1
    seeds := hG
    hulls := hH
    gaps := hB
    strong := ?_
    oldHulls := ?_
    firstGaps := ?_
    increasing := ?_
    cofinal := ?_ }
  · intro i A rowA
    obtain_dep ⟨α, rowα, stageα, Gα, Hα, Bα, hrowα, codeα, _, hAα⟩ :=
      (readG i A).mp rowA
    have hα : M.mem α index :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) chain.function).input_mem_of_pairMember hrowα
    obtain_dep ⟨γ, hγ, αγ⟩ := chain.indexLimit.2.2 α hα
    obtain_dep ⟨rowγ, _, hrowγ⟩ := chain.function.2.1 γ hγ
    obtain_dep ⟨stageγ, Gγ, Hγ, Bγ, codeγ, _, _, _, _, historyγ⟩ :=
      chain.decode γ rowγ hrowγ
    have subG : M.MemberSubset Gα Gγ :=
      (chain.extendsHistory α γ rowα rowγ stageα Gα Hα Bα stageγ Gγ Hγ Bγ αγ hrowα hrowγ
        codeα codeγ).2.1
    exact historyγ.strong i A (js_rd_entry_subset_l subG hAα)
  · intro i A J rowA rowJ
    obtain_dep ⟨α, rowα, stageα, Gα, Hα, Bα, hrowα, codeα, _, hAα⟩ :=
      (readG i A).mp rowA
    obtain_dep ⟨β, rowβ, stageβ, Gβ, Hβ, Bβ, hrowβ, codeβ, _, hJβ⟩ :=
      (readH i J).mp rowJ
    have hα : M.mem α index :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) chain.function).input_mem_of_pairMember hrowα
    have hβ : M.mem β index :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) chain.function).input_mem_of_pairMember hrowβ
    obtain_dep ⟨γ, hγ, αγ, βγ⟩ := js_limit_above_two_l V.1 chain.indexLimit hα hβ
    obtain_dep ⟨rowγ, _, hrowγ⟩ := chain.function.2.1 γ hγ
    obtain_dep ⟨stageγ, Gγ, Hγ, Bγ, codeγ, _, _, _, _, historyγ⟩ :=
      chain.decode γ rowγ hrowγ
    have subG : M.MemberSubset Gα Gγ :=
      (chain.extendsHistory α γ rowα rowγ stageα Gα Hα Bα stageγ Gγ Hγ Bγ αγ hrowα hrowγ
        codeα codeγ).2.1
    have subH : M.MemberSubset Hβ Hγ :=
      (chain.extendsHistory β γ rowβ rowγ stageβ Gβ Hβ Bβ stageγ Gγ Hγ Bγ βγ hrowβ hrowγ
        codeβ codeγ).2.2.1
    exact historyγ.oldHulls i A J (js_rd_entry_subset_l subG hAα)
      (js_rd_entry_subset_l subH hJβ)
  · intro i J b rowJ rowB
    obtain_dep ⟨α, rowα, stageα, Gα, Hα, Bα, hrowα, codeα, _, hJα⟩ :=
      (readH i J).mp rowJ
    obtain_dep ⟨β, rowβ, stageβ, Gβ, Hβ, Bβ, hrowβ, codeβ, _, hbβ⟩ :=
      (readB i b).mp rowB
    have hα : M.mem α index :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) chain.function).input_mem_of_pairMember hrowα
    have hβ : M.mem β index :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) chain.function).input_mem_of_pairMember hrowβ
    obtain_dep ⟨γ, hγ, αγ, βγ⟩ := js_limit_above_two_l V.1 chain.indexLimit hα hβ
    obtain_dep ⟨rowγ, _, hrowγ⟩ := chain.function.2.1 γ hγ
    obtain_dep ⟨stageγ, Gγ, Hγ, Bγ, codeγ, _, _, _, _, historyγ⟩ :=
      chain.decode γ rowγ hrowγ
    have subH : M.MemberSubset Hα Hγ :=
      (chain.extendsHistory α γ rowα rowγ stageα Gα Hα Bα stageγ Gγ Hγ Bγ αγ hrowα hrowγ
        codeα codeγ).2.2.1
    have subB : M.MemberSubset Bβ Bγ :=
      (chain.extendsHistory β γ rowβ rowγ stageβ Gβ Hβ Bβ stageγ Gγ Hγ Bγ βγ hrowβ hrowγ
        codeβ codeγ).2.2.2
    exact historyγ.firstGaps i J b (js_rd_entry_subset_l subH hJα)
      (js_rd_entry_subset_l subB hbβ)
  · intro i j b c hij rowB rowC
    obtain_dep ⟨α, rowα, stageα, Gα, Hα, Bα, hrowα, codeα, _, hbα⟩ :=
      (readB i b).mp rowB
    obtain_dep ⟨β, rowβ, stageβ, Gβ, Hβ, Bβ, hrowβ, codeβ, _, hcβ⟩ :=
      (readB j c).mp rowC
    have hα : M.mem α index :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) chain.function).input_mem_of_pairMember hrowα
    have hβ : M.mem β index :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) chain.function).input_mem_of_pairMember hrowβ
    obtain_dep ⟨γ, hγ, αγ, βγ⟩ := js_limit_above_two_l V.1 chain.indexLimit hα hβ
    obtain_dep ⟨rowγ, _, hrowγ⟩ := chain.function.2.1 γ hγ
    obtain_dep ⟨stageγ, Gγ, Hγ, Bγ, codeγ, _, _, _, _, historyγ⟩ :=
      chain.decode γ rowγ hrowγ
    have subBα : M.MemberSubset Bα Bγ :=
      (chain.extendsHistory α γ rowα rowγ stageα Gα Hα Bα stageγ Gγ Hγ Bγ αγ hrowα hrowγ
        codeα codeγ).2.2.2
    have subBβ : M.MemberSubset Bβ Bγ :=
      (chain.extendsHistory β γ rowβ rowγ stageβ Gβ Hβ Bβ stageγ Gγ Hγ Bγ βγ hrowβ hrowγ
        codeβ codeγ).2.2.2
    exact historyγ.increasing i j b c hij (js_rd_entry_subset_l subBα hbα)
      (js_rd_entry_subset_l subBβ hcβ)
  · obtain_dep ⟨α, hα⟩ := chain.indexLimit.2.1
    obtain_dep ⟨row, _, hrow⟩ := chain.function.2.1 α hα
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, history⟩ := chain.decode α row hrow
    exact history.cofinal

/-- 直接消费装配出的极限历史，产生第 44 轮极限定理的极限行。 -/
theoremₛ js_thick_hull_limit_gap_of_chain_l
    {ω Ω δ κ τ X allowed T D K Q g index length seedFamily hullFamily gapFamily
      rowFamily graphFamily F : M.Domain}
    (chain : Js_thick_gap_history_chain_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g index length
      seedFamily hullFamily gapFamily rowFamily graphFamily F)
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ δ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωκ : M.mem ω κ) (τκ : M.mem τ κ) (lengthκ : M.mem length κ)
    (limit : M.IsLimitOrdinal length) (δX : M.MemberSubset δ X)
    (hΩ : M.IsOrdinal Ω) (gΩ : M.mem g Ω)
    (bounded : ∀ x, M.mem x Ω → M.mem x Q → M.mem x g)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X) :
    ∃ G H B A J c, Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
        seedFamily hullFamily gapFamily G H B ∧
      Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A ∧
      (∀ x, M.mem x A ↔ M.mem x δ ∧ ∀ i C, Rd_entry_d i C G → M.mem x C) ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J ∧ (∀ i V, Rd_entry_d i V H → M.MemberSubset J V) ∧
      M.mem c Ω ∧ M.mem c J ∧ ¬ M.mem c Q ∧
      (∀ x, M.mem x Ω → M.mem x J → ¬ M.mem x Q → (x = c ∨ M.mem c x)) ∧
      ∀ i b, Rd_entry_d i b B → ¬ M.mem b J ∧ M.mem b c := by
  obtain_dep ⟨G, H, B, history, _, _, _⟩ := js_thick_gap_history_limit_l V chain limit
  obtain_dep ⟨A, J, c, strong, readA, hull, subset, cΩ, cJ, cOutside, first, above⟩ :=
    js_thick_hull_limit_gap_of_history_l V history hω hcf regular ωκ τκ lengthκ
      limit δX hΩ gΩ bounded graph
  exact ⟨G, H, B, A, J, c, history, strong, readA, hull, subset, cΩ, cJ, cOutside,
    first, above⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
