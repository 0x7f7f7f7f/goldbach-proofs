import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullLimitGap
import YesMetaZFC.SetTheory.Ord.Recursion

/-! # 厚壳遗漏历史的函数图递归桥

本模块把 §4.31 的逐阶段种子、壳和最小遗漏点装进三张对象层函数图。
后继行通过既有函数图追加构造，并保留全部旧行；极限消费者直接调用
`js_thick_hull_limit_gap_l`。两行非空后缀由现有后继生产器实际生成，
不把下一行存在性作为前提。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 长度为 `length` 的三张图逐行满足第 44 轮极限定理的全部历史前提。 -/
structure Js_thick_gap_history_d
    (I : kpair_convention_l.Interpretation M)
    (ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily G H B : M.Domain) : Prop where
  lengthOrdinal : M.IsOrdinal length
  seeds : Fn0_d length seedFamily G
  hulls : Fn0_d length hullFamily H
  gaps : Fn0_d length gapFamily B
  strong : ∀ i A, Rd_entry_d i A G → Js_strong_thick_d I δ τ allowed A
  oldHulls : ∀ i A J, Rd_entry_d i A G → Rd_entry_d i J H → Fc_hull_d I ω X T K A J
  firstGaps : ∀ i J b, Rd_entry_d i J H → Rd_entry_d i b B →
    M.mem b Ω ∧ M.mem b J ∧ ¬ M.mem b Q ∧
    ∀ x, M.mem x Ω → M.mem x J → ¬ M.mem x Q → (x = b ∨ M.mem b x)
  increasing : ∀ i j b c, M.mem i j → Rd_entry_d i b B → Rd_entry_d j c B → M.mem b c
  cofinal : ∀ A J, Js_strong_thick_d I δ τ allowed A → Fc_hull_d I ω X T K A J →
    ∀ x, M.mem x Ω → ∃ y, (M.mem y Ω ∧ M.mem y J) ∧ M.mem x y

/-- 空对象同时给出任意目标集上的零长度函数图。 -/
theoremₛ js_thick_gap_graph_empty_l (hKP : M.Models KP) {empty target : M.Domain}
    (hEmpty : ∀ value, ¬ M.mem value empty) : Fn0_d empty target empty := by
  have sequence : M.IsSequenceOfLength (kp_pair_l hKP) empty empty :=
    Structure.IsSequenceOfLength.empty (kp_pair_l hKP) hEmpty
  have function : M.IsSetFunctionFromTo (kp_pair_l hKP) empty empty target :=
    ⟨sequence.2.1, sequence.2.2, fun input hInput => (hEmpty input hInput).elim⟩
  exact fn0_of_function_l hKP function

/-- 在既有函数图末尾追加一行；返回图仍取值于原目标集，并保留精确前缀读法。 -/
theoremₛ js_thick_gap_graph_append_l (hKP : M.Models KP)
    {graph length successor value target : M.Domain}
    (hLength : M.IsOrdinal length) (hGraph : Fn0_d length target graph)
    (hSuccessorOrdinal : M.IsOrdinal successor) (hSuccessor : M.SuccessorOf successor length)
    (hValue : M.mem value target) :
    ∃ appended, Fn0_d successor target appended ∧
      ∀ input output, Rd_entry_d input output appended ↔
        Rd_entry_d input output graph ∨ (input = length ∧ output = value) := by
  let old : M.IsSetFunctionFromTo (kp_pair_l hKP) graph length target := fn0_function_l hKP hGraph
  have sequence : M.IsSequenceOfLength (kp_pair_l hKP) graph length :=
    ⟨hLength, old.1, old.2.1⟩
  obtain_dep ⟨appended, hAppended, read⟩ :=
    Structure.IsSequenceOfLength.exists_append hKP (kp_pair_l hKP) sequence
      hSuccessorOrdinal hSuccessor
  have function : M.IsSetFunctionFromTo (kp_pair_l hKP) appended successor target := by
    refine ⟨hAppended.2.1, hAppended.2.2, fun input hInput => ?_⟩
    obtain_dep ⟨output, hOutput⟩ := (hAppended.2.2 input).mp hInput
    refine ⟨output, ?_, hOutput⟩
    rcases (read input output).mp hOutput with oldRow | ⟨_, hOutputEq⟩
    · exact old.output_mem_of_pairMember oldRow
    · rw [hOutputEq]
      exact hValue
  exact ⟨appended, fn0_of_function_l hKP function, read⟩

/-- 三张图同步追加种子、壳与遗漏点，并分别保留旧行或新末行。 -/
theoremₛ js_thick_gap_graphs_append_l (hKP : M.Models KP)
    {length successor seedFamily hullFamily gapFamily G H B A J c : M.Domain}
    (hLength : M.IsOrdinal length)
    (hG : Fn0_d length seedFamily G) (hH : Fn0_d length hullFamily H)
    (hB : Fn0_d length gapFamily B)
    (hSuccessorOrdinal : M.IsOrdinal successor) (hSuccessor : M.SuccessorOf successor length)
    (hA : M.mem A seedFamily) (hJ : M.mem J hullFamily) (hc : M.mem c gapFamily) :
    ∃ G' H' B', Fn0_d successor seedFamily G' ∧ Fn0_d successor hullFamily H' ∧
      Fn0_d successor gapFamily B' ∧
      (∀ i x, Rd_entry_d i x G' ↔ Rd_entry_d i x G ∨ (i = length ∧ x = A)) ∧
      (∀ i x, Rd_entry_d i x H' ↔ Rd_entry_d i x H ∨ (i = length ∧ x = J)) ∧
      ∀ i x, Rd_entry_d i x B' ↔ Rd_entry_d i x B ∨ (i = length ∧ x = c) := by
  obtain_dep ⟨G', hG', readG⟩ :=
    js_thick_gap_graph_append_l hKP hLength hG hSuccessorOrdinal hSuccessor hA
  obtain_dep ⟨H', hH', readH⟩ :=
    js_thick_gap_graph_append_l hKP hLength hH hSuccessorOrdinal hSuccessor hJ
  obtain_dep ⟨B', hB', readB⟩ :=
    js_thick_gap_graph_append_l hKP hLength hB hSuccessorOrdinal hSuccessor hc
  exact ⟨G', H', B', hG', hH', hB', readG, readH, readB⟩

/-- 空历史的三张图都是同一个空对象，所有逐行性质由空定义域消去。 -/
theoremₛ js_thick_gap_history_empty_l
    {ω Ω δ τ X allowed T K Q g empty seedFamily hullFamily gapFamily : M.Domain}
    (hEmpty : ∀ value, ¬ M.mem value empty)
    (cofinal : ∀ A J, Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A → Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J →
      ∀ x, M.mem x Ω → ∃ y, (M.mem y Ω ∧ M.mem y J) ∧ M.mem x y) :
    Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g empty
      seedFamily hullFamily gapFamily empty empty empty := by
  have emptyG : Fn0_d empty seedFamily empty := js_thick_gap_graph_empty_l (ZF.modelsKP (ZFC.models_zf_l V)) hEmpty
  have emptyH : Fn0_d empty hullFamily empty := js_thick_gap_graph_empty_l (ZF.modelsKP (ZFC.models_zf_l V)) hEmpty
  have emptyB : Fn0_d empty gapFamily empty := js_thick_gap_graph_empty_l (ZF.modelsKP (ZFC.models_zf_l V)) hEmpty
  have noRow {target F i x} (hF : Fn0_d empty target F) (row : Rd_entry_d i x F) : False :=
    hEmpty i ((fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hF).input_mem_of_pairMember row)
  refine {
    lengthOrdinal := Structure.IsOrdinal.of_no_members hEmpty
    seeds := emptyG
    hulls := emptyH
    gaps := emptyB
    strong := fun _ _ row => (noRow emptyG row).elim
    oldHulls := fun _ _ _ rowA _ => (noRow emptyG rowA).elim
    firstGaps := fun _ _ _ rowJ _ => (noRow emptyH rowJ).elim
    increasing := fun _ _ _ _ _ rowB _ => (noRow emptyB rowB).elim
    cofinal := cofinal }

/-- 给合法历史追加一个真实后继行。三张图保留旧前缀；错位的新旧行由序数反自反性排除。 -/
theoremₛ js_thick_gap_history_append_l
    {ω Ω δ τ X allowed T K Q g length successor seedFamily hullFamily gapFamily
      G H B A J c : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hSuccessorOrdinal : M.IsOrdinal successor) (hSuccessor : M.SuccessorOf successor length)
    (hA : M.mem A seedFamily) (hJ : M.mem J hullFamily) (hc : M.mem c gapFamily)
    (strongA : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A) (hullJ : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J)
    (gapC : M.mem c Ω ∧ M.mem c J ∧ ¬ M.mem c Q ∧
      ∀ x, M.mem x Ω → M.mem x J → ¬ M.mem x Q → (x = c ∨ M.mem c x))
    (above : ∀ i b, Rd_entry_d i b B → M.mem b c) :
    ∃ G' H' B', Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g successor
        seedFamily hullFamily gapFamily G' H' B' ∧
      (∀ i x, Rd_entry_d i x G' ↔ Rd_entry_d i x G ∨ (i = length ∧ x = A)) ∧
      (∀ i x, Rd_entry_d i x H' ↔ Rd_entry_d i x H ∨ (i = length ∧ x = J)) ∧
      ∀ i x, Rd_entry_d i x B' ↔ Rd_entry_d i x B ∨ (i = length ∧ x = c) := by
  obtain_dep ⟨G', H', B', hG', hH', hB', readG, readH, readB⟩ :=
    js_thick_gap_graphs_append_l (ZF.modelsKP (ZFC.models_zf_l V)) history.lengthOrdinal history.seeds history.hulls
      history.gaps hSuccessorOrdinal hSuccessor hA hJ hc
  have oldIndex {target F i x} (hF : Fn0_d length target F) (row : Rd_entry_d i x F) :
      M.mem i length :=
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hF).input_mem_of_pairMember row
  refine ⟨G', H', B', ?_, readG, readH, readB⟩
  refine {
    lengthOrdinal := hSuccessorOrdinal
    seeds := hG'
    hulls := hH'
    gaps := hB'
    strong := ?_
    oldHulls := ?_
    firstGaps := ?_
    increasing := ?_
    cofinal := history.cofinal }
  · intro i a row
    rcases (readG i a).mp row with old | ⟨hi, ha⟩
    · exact history.strong i a old
    · rw [ha]
      exact strongA
  · intro i a j rowA rowJ
    rcases (readG i a).mp rowA with oldA | ⟨hiA, ha⟩
    · rcases (readH i j).mp rowJ with oldJ | ⟨hiJ, hj⟩
      · exact history.oldHulls i a j oldA oldJ
      · have same : M.mem length length := hiJ ▸ oldIndex history.seeds oldA
        exact (history.lengthOrdinal.wellOrder.linear.irrefl length same same).elim
    · rcases (readH i j).mp rowJ with oldJ | ⟨hiJ, hj⟩
      · have same : M.mem length length := hiA ▸ oldIndex history.hulls oldJ
        exact (history.lengthOrdinal.wellOrder.linear.irrefl length same same).elim
      · rw [ha, hj]
        exact hullJ
  · intro i j b rowJ rowB
    rcases (readH i j).mp rowJ with oldJ | ⟨hiJ, hj⟩
    · rcases (readB i b).mp rowB with oldB | ⟨hiB, hb⟩
      · exact history.firstGaps i j b oldJ oldB
      · have same : M.mem length length := hiB ▸ oldIndex history.hulls oldJ
        exact (history.lengthOrdinal.wellOrder.linear.irrefl length same same).elim
    · rcases (readB i b).mp rowB with oldB | ⟨hiB, hb⟩
      · have same : M.mem length length := hiJ ▸ oldIndex history.gaps oldB
        exact (history.lengthOrdinal.wellOrder.linear.irrefl length same same).elim
      · rw [hj, hb]
        exact gapC
  · intro i j b d hij rowB rowD
    rcases (readB i b).mp rowB with oldB | ⟨hiB, hb⟩
    · rcases (readB j d).mp rowD with oldD | ⟨hiD, hd⟩
      · exact history.increasing i j b d hij oldB oldD
      · rw [hd]
        exact above i b oldB
    · rcases (readB j d).mp rowD with oldD | ⟨hiD, hd⟩
      · have lengthJ : M.mem length j := hiB ▸ hij
        have same : M.mem length length := history.lengthOrdinal.transitive j
          (oldIndex history.gaps oldD) length lengthJ
        exact (history.lengthOrdinal.wellOrder.linear.irrefl length same same).elim
      · have lengthJ : M.mem length j := hiB ▸ hij
        have same : M.mem length length := hiD ▸ lengthJ
        exact (history.lengthOrdinal.wellOrder.linear.irrefl length same same).elim

/-- 历史对象直接调用第 44 轮极限定理；字段与该定理的图前提一一对应。 -/
theoremₛ js_thick_hull_limit_gap_of_history_l
    {ω Ω δ κ τ X allowed T D K Q g length seedFamily hullFamily gapFamily G H B : M.Domain}
    (history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ δ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωκ : M.mem ω κ) (τκ : M.mem τ κ) (lengthκ : M.mem length κ)
    (limit : M.IsLimitOrdinal length) (δX : M.MemberSubset δ X)
    (hΩ : M.IsOrdinal Ω) (gΩ : M.mem g Ω)
    (bounded : ∀ x, M.mem x Ω → M.mem x Q → M.mem x g)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X) :
    ∃ A J c, Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A ∧
      (∀ x, M.mem x A ↔ M.mem x δ ∧ ∀ i C, Rd_entry_d i C G → M.mem x C) ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J ∧ (∀ i V, Rd_entry_d i V H → M.MemberSubset J V) ∧
      M.mem c Ω ∧ M.mem c J ∧ ¬ M.mem c Q ∧
      (∀ x, M.mem x Ω → M.mem x J → ¬ M.mem x Q → (x = c ∨ M.mem c x)) ∧
      ∀ i b, Rd_entry_d i b B → ¬ M.mem b J ∧ M.mem b c := by
  exact js_thick_hull_limit_gap_l (ZFC.models_zf_l V) hω hcf regular ωκ τκ lengthκ limit δX hΩ gΩ
    bounded graph history.seeds history.hulls history.gaps history.strong history.oldHulls
    history.firstGaps history.increasing history.cofinal

/-- 从一个强厚种子及其壳实际构造两行非空历史。第二行由 `js_thick_hull_refine_gap_l`
    生成，三张图由对象层函数图追加得到。 -/
theoremₛ js_thick_gap_history_two_l
    {ω Ω δ κ τ X allowed T D K U Q g base baseHull : M.Domain}
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ δ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (Ωκ : M.MemberSubset Ω κ)
    (δX : M.MemberSubset δ X) (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed X)
    (limit : M.IsLimitOrdinal Ω) (ΩX : M.MemberSubset Ω X)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (thickSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed A)
    (defSpec : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (baseStrong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed base)
    (baseHullRow : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K base baseHull)
    (gΩ : M.mem g Ω)
    (bounded : ∀ x, M.mem x Ω → M.mem x Q → M.mem x g)
    (cofinal : ∀ A J, Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A → Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J →
      ∀ x, M.mem x Ω → ∃ y, (M.mem y Ω ∧ M.mem y J) ∧ M.mem x y) :
    ∃ zero one two seedFamily hullFamily gapFamily G H B b₀ Γ J c,
      (∀ x, ¬ M.mem x zero) ∧ M.SuccessorOf one zero ∧ M.SuccessorOf two one ∧
      M.mem one two ∧
      Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g two seedFamily hullFamily gapFamily G H B ∧
      (∀ i x, Rd_entry_d i x G ↔ (i = zero ∧ x = base) ∨ (i = one ∧ x = Γ)) ∧
      (∀ i x, Rd_entry_d i x H ↔ (i = zero ∧ x = baseHull) ∨ (i = one ∧ x = J)) ∧
      (∀ i x, Rd_entry_d i x B ↔ (i = zero ∧ x = b₀) ∨ (i = one ∧ x = c)) := by
  obtain_dep ⟨zero, hzero, zeroω⟩ := hω.1.1
  obtain_dep ⟨one, hone, oneω⟩ := hω.1.2 zero zeroω
  obtain_dep ⟨two, htwo, twoω⟩ := hω.1.2 one oneω
  have oneOrdinal : M.IsOrdinal one := hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) one oneω
  have twoOrdinal : M.IsOrdinal two := hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) two twoω
  obtainₛ seedFamily, seedRead := ⟪𝒫(δ)⟫
  obtainₛ hullFamily, hullRead := ⟪𝒫(X)⟫
  have baseSeed : M.mem base seedFamily := (seedRead base).mpr baseStrong.1.1
  have baseHullMem : M.mem baseHull hullFamily := (hullRead baseHull).mpr baseHullRow.2.1
  obtain_dep ⟨b₀, b₀Ω, b₀Hull, b₀Outside, b₀First⟩ :=
    js_thick_hull_least_gap_l (ZFC.models_zf_l V) limit.1 gΩ bounded (cofinal base baseHull baseStrong baseHullRow)
  have baseThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed base :=
    ⟨fun x hx => δX x (baseStrong.1.1 x hx), base, baseStrong, fun _ hx => hx⟩
  obtain_dep ⟨Γ, J, c, nextStrong, Γbase, nextHull, JbaseHull, b₀c, cΩ, cJ, cOutside,
    cFirst, cTrace⟩ :=
    js_thick_hull_refine_gap_l V hω hcf regular ωΩ τΩ Ωκ δX top baseThick limit ΩX graph
      thickSpec defSpec baseHullRow b₀Ω gΩ bounded cofinal
  have nextSeed : M.mem Γ seedFamily := (seedRead Γ).mpr nextStrong.1.1
  have nextHullMem : M.mem J hullFamily := (hullRead J).mpr nextHull.2.1
  have emptyHistory : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g zero
      seedFamily hullFamily Ω zero zero zero :=
    js_thick_gap_history_empty_l V hzero cofinal
  have noRow {target F i x} (hF : Fn0_d zero target F) (row : Rd_entry_d i x F) : False :=
    hzero i ((fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hF).input_mem_of_pairMember row)
  have aboveFirst : ∀ i b, Rd_entry_d i b zero → M.mem b b₀ :=
    fun _ _ row => (noRow emptyHistory.gaps row).elim
  obtain_dep ⟨G₁, H₁, B₁, firstHistory, readG₁, readH₁, readB₁⟩ :=
    js_thick_gap_history_append_l V emptyHistory oneOrdinal hone baseSeed baseHullMem b₀Ω
      baseStrong baseHullRow ⟨b₀Ω, b₀Hull, b₀Outside, b₀First⟩ aboveFirst
  have aboveSecond : ∀ i b, Rd_entry_d i b B₁ → M.mem b c := by
    intro i b row
    rcases (readB₁ i b).mp row with emptyRow | ⟨_, hb⟩
    · exact (noRow emptyHistory.gaps emptyRow).elim
    · rw [hb]
      exact b₀c
  obtain_dep ⟨G, H, B, history, readG, readH, readB⟩ :=
    js_thick_gap_history_append_l V firstHistory twoOrdinal htwo nextSeed nextHullMem cΩ
      nextStrong nextHull ⟨cΩ, cJ, cOutside, cFirst⟩ aboveSecond
  · refine ⟨zero, one, two, seedFamily, hullFamily, Ω, G, H, B, b₀, Γ, J, c,
      hzero, hone, htwo, htwo.predecessor_mem, history, ?_, ?_, ?_⟩
    · intro i x
      constructor
      · intro row
        rcases (readG i x).mp row with old | ⟨hi, hx⟩
        · rcases (readG₁ i x).mp old with emptyRow | ⟨hi₀, hx₀⟩
          · exact (noRow emptyHistory.seeds emptyRow).elim
          · exact Or.inl ⟨hi₀, hx₀⟩
        · exact Or.inr ⟨hi, hx⟩
      · rintro (⟨hi, hx⟩ | ⟨hi, hx⟩)
        · exact (readG i x).mpr (Or.inl ((readG₁ i x).mpr (Or.inr ⟨hi, hx⟩)))
        · exact (readG i x).mpr (Or.inr ⟨hi, hx⟩)
    · intro i x
      constructor
      · intro row
        rcases (readH i x).mp row with old | ⟨hi, hx⟩
        · rcases (readH₁ i x).mp old with emptyRow | ⟨hi₀, hx₀⟩
          · exact (noRow emptyHistory.hulls emptyRow).elim
          · exact Or.inl ⟨hi₀, hx₀⟩
        · exact Or.inr ⟨hi, hx⟩
      · rintro (⟨hi, hx⟩ | ⟨hi, hx⟩)
        · exact (readH i x).mpr (Or.inl ((readH₁ i x).mpr (Or.inr ⟨hi, hx⟩)))
        · exact (readH i x).mpr (Or.inr ⟨hi, hx⟩)
    · intro i x
      constructor
      · intro row
        rcases (readB i x).mp row with old | ⟨hi, hx⟩
        · rcases (readB₁ i x).mp old with emptyRow | ⟨hi₀, hx₀⟩
          · exact (noRow emptyHistory.gaps emptyRow).elim
          · exact Or.inl ⟨hi₀, hx₀⟩
        · exact Or.inr ⟨hi, hx⟩
      · rintro (⟨hi, hx⟩ | ⟨hi, hx⟩)
        · exact (readB i x).mpr (Or.inl ((readB₁ i x).mpr (Or.inr ⟨hi, hx⟩)))
        · exact (readB i x).mpr (Or.inr ⟨hi, hx⟩)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
