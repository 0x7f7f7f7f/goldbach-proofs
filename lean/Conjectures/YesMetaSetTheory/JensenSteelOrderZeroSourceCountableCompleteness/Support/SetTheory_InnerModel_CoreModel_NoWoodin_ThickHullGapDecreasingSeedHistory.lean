import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapSuccessorClosure

/-! # 4.31 的递减厚种子档案

本模块不把跨阶段递减放进历史结构。档案只保存每一行实际使用的局部构造：
零行、由原细化定理得到的后继种子包含，或由原极限定理得到的精确种子交。
跨阶段递减再从这些局部语义经集合归纳导出，并送入第 79 轮闭点消费者。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- 递减历程的最弱局部档案。极限行保留原生产器的精确交读法，包括原 `δ` 截断；
    后继行只记录本次实际细化得到的种子包含，不记录任意两阶段的递减。 -/
structure Js_thick_gap_seed_archive_d
    (I : kpair_convention_l.Interpretation M)
    (ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily G H B : M.Domain) : Prop where
  history : Js_thick_gap_history_d I ω Ω δ τ X allowed T K Q g length
    seedFamily hullFamily gapFamily G H B
  step : ∀ i A, Rd_entry_d i A G →
    (∀ x, ¬ M.mem x i) ∨
    (∃ j C, M.SuccessorOf i j ∧ Rd_entry_d j C G ∧ M.MemberSubset A C) ∨
    (M.IsLimitOrdinal i ∧ ∀ x, M.mem x A ↔ M.mem x δ ∧
      ∀ j C, M.mem j i → Rd_entry_d j C G → M.mem x C)

include V in
private theoremₛ js_thick_gap_seed_step_append_l
    {δ length i A newSeed G G' : M.Domain}
    (hLength : M.IsOrdinal length) (hi : M.mem i length)
    (read : ∀ j C, Rd_entry_d j C G' ↔
      Rd_entry_d j C G ∨ (j = length ∧ C = newSeed))
    (step : (∀ x, ¬ M.mem x i) ∨
      (∃ j C, M.SuccessorOf i j ∧ Rd_entry_d j C G ∧ M.MemberSubset A C) ∨
      (M.IsLimitOrdinal i ∧ ∀ x, M.mem x A ↔ M.mem x δ ∧
        ∀ j C, M.mem j i → Rd_entry_d j C G → M.mem x C)) :
    (∀ x, ¬ M.mem x i) ∨
      (∃ j C, M.SuccessorOf i j ∧ Rd_entry_d j C G' ∧ M.MemberSubset A C) ∨
      (M.IsLimitOrdinal i ∧ ∀ x, M.mem x A ↔ M.mem x δ ∧
        ∀ j C, M.mem j i → Rd_entry_d j C G' → M.mem x C) := by
  rcases step with hZero | ⟨j, C, hSuccessor, hC, hAC⟩ | ⟨hLimit, hIntersection⟩
  · exact Or.inl hZero
  · exact Or.inr (Or.inl ⟨j, C, hSuccessor, (read j C).mpr (Or.inl hC), hAC⟩)
  · refine Or.inr (Or.inr ⟨hLimit, fun x => ?_⟩)
    constructor
    · intro hx
      refine ⟨((hIntersection x).mp hx).1, ?_⟩
      intro j C hj hrow
      rcases (read j C).mp hrow with old | ⟨hjLength, _⟩
      · exact ((hIntersection x).mp hx).2 j C hj old
      · subst j
        exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) length (hLength.transitive i hi length hj)).elim
    · rintro ⟨hxδ, hall⟩
      refine (hIntersection x).mpr ⟨hxδ, ?_⟩
      intro j C hj hrow
      exact hall j C hj ((read j C).mpr (Or.inl hrow))

include V in
private theoremₛ js_thick_gap_seed_intersection_append_l
    {δ length A newSeed G G' : M.Domain}
    (hLength : M.IsOrdinal length)
    (read : ∀ j C, Rd_entry_d j C G' ↔
      Rd_entry_d j C G ∨ (j = length ∧ C = newSeed))
    (oldBound : ∀ j C, Rd_entry_d j C G → M.mem j length)
    (readA : ∀ x, M.mem x A ↔ M.mem x δ ∧
      ∀ j C, Rd_entry_d j C G → M.mem x C) :
    ∀ x, M.mem x A ↔ M.mem x δ ∧
      ∀ j C, M.mem j length → Rd_entry_d j C G' → M.mem x C := by
  intro x
  constructor
  · intro hx
    refine ⟨((readA x).mp hx).1, ?_⟩
    intro j C hj hrow
    rcases (read j C).mp hrow with old | ⟨hjLength, _⟩
    · exact ((readA x).mp hx).2 j C old
    · subst j
      exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) length hj).elim
  · rintro ⟨hxδ, hall⟩
    refine (readA x).mpr ⟨hxδ, ?_⟩
    intro j C hrow
    exact hall j C (oldBound j C hrow) ((read j C).mpr (Or.inl hrow))

/-- 空历史给出零长度档案；没有种子行需要局部步证书。 -/
theoremₛ js_thick_gap_seed_archive_empty_l
    {ω Ω δ τ X allowed T K Q g empty seedFamily hullFamily gapFamily : M.Domain}
    (hEmpty : ∀ value, ¬ M.mem value empty)
    (cofinal : ∀ A J, Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A → Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J →
      ∀ x, M.mem x Ω → ∃ y, (M.mem y Ω ∧ M.mem y J) ∧ M.mem x y) :
    Js_thick_gap_seed_archive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g empty
      seedFamily hullFamily gapFamily empty empty empty := by
  have history : Js_thick_gap_history_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g empty
      seedFamily hullFamily gapFamily empty empty empty :=
    js_thick_gap_history_empty_l V hEmpty cofinal
  refine ⟨history, ?_⟩
  intro i A row
  exact (hEmpty i ((fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) history.seeds).input_mem_of_pairMember row)).elim

/-- 实际追加初始零行。三张图由既有对象层追加定理构造，新行使用零行证书。 -/
theoremₛ js_thick_gap_seed_archive_initial_l
    {ω Ω δ τ X allowed T K Q g zero one seedFamily hullFamily gapFamily A J c : M.Domain}
    (hEmpty : ∀ value, ¬ M.mem value zero)
    (cofinal : ∀ A J, Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A → Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J →
      ∀ x, M.mem x Ω → ∃ y, (M.mem y Ω ∧ M.mem y J) ∧ M.mem x y)
    (hOneOrdinal : M.IsOrdinal one) (hOne : M.SuccessorOf one zero)
    (hA : M.mem A seedFamily) (hJ : M.mem J hullFamily) (hc : M.mem c gapFamily)
    (strongA : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A) (hullJ : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J)
    (gapC : M.mem c Ω ∧ M.mem c J ∧ ¬ M.mem c Q ∧
      ∀ x, M.mem x Ω → M.mem x J → ¬ M.mem x Q → (x = c ∨ M.mem c x)) :
    ∃ G' H' B', Js_thick_gap_seed_archive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g one
        seedFamily hullFamily gapFamily G' H' B' ∧
      (∀ i x, Rd_entry_d i x G' ↔ Rd_entry_d i x zero ∨ (i = zero ∧ x = A)) ∧
      (∀ i x, Rd_entry_d i x H' ↔ Rd_entry_d i x zero ∨ (i = zero ∧ x = J)) ∧
      ∀ i x, Rd_entry_d i x B' ↔ Rd_entry_d i x zero ∨ (i = zero ∧ x = c) := by
  have emptyArchive : Js_thick_gap_seed_archive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g zero
      seedFamily hullFamily gapFamily zero zero zero :=
    js_thick_gap_seed_archive_empty_l V hEmpty cofinal
  have emptyHistory := emptyArchive.history
  have above : ∀ i b, Rd_entry_d i b zero → M.mem b c := by
    intro i b row
    exact (hEmpty i ((fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) emptyHistory.gaps).input_mem_of_pairMember row)).elim
  obtain_dep ⟨G', H', B', history, readG, readH, readB⟩ :=
    js_thick_gap_history_append_l V emptyHistory hOneOrdinal hOne hA hJ hc
      strongA hullJ gapC above
  refine ⟨G', H', B', ⟨history, ?_⟩, readG, readH, readB⟩
  intro i A row
  rcases (readG i A).mp row with old | ⟨hi, hnew⟩
  · exact (hEmpty i ((fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) emptyHistory.seeds).input_mem_of_pairMember old)).elim
  · subst i
    subst A
    exact Or.inl hEmpty

/-- 实际追加一个非零后继行。新阶段的索引是旧长度，其前一行由
    `M.SuccessorOf length previous` 读取；图追加定理只负责保留旧行。 -/
theoremₛ js_thick_gap_seed_archive_append_l
    {ω Ω δ τ X allowed T K Q g length successor previous seedFamily hullFamily gapFamily
      G H B A J c previousSeed : M.Domain}
    (archive : Js_thick_gap_seed_archive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hSuccessorOrdinal : M.IsOrdinal successor) (hSuccessor : M.SuccessorOf successor length)
    (hLengthSuccessor : M.SuccessorOf length previous)
    (hA : M.mem A seedFamily) (hJ : M.mem J hullFamily) (hc : M.mem c gapFamily)
    (strongA : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A) (hullJ : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J)
    (gapC : M.mem c Ω ∧ M.mem c J ∧ ¬ M.mem c Q ∧
      ∀ x, M.mem x Ω → M.mem x J → ¬ M.mem x Q → (x = c ∨ M.mem c x))
    (above : ∀ i b, Rd_entry_d i b B → M.mem b c)
    (previousRow : Rd_entry_d previous previousSeed G)
    (seedSubset : M.MemberSubset A previousSeed) :
    ∃ G' H' B', Js_thick_gap_seed_archive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g successor
        seedFamily hullFamily gapFamily G' H' B' ∧
      (∀ i x, Rd_entry_d i x G' ↔ Rd_entry_d i x G ∨ (i = length ∧ x = A)) ∧
      (∀ i x, Rd_entry_d i x H' ↔ Rd_entry_d i x H ∨ (i = length ∧ x = J)) ∧
      ∀ i x, Rd_entry_d i x B' ↔ Rd_entry_d i x B ∨ (i = length ∧ x = c) := by
  obtain_dep ⟨G', H', B', history, readG, readH, readB⟩ :=
    js_thick_gap_history_append_l V archive.history hSuccessorOrdinal hSuccessor hA hJ hc
      strongA hullJ gapC above
  refine ⟨G', H', B', ⟨history, ?_⟩, readG, readH, readB⟩
  intro i A row
  rcases (readG i A).mp row with old | ⟨hi, hnew⟩
  · have hiLength : M.mem i length :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) archive.history.seeds).input_mem_of_pairMember old
    exact js_thick_gap_seed_step_append_l V archive.history.lengthOrdinal hiLength readG
      (archive.step i A old)
  · subst i
    subst A
    exact Or.inr (Or.inl ⟨previous, previousSeed, hLengthSuccessor,
      (readG previous previousSeed).mpr (Or.inl previousRow), seedSubset⟩)

/-- 由原 `js_thick_hull_refine_gap_l` 实际执行一次后继细化，并把其种子与壳包含
    保存在新档案中。旧遗漏点经原历史递增性进入新遗漏点之上。 -/
theoremₛ js_thick_gap_seed_archive_refine_l
    {ω Ω δ κ τ X allowed T D K U Q g length successor previous seedFamily hullFamily gapFamily
      G H B base baseHull : M.Domain}
    (archive : Js_thick_gap_seed_archive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ δ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (Ωκ : M.MemberSubset Ω κ)
    (δX : M.MemberSubset δ X) (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed X)
    (limit : M.IsLimitOrdinal Ω) (ΩX : M.MemberSubset Ω X)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (thickSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed A)
    (defSpec : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (hLengthSuccessor : M.SuccessorOf length previous)
    (hSuccessorOrdinal : M.IsOrdinal successor) (hSuccessor : M.SuccessorOf successor length)
    (baseRow : Rd_entry_d previous base G) (baseHullRow : Rd_entry_d previous baseHull H)
    (seedRange : ∀ A, M.MemberSubset A δ → M.mem A seedFamily)
    (hullRange : ∀ J, M.MemberSubset J X → M.mem J hullFamily)
    (gapRange : M.MemberSubset Ω gapFamily)
    (gΩ : M.mem g Ω)
    (bounded : ∀ x, M.mem x Ω → M.mem x Q → M.mem x g)
    (cofinal : ∀ A J, Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A → Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J →
      ∀ x, M.mem x Ω → ∃ y, (M.mem y Ω ∧ M.mem y J) ∧ M.mem x y) :
    ∃ G' H' B' Γ J c,
      Js_thick_gap_seed_archive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g successor
        seedFamily hullFamily gapFamily G' H' B' ∧
      (∀ i x, Rd_entry_d i x G' ↔ Rd_entry_d i x G ∨ (i = length ∧ x = Γ)) ∧
      (∀ i x, Rd_entry_d i x H' ↔ Rd_entry_d i x H ∨ (i = length ∧ x = J)) ∧
      (∀ i x, Rd_entry_d i x B' ↔ Rd_entry_d i x B ∨ (i = length ∧ x = c)) ∧
      M.MemberSubset Γ base ∧ M.MemberSubset J baseHull := by
  have baseStrong := archive.history.strong previous base baseRow
  have baseHullSpec := archive.history.oldHulls previous base baseHull baseRow baseHullRow
  have baseThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed base :=
    ⟨fun x hx => δX x (baseStrong.1.1 x hx), base, baseStrong, fun _ hx => hx⟩
  have previousLength : M.mem previous length := hLengthSuccessor.predecessor_mem
  obtain_dep ⟨b₀, _, hb₀⟩ := archive.history.gaps.2.1 previous previousLength
  have b₀Ω : M.mem b₀ Ω :=
    (archive.history.firstGaps previous baseHull b₀ baseHullRow hb₀).1
  obtain_dep ⟨Γ, J, c, nextStrong, Γbase, nextHull, JbaseHull, b₀c, cΩ, cJ, cOutside,
    cFirst, _cTrace⟩ :=
    js_thick_hull_refine_gap_l V hω hcf regular ωΩ τΩ Ωκ δX top baseThick limit ΩX graph
      thickSpec defSpec baseHullSpec b₀Ω gΩ bounded cofinal
  have nextSeed : M.mem Γ seedFamily := seedRange Γ (fun x hx => nextStrong.1.1 x hx)
  have nextHullMem : M.mem J hullFamily := hullRange J nextHull.2.1
  have above : ∀ i b, Rd_entry_d i b B → M.mem b c := by
    intro i b row
    have hi := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) archive.history.gaps).input_mem_of_pairMember row
    rcases (hLengthSuccessor i).mp hi with hiPrevious | same
    · exact (limit.1.mem cΩ).transitive b₀ b₀c b
        (archive.history.increasing i previous b b₀ hiPrevious row hb₀)
    · have eq : i = previous := (ZFC.models_zf_l V).1.eq_of_same_members i previous same
      subst i
      have hb : b = b₀ := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) archive.history.gaps).1.2 previous b b₀ row hb₀
      subst b
      exact b₀c
  obtain_dep ⟨G', H', B', nextArchive, readG, readH, readB⟩ :=
    js_thick_gap_seed_archive_append_l V archive hSuccessorOrdinal hSuccessor hLengthSuccessor
      nextSeed nextHullMem (gapRange c cΩ) nextStrong nextHull
      ⟨cΩ, cJ, cOutside, cFirst⟩ above baseRow Γbase
  exact ⟨G', H', B', Γ, J, c, nextArchive, readG, readH, readB, Γbase, JbaseHull⟩

/-- 在真实非零极限处调用原极限生产器，取强厚种子的实际交和原壳交，再追加为
    下一阶段。极限行保存的正是原生产器的 `δ` 截断精确交读法。 -/
theoremₛ js_thick_gap_seed_archive_limit_l
    {ω Ω δ κ τ X allowed T D K Q g length successor seedFamily hullFamily gapFamily
      G H B : M.Domain}
    (archive : Js_thick_gap_seed_archive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ δ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωκ : M.mem ω κ) (τκ : M.mem τ κ) (lengthκ : M.mem length κ)
    (limit : M.IsLimitOrdinal length) (δX : M.MemberSubset δ X)
    (hΩ : M.IsOrdinal Ω) (gΩ : M.mem g Ω)
    (bounded : ∀ x, M.mem x Ω → M.mem x Q → M.mem x g)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (hSuccessorOrdinal : M.IsOrdinal successor) (hSuccessor : M.SuccessorOf successor length)
    (seedRange : ∀ A, M.MemberSubset A δ → M.mem A seedFamily)
    (hullRange : ∀ J, M.MemberSubset J X → M.mem J hullFamily)
    (gapRange : M.MemberSubset Ω gapFamily) :
    ∃ G' H' B' A J c,
      Js_thick_gap_seed_archive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g successor
        seedFamily hullFamily gapFamily G' H' B' ∧
      (∀ i x, Rd_entry_d i x G' ↔ Rd_entry_d i x G ∨ (i = length ∧ x = A)) ∧
      (∀ i x, Rd_entry_d i x H' ↔ Rd_entry_d i x H ∨ (i = length ∧ x = J)) ∧
      (∀ i x, Rd_entry_d i x B' ↔ Rd_entry_d i x B ∨ (i = length ∧ x = c)) ∧
      (∀ x, M.mem x A ↔ M.mem x δ ∧ ∀ i C, Rd_entry_d i C G → M.mem x C) ∧
      ∀ i V, Rd_entry_d i V H → M.MemberSubset J V := by
  obtain_dep ⟨A, J, c, strongA, readA, hull, hullOld, cΩ, cJ, cOutside, cFirst, above⟩ :=
    js_thick_hull_limit_gap_of_history_l V archive.history hω hcf regular ωκ τκ lengthκ
      limit δX hΩ gΩ bounded graph
  have seedA : M.mem A seedFamily := seedRange A (fun x hx => ((readA x).mp hx).1)
  have hullJ : M.mem J hullFamily := hullRange J hull.2.1
  have above' : ∀ i b, Rd_entry_d i b B → M.mem b c :=
    fun i b row => (above i b row).2
  obtain_dep ⟨G', H', B', history, readG, readH, readB⟩ :=
    js_thick_gap_history_append_l V archive.history hSuccessorOrdinal hSuccessor seedA hullJ
      (gapRange c cΩ) strongA hull ⟨cΩ, cJ, cOutside, cFirst⟩ above'
  refine ⟨G', H', B', A, J, c, ⟨history, ?_⟩, readG, readH, readB, readA, hullOld⟩
  intro i A row
  rcases (readG i A).mp row with old | ⟨hi, hnew⟩
  · have hiLength : M.mem i length :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) archive.history.seeds).input_mem_of_pairMember old
    exact js_thick_gap_seed_step_append_l V archive.history.lengthOrdinal hiLength readG
      (archive.step i A old)
  · subst i
    subst A
    exact Or.inr (Or.inr ⟨limit,
      js_thick_gap_seed_intersection_append_l V archive.history.lengthOrdinal readG
        (fun j C row => (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) archive.history.seeds).input_mem_of_pairMember row)
        readA⟩)

/-- 从局部档案经集合归纳得到所有跨阶段种子递减。反例集由原函数图行和一个
    实际越界成员分离；最小反例只能落在零行、后继行或极限行之一。 -/
theoremₛ js_thick_gap_seed_archive_decreasing_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily G H B : M.Domain}
    (archive : Js_thick_gap_seed_archive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g length
      seedFamily hullFamily gapFamily G H B) :
    ∀ s t Aₛ Aₜ, M.mem s t → Rd_entry_d s Aₛ G → Rd_entry_d t Aₜ G →
      M.MemberSubset Aₜ Aₛ := by
  intro s t Aₛ Aₜ hst hAₛ hAₜ
  have tOrdinal : M.IsOrdinal t := archive.history.lengthOrdinal.mem
    ((fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) archive.history.seeds).input_mem_of_pairMember hAₜ)
  let P : M.Domain → Prop := fun c => ∀ i A B, M.mem i c →
    Rd_entry_d i A G → Rd_entry_d c B G → M.MemberSubset B A
  have hBad : ∃ C, ∀ c, M.mem c C ↔ M.mem c t ∧ ¬ P c := by
    obtainₛ bad, read := ⟪c ∈ t | ∃ i A B x, i ∈ c ∧
      rd_entry0_sat_l(i, A, G) ∧ rd_entry0_sat_l(c, B, G) ∧ x ∈ B ∧ ¬ x ∈ A⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
    refine ⟨bad, fun c => ?_⟩
    constructor
    · intro hc
      obtain_dep ⟨hct, i, A, B, x, hic, hA, hB, hxB, hxA⟩ := (read c).mp hc
      exact ⟨hct, fun hP => hxA (hP i A B hic hA hB x hxB)⟩
    · rintro ⟨hct, hnot⟩
      apply (read c).mpr
      refine ⟨hct, ?_⟩
      classical
      apply Classical.byContradiction
      intro hno
      apply hnot
      intro i A B hic hA hB
      intro x hxB
      exact Classical.byContradiction (fun hxA => hno ⟨i, A, B, x, hic, hA, hB, hxB, hxA⟩)
  refine (tOrdinal.induction P hBad ?_) s Aₛ Aₜ hst hAₛ hAₜ
  intro c _hc hPrev i A B hic hA hB
  rcases archive.step c B hB with hZero | ⟨j, C, hSuccessor, hC, hBC⟩ | ⟨_hLimit, hIntersection⟩
  · exact (hZero i hic).elim
  · rcases (hSuccessor i).mp hic with hij | same
    · exact fun x hx => hPrev j hSuccessor.predecessor_mem i A C hij hA hC x (hBC x hx)
    · have eq : i = j := (ZFC.models_zf_l V).1.eq_of_same_members i j same
      subst i
      have hCA : C = A := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) archive.history.seeds).1.2 j C A hC hA
      exact hCA ▸ hBC
  · intro x hxB
    exact ((hIntersection x).mp hxB).2 i A hic hA

/-- 第 79 轮闭点反证消费者的档案版：局部生产器输出经集合归纳消去原
    `decreasing` 义务，其余原壳、有限标准形和司寇伦见证接口保持不变。 -/
theoremₛ js_thick_gap_closure_point_not_mem_of_seed_archive_l
    {ω Ω δ τ X allowed T D K Q g ν ν₁ ν₂ seedFamily hullFamily gapFamily
      G H B U zero b₀ : M.Domain}
    (archive : Js_thick_gap_seed_archive_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g ν₂
      seedFamily hullFamily gapFamily G H B)
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω) (hν : M.IsLimitOrdinal ν)
    (hν₁Ordinal : M.IsOrdinal ν₁) (hν₁ : M.SuccessorOf ν₁ ν)
    (hν₂ : M.SuccessorOf ν₂ ν₁)
    (δX : M.MemberSubset δ X) (ΩX : M.MemberSubset Ω X) (νΩ : M.mem ν Ω)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (thickSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed A)
    (defSpec : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (zeroEmpty : ∀ x, ¬ M.mem x zero) (zeroRow : Rd_entry_d zero b₀ B)
    (defBelowZeroGap : ∀ x, M.mem x Ω → M.mem x Q → M.mem x b₀)
    (closed : ∀ ξ b, M.mem ξ ν → Rd_entry_d ξ b B → M.mem b ν)
    (unbounded : ∀ x, M.mem x ν →
      ∃ ξ b, M.mem ξ ν ∧ Rd_entry_d ξ b B ∧ M.mem x b)
    (finiteNormalForm :
      ∀ A seed hull,
        Rd_entry_d ν₁ A G →
        (∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) →
        Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull →
        M.mem ν hull →
        ∃ c d term,
          M.mem c ν ∧
            (∃ n, M.mem n ω ∧ Fn0_d n A d) ∧
            Js_gap_term_value_d V ω T K term c d ν)
    (skolemWitness :
      ∀ A J b c d term ξ Aξ Jξ bξ,
        Rd_entry_d ν₁ A G →
        Rd_entry_d ν₁ J H →
        Rd_entry_d ν₁ b B →
        M.mem c ν →
        (∃ n, M.mem n ω ∧ Fn0_d n A d) →
        Js_gap_term_value_d V ω T K term c d ν →
        M.mem ξ ν →
        Rd_entry_d ξ Aξ G →
        Rd_entry_d ξ Jξ H →
        Rd_entry_d ξ bξ B →
        Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J →
        Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K Aξ Jξ →
        M.MemberSubset A Aξ →
        M.MemberSubset J Jξ →
        M.mem bξ ν →
        M.mem c bξ →
        M.mem ν b →
        M.mem bξ Jξ →
        M.mem b Jξ →
        (∀ i x, Rd_entry_d i x d → M.mem x Jξ) →
        ∃ e y,
          M.mem e Jξ ∧ M.mem e bξ ∧ M.mem bξ y ∧ M.mem y b ∧
            Js_gap_term_value_d V ω T K term e d y) :
    ∃ A seed hull,
      Rd_entry_d ν₁ A G ∧ Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A ∧
      (∀ x, M.mem x seed ↔ M.mem x ν ∨ M.mem x A) ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K seed hull ∧ ¬ M.mem ν hull := by
  exact js_thick_gap_closure_point_not_mem_l V archive.history hω hΩ hν hν₁Ordinal hν₁ hν₂
    δX ΩX νΩ graph thickSpec defSpec zeroEmpty zeroRow defBelowZeroGap closed unbounded
    (js_thick_gap_seed_archive_decreasing_l V archive) finiteNormalForm skolemWitness

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
