import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullSourceNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessTerminalLegsFromColimit

/-! # Claim 5.4：上侧实际分枝与有限下降集之间的尾段几何

先在原下侧加顶树中截出末根和有限下降集之上的实际尾段，再把上侧策略枝的
成员性加入分离谓词。上侧真实树边使每个下侧清洁点落在策略枝上；同一有限
下降集在两侧的精确读回则把尾段直接送入既有上侧终端入腿生产者。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从实际下侧尾段、有限下降集和实际策略枝构造共尾共同指标集。

`genuineUpperEdges` 只要求下侧清洁点在上侧树中确有入边；它不是共尾尾段假设。
输出中的 `Idx` 由内部分离谓词定义，并且同时在两侧有实际终端入腿。 -/
theoremₛ js_cover_upper_branch_tail_geometry_l
    {ω a δ β α T Q G E Applied Degree N L D Δ strategy : M.Domain}
    {Urow : Fin 11 → M.Domain}
    (lowerTop : Js_phalanx_tables_d Z a β T Q G E Applied Degree N L D)
    (lowerMaps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (upperTree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (upperMaps : Js_phalanx_actual_maps_d Z ω a (Urow 1) (Urow 2) (Urow 3) (Urow 9))
    (δlower : M.mem δ β) (δupper : M.mem δ α)
    (haδ : M.mem a δ) (limit : M.IsLimitOrdinal δ)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (lowerReadDrop : ∀ i, M.mem i Δ ↔
      M.mem i δ ∧ Rd_entry_d i δ T ∧ M.mem i D)
    (upperReadDrop : ∀ i, M.mem i Δ ↔
      M.mem i δ ∧ Rd_entry_d i δ (Urow 1) ∧ M.mem i (Urow 9))
    (upperBranch : It_branch_d δ (Urow 1) strategy)
    (upperTop : ∀ i, M.mem i strategy → Rd_entry_d i δ (Urow 1))
    (genuineUpperEdges : ∀ i, M.mem i δ → Rd_entry_d i δ T →
      M.mem a i → M.MemberSubset Δ i → Rd_entry_d i δ (Urow 1))
    (noLowerDrop : ¬ M.mem δ D)
    (upperDropSteps : ∀ r, M.mem r (Urow 9) → ∃ i, M.SuccessorOf r i) :
    ∃ Idx m,
      M.mem m δ ∧
      M.MemberSubset Δ m ∧
      (∀ i, M.mem i Idx ↔
        M.mem i δ ∧ Rd_entry_d i δ T ∧ M.mem a i ∧
          M.MemberSubset Δ i ∧ M.mem i strategy) ∧
      M.MemberSubset Idx δ ∧
      (∀ i, M.mem i δ → ∃ j, M.mem j Idx ∧ M.mem i j) ∧
      (∀ i, M.mem i Idx → M.mem i strategy) ∧
      (∀ i, M.mem i Idx → ∃ f, It_map_d G i δ f) ∧
      (∀ i, M.mem i Idx → ∃ g, It_map_d (Urow 3) i δ g) := by
  have dropSubset : M.MemberSubset Δ δ := fun r hr => ((lowerReadDrop r).mp hr).1
  have dropBound : ∃ m, M.mem m δ ∧ M.MemberSubset Δ m := by
    by_cases nonempty : ∃ r, M.mem r Δ
    · obtain_dep ⟨m, hm, greatest⟩ :=
        ZF.finite_max_l (kp_pair_l (ZF.modelsKP Z)) Z lowerMaps.omega limit.1 finite dropSubset nonempty
      obtain_dep ⟨bound, hbound, hmb⟩ := limit.2.2 m (dropSubset m hm)
      refine ⟨bound, hbound, ?_⟩
      intro r hr
      rcases greatest r hr with hrm | he
      · exact (limit.1.mem hbound).transitive m hmb r hrm
      · exact he ▸ hmb
    · exact ⟨a, haδ, fun r hr => (nonempty ⟨r, hr⟩).elim⟩
  obtain_dep ⟨m, hmδ, hmΔ⟩ := dropBound
  obtain_dep ⟨H, _, readH, _, _, cofinal, available⟩ :=
    js_phalanx_limit_tail_l Z lowerTop lowerMaps δlower haδ limit finite
      lowerReadDrop noLowerDrop
  have upperMem (i : M.Domain) (hiδ : M.mem i δ)
      (hiEdge : Rd_entry_d i δ T) (hai : M.mem a i)
      (hiDrops : M.MemberSubset Δ i) : M.mem i strategy := by
    have upperEdge := genuineUpperEdges i hiδ hiEdge hai hiDrops
    obtain_dep ⟨k, hk, hik⟩ := limit.2.2 i hiδ
    obtain_dep ⟨j, hj, above⟩ := upperBranch.cofinal k hk
    have hij : M.mem i j := by
      rcases above with eq | hkj
      · simpa only [eq] using hik
      · exact (limit.1.mem (upperBranch.subset j hj)).transitive k hkj i hik
    rcases upperTree.order.chain i j δ upperEdge (upperTop j hj) with ij | ji
    · exact upperBranch.down i j ij hj
    · rcases upperTree.order.forward j i ji with eq | hji
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (eq ▸ hij)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i
          ((limit.1.mem hiδ).transitive j hji i hij)).elim
  obtainₛ Idx, readIdx := ⟪i ∈ δ |
    Rd_entry_d(i, δ, T) ∧ a ∈ i ∧ (∀ r ∈ Δ, r ∈ i) ∧ i ∈ strategy⟫ using (kp_pair_l (ZF.modelsKP Z))
  have readGeometry (i : M.Domain) : M.mem i Idx ↔
      M.mem i δ ∧ Rd_entry_d i δ T ∧ M.mem a i ∧ M.MemberSubset Δ i := by
    constructor
    · intro hi
      have h := (readIdx i).mp hi
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    · rintro ⟨hi, edge, hai, drops⟩
      exact (readIdx i).mpr ⟨hi, edge, hai, drops, upperMem i hi edge hai drops⟩
  have insideIdx : M.MemberSubset Idx δ := fun i hi => ((readGeometry i).mp hi).1
  have idxInH (i : M.Domain) (hi : M.mem i Idx) : M.mem i H :=
    (readH i).mpr ((readGeometry i).mp hi)
  have cofinalIdx : ∀ i, M.mem i δ → ∃ j, M.mem j Idx ∧ M.mem i j := by
    intro i hi
    obtain_dep ⟨j, hj, hij⟩ := cofinal i hi
    exact ⟨j, (readGeometry j).mpr ((readH j).mp hj), hij⟩
  have lowerLegs (i : M.Domain) (hi : M.mem i Idx) : ∃ f, It_map_d G i δ f :=
    available i δ (idxInH i hi) ((readGeometry i).mp hi).2.1
      (lowerTop.order.refl δ δlower)
  have upperLegs (i : M.Domain) (hi : M.mem i Idx) :
      ∃ g, It_map_d (Urow 3) i δ g := by
    have geom := (readGeometry i).mp hi
    exact js_cover_terminal_upper_legs_of_selected_tail_l Z upperTree upperMaps
      δupper haδ limit finite upperReadDrop insideIdx
      (fun j hj => ((readGeometry j).mp hj).2.2.1)
      (fun j hj => ((readGeometry j).mp hj).2.2.2)
      (fun j hj => genuineUpperEdges j ((readGeometry j).mp hj).1
        ((readGeometry j).mp hj).2.1 ((readGeometry j).mp hj).2.2.1
        ((readGeometry j).mp hj).2.2.2)
      upperDropSteps i hi
  exact ⟨Idx, m, hmδ, hmΔ, readIdx, insideIdx, cofinalIdx,
    fun i hi => ((readIdx i).mp hi).2.2.2.2, lowerLegs, upperLegs⟩

/-- 实际消费者：用上侧策略枝构造的共同尾段替换终端复制结果的手选指标集。

下侧下降集读回由 terminal 记录的并枝和 `mergeRead` 实际推出；上侧入腿由
`js_cover_terminal_upper_legs_of_selected_tail_l` 生产，再送入既有 actual-limit
消费者。全枝相等既不是输入，也不是本定理的结论。 -/
theoremₛ js_cover_terminal_actual_limit_of_upper_branch_tail_l
    {ω a δ F B W β α T Q G E Applied Degree N L D Δ Harc d' Y' S' strategy : M.Domain}
    {u V Urow : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (lowerTop : Js_phalanx_tables_d Z a β T Q G E Applied Degree N L D)
    (lowerMaps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (upperTree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (δlower : M.mem δ β) (δupper : M.mem δ α)
    (successorRows : ∀ i j, M.mem j δ → M.mem a j → M.SuccessorOf j i →
      ∃ k c b b₀ d p κ L F degree c' b' b₀' d' p' κ' L' F' degree',
        Js_phalanx_applied_step_d (V 1) (V 2) (V 4) (V 5) (V 6) (V 9)
          i j k c b b₀ d p κ L F degree ∧
        Js_phalanx_applied_step_d (Urow 1) (Urow 2) (Urow 4) (Urow 5) (Urow 6) (Urow 9)
          i j k c' b' b₀' d' p' κ' L' F' degree' ∧
        (b₀ = b → b₀' = b'))
    (limitRows : ∀ ell, M.mem ell δ → M.mem a ell → M.IsLimitOrdinal ell →
      ∃ B₀, M.MemberSubset B₀ ell ∧
        (∀ i, M.mem i ell → ∃ j, M.mem j B₀ ∧ (i = j ∨ M.mem i j)) ∧
        (∀ j, M.mem j B₀ → ∃ f, It_map_d (V 3) j ell f) ∧
        (∀ j, M.mem j B₀ → ∃ f, It_map_d (Urow 3) j ell f))
    (limit : M.IsLimitOrdinal δ)
    (mergeRead : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) →
      ∀ i j, Rd_entry_d i j T ↔
        Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (sameLowerDrops : D = V 9)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (V 9))
    (haδ : M.mem a δ)
    (upperReadDrop : ∀ i, M.mem i Δ ↔
      M.mem i δ ∧ Rd_entry_d i δ (Urow 1) ∧ M.mem i (Urow 9))
    (upperBranch : It_branch_d δ (Urow 1) strategy)
    (upperTop : ∀ i, M.mem i strategy → Rd_entry_d i δ (Urow 1))
    (genuineUpperEdges : ∀ i, M.mem i δ → Rd_entry_d i δ T →
      M.mem a i → M.MemberSubset Δ i → Rd_entry_d i δ (Urow 1))
    (archive : Js_cover_prefix_copy_archive_d Z ω F (Urow 2) (Urow 3) Harc)
    (upperMaps : Js_phalanx_actual_maps_d Z ω a (Urow 1) (Urow 2) (Urow 3) (Urow 9))
    (dropSteps : ∀ r, M.mem r (Urow 9) → ∃ i, M.SuccessorOf r i)
    (coverage : It_limit_d (Urow 1) (Urow 2) (Urow 3) δ)
    (upperLiteral : ∀ i c, Rd_entry_d i c (Urow 2) → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (row : Rd_entry_d δ d' (Urow 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S') :
    ∃ Fcopy b B' P' B₀ J A p H R q C Vlim d Y S e r P j,
      M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) b Fcopy ∧
      Js_cover_copy_rows_d Z ω b (V 2) (V 3) (Urow 2) (Urow 3) Fcopy ∧
      (∀ index value : M.Domain, Rd_entry_d index value Fcopy ↔
        M.mem index b ∧
        ∃ n s packed, Rd_entry_d n s Harc ∧ Rt_tuple_d (n := 11) packed s ∧
          Rd_entry_d index value (packed (Fin.last 11))) ∧
      It_branch_d δ (V 1) b ∧
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) ∧
      (∀ i, M.mem i B' ↔ Js_phalanx_limit_index_d a b (Urow 1) (Urow 9) i) ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B' (Urow 2) (Urow 3) d' Y' S' P' ∧
      (∀ i f, Rd_entry_d i f P' ↔ M.mem i δ ∧ It_map_d (Urow 3) i δ f) ∧
      (∀ i, M.mem i B₀ ↔ Js_phalanx_limit_index_d a b (V 1) (V 9) i) ∧
      M.MemberSubset B₀ B' ∧
      (∀ i k, Rd_entry_d i k J ↔ M.mem i B₀ ∧ M.mem k B₀ ∧ Rd_entry_d i k (V 1)) ∧
      It_system_d B₀ J (V 2) (V 3) A p H R ∧
      Di_limit_d A p H R q C Vlim ∧ Di_classes_d A H q ∧ Wf_rel_d C Vlim ∧
      Wc_graph_d C Vlim e ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ M.TransitiveSet Y ∧ Di_limit_d A p H R r Y S ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B₀ (V 2) (V 3) d Y S P ∧
      (∀ t y, Rd_entry_d t y r ↔ M.mem t A ∧ ∃ z, Rd_entry_d t z q ∧ Rd_entry_d z y e) ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i B₀ ∧ It_project_d r i f) ∧
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d d' Y Y' j ∧
      ∀ i f u v x x' y y', Rd_entry_d i f P → Rd_entry_d i u Fcopy → Rd_entry_d i v P' →
        Rd_entry_d x y f → Rd_entry_d x x' u → Rd_entry_d x' y' v → Rd_entry_d y y' j := by
  obtain_dep ⟨b, branch, readB⟩ := source.union_readback_l Z un
  have certified := un.certify_l Z (source.family.to_cover_prefix_family_l Z)
  have tree := un.length ▸ certified.tree
  have lowerReadDrop : ∀ i, M.mem i Δ ↔
      M.mem i δ ∧ Rd_entry_d i δ T ∧ M.mem i D := by
    intro i
    constructor
    · intro hi
      obtain ⟨hib, hd⟩ := (readDrop b branch readB i).mp hi
      exact ⟨branch.subset i hib,
        (mergeRead branch readB i δ).mpr (Or.inr ⟨rfl, Or.inr hib⟩),
        sameLowerDrops.symm ▸ hd⟩
    · rintro ⟨hi, edge, hd⟩
      rcases (mergeRead branch readB i δ).mp edge with old | ⟨_, eq | hib⟩
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (tree.order.bound i δ old).2).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (eq ▸ hi)).elim
      · exact (readDrop b branch readB i).mpr ⟨hib, sameLowerDrops ▸ hd⟩
  have noLowerDrop : ¬ M.mem δ D := by
    intro h
    exact KP.mem_irrefl_d (ZF.modelsKP Z) δ (tree.drop_bound δ (sameLowerDrops ▸ h)).1
  obtain_dep ⟨Idx, _, _, _, _, insideIdx, cofinalIdx, _, lowerLegs, upperLegs⟩ :=
    js_cover_upper_branch_tail_geometry_l Z lowerTop lowerMaps upperTree upperMaps
      δlower δupper haδ limit finite lowerReadDrop upperReadDrop upperBranch upperTop
      genuineUpperEdges noLowerDrop dropSteps
  exact js_cover_terminal_actual_limit_of_prefix_archive_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (upperTree := upperTree)
    (δupper := δupper) (successorRows := successorRows) (limitRows := limitRows)
    (limit := limit) (insideIdx := insideIdx) (cofinalIdx := fun i hi => by
      obtain ⟨j, hj, hij⟩ := cofinalIdx i hi
      exact ⟨j, hj, Or.inr hij⟩)
    (lowerLegs := lowerLegs) (upperLegs := upperLegs) (mergeRead := mergeRead)
    (finite := finite) (readDrop := readDrop) (archive := archive)
    (upperMaps := upperMaps) (dropSteps := dropSteps) (coverage := coverage)
    (upperLiteral := upperLiteral) (row := row) (target := target)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
