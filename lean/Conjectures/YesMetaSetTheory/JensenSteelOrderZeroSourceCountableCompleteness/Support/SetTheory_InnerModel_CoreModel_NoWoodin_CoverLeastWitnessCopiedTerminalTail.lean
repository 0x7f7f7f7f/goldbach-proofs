import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessStrategyBranchAnchoring

/-! # Claim 5.4：从终端图构造实际复制尾段

先从 terminal 记录的一致前缀并图与下侧极限锥读出实际清洁尾段。尾段的
严格共尾性来自极限树序，下侧入腿来自实际映射图；复制方阵随后把每条
下侧入腿送到上侧新极限。最后把同一尾段送入策略枝锚点消费者。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 下侧极限锥的实际清洁尾段，连同由复制方阵产生的上侧入腿。

输出的 `Tail` 不是额外指标集：它的成员性由原极限树中的真实入腿、根序和
有限下降集精确给出。严格共尾性、下侧入腿和上侧入腿均在结论中实际构造。 -/
theoremₛ js_cover_copy_tail_from_limit_graph_l
    {ω a δ F B W β T Q G E A K N L D Δ Fcopy : M.Domain}
    {u V Urow : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (lowerTop : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (lowerMaps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (δlower : M.mem δ β)
    (mergeRead : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) →
      ∀ i j, Rd_entry_d i j T ↔
        Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (sameLowerDrops : D = V 9)
    (limit : M.IsLimitOrdinal δ) (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (V 9))
    (copy : Js_cover_copy_rows_d Z ω β Q G (Urow 2) (Urow 3) Fcopy) :
    ∃ Tail,
      (∀ i, M.mem i Tail ↔ M.mem i δ ∧ Rd_entry_d i δ T ∧
        M.mem a i ∧ M.MemberSubset Δ i) ∧
      M.MemberSubset Tail δ ∧
      (∀ i, M.mem i δ → ∃ j, M.mem j Tail ∧ M.mem i j) ∧
      (∀ i, M.mem i Tail → ∃ f, It_map_d G i δ f) ∧
      (∀ i, M.mem i Tail → ∃ g, It_map_d (Urow 3) i δ g) := by
  obtain_dep ⟨b, branch, readB⟩ := source.union_readback_l Z un
  have certified := un.certify_l Z (source.family.to_cover_prefix_family_l Z)
  have tree := un.length ▸ certified.tree
  have readCurrentDrop : ∀ i, M.mem i Δ ↔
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
  have noTopDrop : ¬ M.mem δ D := by
    intro hd
    exact KP.mem_irrefl_d (ZF.modelsKP Z) δ (tree.drop_bound δ (sameLowerDrops ▸ hd)).1
  obtain_dep ⟨Tail, _, readTail, _, _, cofinalTail, availableTail⟩ :=
    js_phalanx_limit_tail_l Z lowerTop lowerMaps δlower tree.last_root
      limit finite readCurrentDrop noTopDrop
  have inside : M.MemberSubset Tail δ := fun i hi => ((readTail i).mp hi).1
  have lowerLegs (i : M.Domain) (hi : M.mem i Tail) : ∃ f, It_map_d G i δ f :=
    availableTail i δ hi ((readTail i).mp hi).2.1 (lowerTop.order.refl δ δlower)
  have upperLegs (i : M.Domain) (hi : M.mem i Tail) :
      ∃ g, It_map_d (Urow 3) i δ g := by
    obtain_dep ⟨f, hf⟩ := lowerLegs i hi
    obtain_dep ⟨g, hg, _⟩ := copy.square i δ f
      (lowerTop.order.ordinal.transitive δ δlower i (inside i hi)) δlower hf
    exact ⟨g, hg⟩
  exact ⟨Tail, readTail, inside, cofinalTail, lowerLegs, upperLegs⟩

/-- 把实际复制尾段认证为策略枝中的严格共尾指标集。

上侧终端边由复制方阵产生的实际映射读回；策略枝的共尾性和向下闭包性
把尾段全部放进策略枝。结论同时给出尾段的精确成员性读回。 -/
theoremₛ js_cover_eligible_copy_tail_from_terminal_graph_l
    {ω a δ F B W β T Q G E A K N L D Δ Fcopy strategy : M.Domain}
    {u V Urow : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (lowerTop : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (lowerMaps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (δlower : M.mem δ β)
    (mergeRead : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) →
      ∀ i j, Rd_entry_d i j T ↔
        Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (sameLowerDrops : D = V 9)
    (limit : M.IsLimitOrdinal δ) (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (V 9))
    (copy : Js_cover_copy_rows_d Z ω β Q G (Urow 2) (Urow 3) Fcopy)
    (tailEligible : ∀ i, M.mem i δ → Rd_entry_d i δ T → M.mem a i →
      M.MemberSubset Δ i → M.mem i strategy) :
    ∃ Idx,
      (∀ i, M.mem i Idx ↔
        (M.mem i δ ∧ Rd_entry_d i δ T ∧ M.mem a i ∧ M.MemberSubset Δ i) ∧
          M.mem i strategy) ∧
      M.MemberSubset Idx δ ∧
      (∀ i, M.mem i δ → ∃ j, M.mem j Idx ∧ M.mem i j) ∧
      (∀ i, M.mem i Idx → M.mem i strategy) ∧
      (∀ i, M.mem i Idx → ∃ f, It_map_d G i δ f) ∧
      (∀ i, M.mem i Idx → ∃ g, It_map_d (Urow 3) i δ g) := by
  obtain_dep ⟨Idx, readIdx, inside, cofinal, lowerLegs, upperLegs⟩ :=
    js_cover_copy_tail_from_limit_graph_l Z source un lowerTop lowerMaps δlower
      mergeRead sameLowerDrops limit finite readDrop copy
  have strategyIdx (i : M.Domain) (hi : M.mem i Idx) : M.mem i strategy := by
    obtain ⟨hiδ, edge, hai, drops⟩ := (readIdx i).mp hi
    exact tailEligible i hiδ edge hai drops
  refine ⟨Idx, ?_, inside, cofinal, strategyIdx, lowerLegs, upperLegs⟩
  intro i
  constructor
  · intro hi
    exact ⟨(readIdx i).mp hi, strategyIdx i hi⟩
  · rintro ⟨hi, _⟩
    exact (readIdx i).mpr hi

/-- 若上侧策略枝已有终端边，则由复制入腿实际推出上述 eligibility 证书。 -/
theoremₛ js_cover_eligible_copy_tail_of_strategy_top_l
    {ω a δ F B W β α T Q G E A K N L D Δ Fcopy strategy : M.Domain}
    {u V Urow : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (lowerTop : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (lowerMaps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (upperTree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (δlower : M.mem δ β)
    (mergeRead : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) →
      ∀ i j, Rd_entry_d i j T ↔
        Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (sameLowerDrops : D = V 9)
    (limit : M.IsLimitOrdinal δ) (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (V 9))
    (copy : Js_cover_copy_rows_d Z ω β Q G (Urow 2) (Urow 3) Fcopy)
    (strategyBranch : It_branch_d δ (Urow 1) strategy)
    (strategyTop : ∀ i, M.mem i strategy → Rd_entry_d i δ (Urow 1)) :
    ∃ Idx,
      (∀ i, M.mem i Idx ↔
        (M.mem i δ ∧ Rd_entry_d i δ T ∧ M.mem a i ∧ M.MemberSubset Δ i) ∧
          M.mem i strategy) ∧
      M.MemberSubset Idx δ ∧
      (∀ i, M.mem i δ → ∃ j, M.mem j Idx ∧ M.mem i j) ∧
      (∀ i, M.mem i Idx → M.mem i strategy) ∧
      (∀ i, M.mem i Idx → ∃ f, It_map_d G i δ f) ∧
      (∀ i, M.mem i Idx → ∃ g, It_map_d (Urow 3) i δ g) := by
  obtain_dep ⟨Idx, readIdx, _, _, lowerLegs, upperLegs⟩ :=
    js_cover_copy_tail_from_limit_graph_l Z source un lowerTop lowerMaps δlower
      mergeRead sameLowerDrops limit finite readDrop copy
  have tailEligible (i : M.Domain) (hiδ : M.mem i δ)
      (edge : Rd_entry_d i δ T) (hai : M.mem a i)
      (drops : M.MemberSubset Δ i) : M.mem i strategy := by
    have hi : M.mem i Idx := (readIdx i).mpr ⟨hiδ, edge, hai, drops⟩
    obtain_dep ⟨g, hg⟩ := upperLegs i hi
    have topi := upperTree.map_order i δ g hg
    obtain_dep ⟨k, hk, hik⟩ := limit.2.2 i hiδ
    obtain_dep ⟨j, hj, above⟩ := strategyBranch.cofinal k hk
    have hij : M.mem i j := by
      rcases above with eq | hkj
      · simpa only [eq] using hik
      · exact (limit.1.mem (strategyBranch.subset j hj)).transitive k hkj i hik
    rcases upperTree.order.chain i j δ topi (strategyTop j hj) with ij | ji
    · exact strategyBranch.down i j ij hj
    · rcases upperTree.order.forward j i ji with eq | hji
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (eq ▸ hij)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i
          ((limit.1.mem hiδ).transitive j hji i hij)).elim
  exact js_cover_eligible_copy_tail_from_terminal_graph_l Z source un lowerTop
    lowerMaps δlower mergeRead sameLowerDrops limit finite readDrop copy tailEligible

/-- 实际消费者：把终端图产生的共尾复制尾段送入 Round 85 策略枝锚点。

与 `js_least_witness_passive_limit_common_of_indexed_limit_copy_l` 相比，
本定理不再接受 `Idx`、其严格共尾性、策略指标成员性或下侧入腿作为前提；
这些数据全部由前面的终端图生产者实际构造。 -/
theoremₛ js_least_witness_passive_limit_common_of_terminal_graph_copy_l
    {ω a δ F B W β α T Q G E A K N L D Δ Fcopy d' Y' S' strategy : M.Domain}
    {u V Urow : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (lowerTop : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (lowerMaps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (upperTree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (δlower : M.mem δ β) (δupper : M.mem δ α)
    (mergeRead : ∀ {b : M.Domain}, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) →
      ∀ i j, Rd_entry_d i j T ↔
        Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (sameLowerDrops : D = V 9)
    (readModels : ∀ i c, M.mem i δ → (Rd_entry_d i c Q ↔ Rd_entry_d i c (V 2)))
    (readMaps : ∀ i j f, M.mem j δ → (It_map_d G i j f ↔ It_map_d (V 3) i j f))
    (successorRows : ∀ i j, M.mem j δ → M.mem a j → M.SuccessorOf j i →
      ∃ k c b b₀ d p κ L F degree c' b' b₀' d' p' κ' L' F' degree',
        Js_phalanx_applied_step_d (V 1) (V 2) (V 4) (V 5) (V 6) (V 9)
          i j k c b b₀ d p κ L F degree ∧
        Js_phalanx_applied_step_d (Urow 1) (Urow 2) (Urow 4) (Urow 5) (Urow 6) (Urow 9)
          i j k c' b' b₀' d' p' κ' L' F' degree' ∧
        (b₀ = b → b₀' = b'))
    (lowerLimitRows : ∀ ell, M.mem ell δ → M.mem a ell → M.IsLimitOrdinal ell →
      ∃ J, M.MemberSubset J ell ∧
        (∀ i, M.mem i ell → ∃ j, M.mem j J ∧ (i = j ∨ M.mem i j)) ∧
        (∀ j, M.mem j J → ∃ f, It_map_d (V 3) j ell f))
    (limit : M.IsLimitOrdinal δ) (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (V 9))
    (copy : Js_cover_copy_rows_d Z ω β Q G (Urow 2) (Urow 3) Fcopy)
    (tailEligible : ∀ i, M.mem i δ → Rd_entry_d i δ T → M.mem a i →
      M.MemberSubset Δ i → M.mem i strategy)
    (strategyBranch : It_branch_d δ (Urow 1) strategy)
    (upperMaps : Js_phalanx_actual_maps_d Z ω a (Urow 1) (Urow 2) (Urow 3) (Urow 9))
    (dropSteps : ∀ i, M.mem i (Urow 9) → ∃ j, M.SuccessorOf i j)
    (coverage : It_limit_d (Urow 1) (Urow 2) (Urow 3) δ)
    (upperLiteral : ∀ i c, Rd_entry_d i c (Urow 2) → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (row : Rd_entry_d δ d' (Urow 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S') :
    ∃ b Tail B₀ d Y S P,
      It_branch_d δ (V 1) b ∧ strategy = b ∧
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) ∧
      (∀ i, M.mem i δ → ∃ j f g, M.mem j Tail ∧ M.mem j b ∧ M.mem j strategy ∧
        M.mem i j ∧ It_map_d G j δ f ∧ It_map_d (Urow 3) j δ g) ∧
      (∀ i, M.mem i B₀ ↔ Js_phalanx_limit_index_d a b (V 1) (V 9) i) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B₀ (V 2) (V 3) d Y S P := by
  obtain_dep ⟨Idx, _, insideIdx, cofinalIdx, strategyIdx, lowerLegs, _⟩ :=
    js_cover_eligible_copy_tail_from_terminal_graph_l Z source un lowerTop lowerMaps
      δlower mergeRead sameLowerDrops limit finite readDrop copy tailEligible
  exact js_least_witness_passive_limit_common_of_indexed_limit_copy_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (lowerMaps := lowerMaps)
    (upperTree := upperTree) (δlower := δlower) (δupper := δupper)
    (mergeRead := mergeRead) (sameLowerDrops := sameLowerDrops)
    (readModels := readModels) (readMaps := readMaps)
    (successorRows := successorRows) (lowerLimitRows := lowerLimitRows)
    (limit := limit) (finite := finite) (readDrop := readDrop)
    (copy := copy) (strategyBranch := strategyBranch)
    (insideIdx := insideIdx)
    (cofinalIdx := fun i hi => by
      obtain ⟨j, hj, hij⟩ := cofinalIdx i hi
      exact ⟨j, hj, hij⟩)
    (strategyIdx := strategyIdx) (lowerLegs := lowerLegs)
    (upperMaps := upperMaps) (dropSteps := dropSteps) (coverage := coverage)
    (upperLiteral := upperLiteral) (row := row) (target := target)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
