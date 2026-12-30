import Conjectures.YesMetaSetTheory.JensenSteelInternalCollapsePowerBounds.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessComparisonStrategyLimitRow
import Conjectures.YesMetaSetTheory.JensenSteelInternalCollapsePowerBounds.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessStrategyTopFromExtension

/-! # Claim 5.4：实际策略枝的终端前驱读回

实际扩展记录先通过既有生产者给出策略枝的逐点终端边。策略枝的共尾性、
上侧树在共同终端处的线性，以及枝的向下闭合性随后给出精确的双向读回。
原 terminal 并枝仍由前缀并图实际读出，不作为独立输入；精确读回最终送入
已接受的极限复制档案消费者。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 策略枝的逐点终端边与共尾性共同给出终端的严格前驱读回。 -/
theoremₛ js_cover_upper_terminal_readback_of_strategy_top_l
    {a δ α strategy : M.Domain} {Urow : Fin 11 → M.Domain}
    (upperTree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (limit : M.IsLimitOrdinal δ)
    (strategyBranch : It_branch_d δ (Urow 1) strategy)
    (strategyTop : ∀ i, M.mem i strategy → Rd_entry_d i δ (Urow 1)) :
    ∀ i, M.mem i δ → (Rd_entry_d i δ (Urow 1) ↔ M.mem i strategy) := by
  intro i hiδ
  constructor
  · intro hiTop
    obtain_dep ⟨k, hkδ, hik⟩ := limit.2.2 i hiδ
    obtain_dep ⟨j, hj, hkj⟩ := strategyBranch.cofinal k hkδ
    have hij : M.mem i j := by
      rcases hkj with eq | hkj
      · simpa only [eq] using hik
      · exact (limit.1.mem (strategyBranch.subset j hj)).transitive k hkj i hik
    have hjTop : Rd_entry_d j δ (Urow 1) := strategyTop j hj
    rcases upperTree.order.chain i j δ hiTop hjTop with hijEdge | hjiEdge
    · exact strategyBranch.down i j hijEdge hj
    · rcases upperTree.order.forward j i hjiEdge with eq | hji
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (eq ▸ hij)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i
          ((limit.1.mem hiδ).transitive j hji i hij)).elim
  · exact strategyTop i

/-- 实际扩展顶边、实际清洁尾段与极限复制档案的共同消费者。

本定理不接受 `terminalRead`、`strategyTop` 或预先指定的 terminal 并枝。
它调用实际扩展顶边生产者，构造双向终端读回，并由同一清洁尾段生产档案
消费者所需的 `selected`。上侧有限下降轨迹仍以 `upperFinite` 和
`upperDrops` 的精确形式输入；`noUpperTopDrop` 由后继步条件实际推出。 -/
theoremₛ js_least_witness_passive_limit_common_of_archive_actual_extension_l
    {ω a δ F B W β α T Q G E A K N L D Δ Δupper H Fcopy₀ strategy : M.Domain}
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
    (copy : Js_cover_copy_rows_d Z ω β Q G (Urow 2) (Urow 3) Fcopy₀)
    (strategyBranch : It_branch_d δ (Urow 1) strategy)
    (strategyTips : ∀ {n r i : M.Domain} {v : Fin 11 → M.Domain},
      Rd_entry_d n r F → Rt_tuple_d v r → M.SuccessorOf (v 0) i → M.mem i strategy)
    (archive : Js_cover_prefix_copy_archive_d Z ω F (Urow 2) (Urow 3) H)
    (rootBefore : M.mem a δ)
    (upperFinite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δupper)
    (upperDrops : ∀ i, M.mem i Δupper ↔
      M.mem i δ ∧ M.mem i strategy ∧ M.mem i (Urow 9))
    (upperMaps : Js_phalanx_actual_maps_d Z ω a (Urow 1) (Urow 2) (Urow 3) (Urow 9))
    (dropSteps : ∀ r, M.mem r (Urow 9) → ∃ i, M.SuccessorOf r i)
    (coverage : It_limit_d (Urow 1) (Urow 2) (Urow 3) δ)
    (upperLiteral : ∀ i c, Rd_entry_d i c (Urow 2) → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c) :
    ∃ Fcopy b B₀ d Y S P,
      M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) δ Fcopy ∧
      Js_cover_copy_rows_d Z ω δ (V 2) (V 3) (Urow 2) (Urow 3) Fcopy ∧
      (∀ index value : M.Domain, Rd_entry_d index value Fcopy ↔
        ∃ n s packed, Rd_entry_d n s H ∧ Rt_tuple_d (n := 11) packed s ∧
          Rd_entry_d index value (packed (Fin.last 11))) ∧
      It_branch_d δ (V 1) b ∧
      (∀ {n r i : M.Domain} {v : Fin 11 → M.Domain},
        Rd_entry_d n r F → Rt_tuple_d v r → M.SuccessorOf (v 0) i → M.mem i b) ∧
      (∀ i, M.mem i B₀ ↔ Js_phalanx_limit_index_d a b (V 1) (V 9) i) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B₀ (V 2) (V 3) d Y S P := by
  obtain_dep ⟨b, branch, readB⟩ := source.union_readback_l Z un
  have anchored := js_cover_strategy_top_of_terminal_copy_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (lowerMaps := lowerMaps)
    (upperTree := upperTree) (δlower := δlower) (δupper := δupper)
    (mergeRead := mergeRead) (sameLowerDrops := sameLowerDrops)
    (readModels := readModels) (readMaps := readMaps)
    (successorRows := successorRows) (lowerLimitRows := lowerLimitRows)
    (limit := limit) (finite := finite) (readDrop := readDrop)
    (copy := copy) (strategyBranch := strategyBranch) (strategyTips := strategyTips)
  have terminalRead := js_cover_upper_terminal_readback_of_strategy_top_l Z
    (upperTree := upperTree) (limit := limit)
    (strategyBranch := strategyBranch) (strategyTop := anchored.1)
  have certified := un.certify_l Z (source.family.to_cover_prefix_family_l Z)
  have tree := un.length ▸ certified.tree
  obtain_dep ⟨Idx, _, insideIdx, cofinalIdx, _, lowerLegs, upperLegs⟩ :=
    js_cover_eligible_copy_tail_of_strategy_top_l Z source un lowerTop lowerMaps
      upperTree δlower mergeRead sameLowerDrops limit finite readDrop copy
      strategyBranch anchored.1
  have selected : ∀ i, M.mem i δ →
      ∃ j, M.mem j b ∧ Rd_entry_d j δ (Urow 1) ∧ (i = j ∨ M.mem i j) := by
    intro i hi
    obtain_dep ⟨j, hj, hij⟩ := cofinalIdx i hi
    have hjb : M.mem j b := by
      obtain_dep ⟨f, hf⟩ := lowerLegs j hj
      have lowerEdge : Rd_entry_d j δ T := lowerTop.map_order j δ f hf
      rcases (mergeRead branch readB j δ).mp lowerEdge with old | ⟨_, eq | hjb⟩
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (tree.order.bound j δ old).2).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (eq ▸ insideIdx j hj)).elim
      · exact hjb
    obtain_dep ⟨g, hg⟩ := upperLegs j hj
    exact ⟨j, hjb, upperTree.map_order j δ g hg, Or.inr hij⟩
  have oldBound := lowerTop.order.ordinal.transitive δ δlower
  have prefixCopy : Js_cover_copy_rows_d Z ω δ (V 2) (V 3) (Urow 2) (Urow 3) Fcopy₀ := by
    refine ⟨copy.function, fun i hi => copy.total i (oldBound i hi), ?_, ?_⟩
    · intro i p c X R d Y S ip ic id lower upper
      have hi : M.mem i δ := (tree.model_domain i).mpr ⟨c, ic⟩
      exact copy.typed i p c X R d Y S ip ((readModels i c hi).mpr ic) id lower upper
    · intro i j f hi hj hf
      exact copy.square i j f (oldBound i hi) (oldBound j hj) ((readMaps i j f hj).mpr hf)
  have limitRows : ∀ ell, M.mem ell δ → M.mem a ell → M.IsLimitOrdinal ell →
      ∃ B₀, M.MemberSubset B₀ ell ∧
        (∀ i, M.mem i ell → ∃ j, M.mem j B₀ ∧ (i = j ∨ M.mem i j)) ∧
        (∀ j, M.mem j B₀ → ∃ f, It_map_d (V 3) j ell f) ∧
        (∀ j, M.mem j B₀ → ∃ f, It_map_d (Urow 3) j ell f) := by
    intro ell hell ha hlim
    obtain_dep ⟨J, bound, above, legs⟩ := lowerLimitRows ell hell ha hlim
    refine ⟨J, bound, above, legs, ?_⟩
    intro j hj
    obtain_dep ⟨f, hf⟩ := legs j hj
    obtain_dep ⟨g, hg, _⟩ := prefixCopy.square j ell f
      (limit.1.transitive ell hell j (bound j hj)) hell hf
    exact ⟨g, hg⟩
  have noUpperTopDrop : ¬ M.mem δ (Urow 9) := by
    intro hd
    obtain_dep ⟨i, succ⟩ := dropSteps δ hd
    exact it_successor_not_limit_l Z.1 (limit.1.mem succ.predecessor_mem) succ limit
  exact js_least_witness_passive_limit_common_of_archive_prefix_limit_row_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (lowerMaps := lowerMaps)
    (upperTree := upperTree) (δlower := δlower) (δupper := δupper)
    (mergeRead := mergeRead) (sameLowerDrops := sameLowerDrops)
    (successorRows := successorRows) (limitRows := limitRows)
    (limit := limit) (finite := finite) (readDrop := readDrop)
    (archive := archive) (branch := branch) (readB := readB)
    (strategyBranch := strategyBranch) (rootBefore := rootBefore)
    (upperFinite := upperFinite) (terminalRead := terminalRead)
    (upperDrops := upperDrops) (noUpperTopDrop := noUpperTopDrop)
    (selected := selected) (upperMaps := upperMaps) (dropSteps := dropSteps)
    (coverage := coverage) (upperLiteral := upperLiteral)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
