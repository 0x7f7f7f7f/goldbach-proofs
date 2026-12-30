import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessCopiedTerminalTail

/-! # Claim 5.4：从实际复制终端恢复策略顶边

复制前缀的同步树序把上侧策略枝拉回原 terminal 并树，实际扩展记录中的
末顶成员性再用既有枝相等定理识别两条枝。Round 86 的实际清洁尾段给出
共尾的上侧入腿；每条入腿经 `map_order` 读回上侧终端边，再与同步的旧树序
合成。所得终端边对整个策略枝成立，并精确刻画策略枝为终端节点的严格前驱
集。最后把这份精确读回送入 Round 86 的 copied-terminal-tail 锚点消费者。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 实际复制前缀与 Round 86 清洁尾段共同生产策略顶边。

输出第二项是精确的终端边图读回：策略枝的成员恰好是上侧树中终端的严格
前驱。`strategyTips` 是实际一步策略扩展记录的末顶成员性；证明用它和既有
`branch_eq_union_of_tips_l` 识别策略枝，再使用复制方阵、旧极限共同腿和
同步定理生产顶边。不假设 `strategyTop`、`tailEligible` 或策略枝已经等于
terminal 并枝。 -/
theoremₛ js_cover_strategy_top_of_terminal_copy_l
    {ω a δ F B W β α T Q G E A K N L D Δ Fcopy strategy : M.Domain}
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
    (strategyBranch : It_branch_d δ (Urow 1) strategy)
    (strategyTips : ∀ {n r i : M.Domain} {v : Fin 11 → M.Domain},
      Rd_entry_d n r F → Rt_tuple_d v r → M.SuccessorOf (v 0) i → M.mem i strategy) :
    (∀ i, M.mem i strategy → Rd_entry_d i δ (Urow 1)) ∧
    (∀ i, M.mem i strategy ↔ M.mem i δ ∧ Rd_entry_d i δ (Urow 1)) := by
  obtain_dep ⟨b, branch, readB⟩ := source.union_readback_l Z un
  have certified := un.certify_l Z (source.family.to_cover_prefix_family_l Z)
  have tree := un.length ▸ certified.tree
  have oldBound := lowerTop.order.ordinal.transitive δ δlower
  have prefixCopy : Js_cover_copy_rows_d Z ω δ (V 2) (V 3) (Urow 2) (Urow 3) Fcopy := by
    refine ⟨copy.function, fun i hi => copy.total i (oldBound i hi), ?_, ?_⟩
    · intro i p c X R d Y S ip ic id lower upper
      have hi : M.mem i δ := (tree.model_domain i).mpr ⟨c, ic⟩
      exact copy.typed i p c X R d Y S ip ((readModels i c hi).mpr ic) id lower upper
    · intro i j f hi hj hf
      exact copy.square i j f (oldBound i hi) (oldBound j hj) ((readMaps i j f hj).mpr hf)
  have limitRows : ∀ ell, M.mem ell δ → M.mem a ell → M.IsLimitOrdinal ell →
      ∀ i, M.mem i ell → ∃ j, M.mem j ell ∧ Rd_entry_d j ell (V 1) ∧
        Rd_entry_d j ell (Urow 1) ∧ (i = j ∨ M.mem i j) := by
    intro ell hell ha hlim i hi
    obtain_dep ⟨J, bound, above, legs⟩ := lowerLimitRows ell hell ha hlim
    obtain_dep ⟨j, hj, hij⟩ := above i hi
    obtain_dep ⟨f, hf⟩ := legs j hj
    obtain_dep ⟨g, hg, _⟩ := prefixCopy.square j ell f
      (limit.1.transitive ell hell j (bound j hj)) hell hf
    exact ⟨j, bound j hj, tree.map_order j ell f hf, upperTree.map_order j ell g hg, hij⟩
  have steps : ∀ i j, M.mem j δ → M.mem a j → M.SuccessorOf j i →
      Js_cover_copy_successor_d (V 1) (Urow 1) (V 9) (Urow 9) j := by
    intro i j hj ha succ
    obtain_dep ⟨k, c, b, b₀, d, p, κ, L, F, degree,
      c', b', b₀', d', p', κ', L', F', degree', old, copied, sameSource⟩ :=
      successorRows i j hj ha succ
    exact Js_phalanx_applied_step_d.copy_geometry_l old copied sameSource
  have sync := js_cover_copy_order_l Z tree upperTree
    (upperTree.order.ordinal.transitive δ δupper) steps limitRows
  have strategyInPrefix : It_branch_d δ (V 1) strategy := by
    refine ⟨strategyBranch.subset, ?_, ?_, strategyBranch.cofinal⟩
    · intro i j hi hj
      exact (strategyBranch.chain i j hi hj).imp
        (sync i j (strategyBranch.subset j hj)).mpr (sync j i (strategyBranch.subset i hi)).mpr
    · intro i j ij hj
      exact strategyBranch.down i j ((sync i j (strategyBranch.subset j hj)).mp ij) hj
  have sameStrategy : strategy = b :=
    source.branch_eq_union_of_tips_l Z un branch readB strategyInPrefix strategyTips
  obtain_dep ⟨Tail, readTail, inside, cofinalTail, _, upperLegs⟩ :=
    js_cover_copy_tail_from_limit_graph_l Z source un lowerTop lowerMaps δlower
      mergeRead sameLowerDrops limit finite readDrop copy
  have tailInBranch (i : M.Domain) (hi : M.mem i Tail) : M.mem i b := by
    have hiδ := inside i hi
    rcases (mergeRead branch readB i δ).mp ((readTail i).mp hi).2.1 with old | ⟨_, eq | hib⟩
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (tree.order.bound i δ old).2).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (eq ▸ hiδ)).elim
    · exact hib
  have branchTop (j : M.Domain) (hj : M.mem j b) : Rd_entry_d j δ (Urow 1) := by
    obtain_dep ⟨k, hk, hjk⟩ := cofinalTail j (branch.subset j hj)
    have hkb := tailInBranch k hk
    have hjkV : Rd_entry_d j k (V 1) := by
      rcases branch.chain j k hj hkb with jk | kj
      · exact jk
      · rcases tree.order.forward k j kj with eq | hkj
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) j (eq ▸ hjk)).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) j
            ((limit.1.mem (branch.subset j hj)).transitive k hkj j hjk)).elim
    have hjkUpper := (sync j k (inside k hk)).mp hjkV
    obtain_dep ⟨g, hg⟩ := upperLegs k hk
    exact upperTree.order.trans j k δ hjkUpper (upperTree.map_order k δ g hg)
  have strategyTop : ∀ i, M.mem i strategy → Rd_entry_d i δ (Urow 1) := by
    intro i hi
    have hib : M.mem i b := by rwa [← sameStrategy]
    exact branchTop i hib
  refine ⟨strategyTop, ?_⟩
  intro i
  constructor
  · intro hi
    exact ⟨strategyBranch.subset i hi, strategyTop i hi⟩
  · rintro ⟨hiδ, hiTop⟩
    have hib : M.mem i b := by
      obtain_dep ⟨k, hk, hik⟩ := cofinalTail i hiδ
      have hkb := tailInBranch k hk
      have hkTop := branchTop k hkb
      rcases upperTree.order.chain i k δ hiTop hkTop with ik | ki
      · have ikV := (sync i k (inside k hk)).mpr ik
        exact branch.down i k ikV hkb
      · rcases upperTree.order.forward k i ki with eq | hki
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (eq ▸ hik)).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i
            ((limit.1.mem hiδ).transitive k hki i hik)).elim
    rwa [sameStrategy]

/-- 实际消费者：用复制终端生产的策略顶边替换 Round 86 的 `tailEligible` 前提。

本定理先调用上面的精确顶边生产者，再调用 Round 86 的
`js_cover_eligible_copy_tail_of_strategy_top_l` 取得实际策略指标尾段，最后
送入既有 indexed-limit 共同尾段消费者。结论与 Round 86 的 terminal-graph
消费者完全相同，但不接受 `strategyTop` 或 `tailEligible`。 -/
theoremₛ js_least_witness_passive_limit_common_of_terminal_copy_l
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
    (strategyBranch : It_branch_d δ (Urow 1) strategy)
    (strategyTips : ∀ {n r i : M.Domain} {v : Fin 11 → M.Domain},
      Rd_entry_d n r F → Rt_tuple_d v r → M.SuccessorOf (v 0) i → M.mem i strategy)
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
  have anchored := js_cover_strategy_top_of_terminal_copy_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (lowerMaps := lowerMaps)
    (upperTree := upperTree) (δlower := δlower) (δupper := δupper)
    (mergeRead := mergeRead) (sameLowerDrops := sameLowerDrops)
    (readModels := readModels) (readMaps := readMaps)
    (successorRows := successorRows) (lowerLimitRows := lowerLimitRows)
    (limit := limit) (finite := finite) (readDrop := readDrop)
    (copy := copy) (strategyBranch := strategyBranch) (strategyTips := strategyTips)
  obtain_dep ⟨Idx, _, insideIdx, cofinalIdx, strategyIdx, lowerLegs, _⟩ :=
    js_cover_eligible_copy_tail_of_strategy_top_l Z source un lowerTop lowerMaps
      upperTree δlower mergeRead sameLowerDrops limit finite readDrop copy
      strategyBranch anchored.1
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
