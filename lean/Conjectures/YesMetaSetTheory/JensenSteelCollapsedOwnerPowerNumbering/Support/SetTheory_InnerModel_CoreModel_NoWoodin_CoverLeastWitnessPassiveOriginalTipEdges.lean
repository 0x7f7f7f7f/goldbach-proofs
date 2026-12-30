import Conjectures.YesMetaSetTheory.JensenSteelCollapsedOwnerPowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessPassiveSharedCofinalLegs

/-! # Claim 5.4：原记录末顶到策略选枝的逐点顶边

不假设整条上下共同共尾枝。先由实际复制后继与复制极限行同步旧列树序，
再把原前缀末顶的局部同枝证书与策略选枝的顶边组合，反射出原并枝每个结点的
真实上侧顶边。最后将所得顶边直接交给第 77 轮的共同清洁尾段消费者。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 逐前缀末顶的真实入腿把原记录末顶送入同一已选策略枝，并保持共尾。 -/
theoremₛ js_cover_terminal_strategy_of_prefix_legs_l
    {ω a δ F B W : M.Domain} {u Urow : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (limit : M.IsLimitOrdinal δ)
    {strategy : M.Domain}
    (strategyBranch : It_branch_d δ (Urow 1) strategy)
    (prefixTerminalLegs : ∀ {n r : M.Domain} {v : Fin 11 → M.Domain} {i : M.Domain},
      Rd_entry_d n r F → Rt_tuple_d v r → M.SuccessorOf (v 0) i →
      ∃ j, M.mem j strategy ∧ Rd_entry_d i j (Urow 1)) :
    ∀ ξ, M.mem ξ δ →
      ∃ n r, ∃ v : Fin 11 → M.Domain, ∃ i,
        Rd_entry_d n r F ∧ Rt_tuple_d v r ∧ M.SuccessorOf (v 0) i ∧
        M.mem i strategy ∧ (ξ = i ∨ M.mem ξ i) := by
  intro ξ hξ
  obtain_dep ⟨n, r, v, nr, code, ξn⟩ := source.family.covers ξ hξ
  obtain_dep ⟨β, rβ⟩ := source.total n r nr
  obtain_dep ⟨i, last, _⟩ := source.terminal nr code rβ
  obtain_dep ⟨j, hj, ij⟩ := prefixTerminalLegs nr code last
  have hiStrategy : M.mem i strategy := strategyBranch.down i j ij hj
  rcases (last ξ).mp ξn with before | same
  · exact ⟨n, r, v, i, nr, code, last, hiStrategy, Or.inr before⟩
  · exact ⟨n, r, v, i, nr, code, last, hiStrategy,
      Or.inl (Z.1.eq_of_same_members ξ i same)⟩

/-- 原前缀末顶已进入同一策略选枝，且选枝结点均有真实极限顶边时，
    原并枝的每个结点都获得同一上侧极限顶边。 -/
theoremₛ js_cover_upper_tip_edges_of_terminal_strategy_l
    {ω a δ F B W α : M.Domain} {u V Urow : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (upperTree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (limit : M.IsLimitOrdinal δ)
    (lowerOrder : It_order_d δ (V 1))
    (sync : ∀ i j, M.mem j δ →
      (Rd_entry_d i j (V 1) ↔ Rd_entry_d i j (Urow 1)))
    {b strategy : M.Domain}
    (branch : It_branch_d δ (V 1) b)
    (readB : ∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β)
    (strategyTop : ∀ j, M.mem j strategy → Rd_entry_d j δ (Urow 1))
    (terminalStrategy : ∀ ξ, M.mem ξ δ →
      ∃ n r, ∃ v : Fin 11 → M.Domain, ∃ i,
        Rd_entry_d n r F ∧ Rt_tuple_d v r ∧ M.SuccessorOf (v 0) i ∧
        M.mem i strategy ∧ (ξ = i ∨ M.mem ξ i)) :
    ∀ i, M.mem i b → Rd_entry_d i δ (Urow 1) := by
  intro i hi
  obtain_dep ⟨n, r, v, t, nr, code, last, htStrategy, above⟩ :=
    terminalStrategy i (branch.subset i hi)
  have htBranch : M.mem t b :=
    source.tip_mem_of_readback_l Z readB nr code last
  have htδ : M.mem t δ := branch.subset t htBranch
  have top : Rd_entry_d t δ (Urow 1) := strategyTop t htStrategy
  rcases above with eq | hit
  · subst i
    exact top
  · have lower : Rd_entry_d i t (V 1) := by
      rcases branch.chain i t hi htBranch with forward | reverse
      · exact forward
      · rcases lowerOrder.forward t i reverse with eq | hti
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (eq ▸ hit)).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i
            ((limit.1.mem (branch.subset i hi)).transitive t hti i hit)).elim
    exact upperTree.order.trans i t δ ((sync i t htδ).mp lower) top

/-- 从实际复制前缀的后继几何与极限共同前驱同步旧列，随后执行末顶同枝反射。
    这里只使用逐前缀复制所产生的树序同步，不预设整条共同共尾枝。 -/
theoremₛ js_cover_upper_tip_edges_of_copy_prefixes_l
    {ω a δ F B W α : M.Domain} {u V Urow : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (upperTree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (δupper : M.mem δ α)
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
    {b strategy : M.Domain}
    (branch : It_branch_d δ (V 1) b)
    (readB : ∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β)
    (strategyTop : ∀ j, M.mem j strategy → Rd_entry_d j δ (Urow 1))
    (terminalStrategy : ∀ ξ, M.mem ξ δ →
      ∃ n r, ∃ v : Fin 11 → M.Domain, ∃ i,
        Rd_entry_d n r F ∧ Rt_tuple_d v r ∧ M.SuccessorOf (v 0) i ∧
        M.mem i strategy ∧ (ξ = i ∨ M.mem ξ i)) :
    ∀ i, M.mem i b → Rd_entry_d i δ (Urow 1) := by
  have certified := un.certify_l Z (source.family.to_cover_prefix_family_l Z)
  have tree := un.length ▸ certified.tree
  have steps : ∀ i j, M.mem j δ → M.mem a j → M.SuccessorOf j i →
      Js_cover_copy_successor_d (V 1) (Urow 1) (V 9) (Urow 9) j := by
    intro i j hj ha succ
    obtain_dep ⟨k, c, b, b₀, d, p, κ, L, F, degree,
      c', b', b₀', d', p', κ', L', F', degree', old, copied, sameSource⟩ :=
      successorRows i j hj ha succ
    exact Js_phalanx_applied_step_d.copy_geometry_l old copied sameSource
  have limits : ∀ ell, M.mem ell δ → M.mem a ell → M.IsLimitOrdinal ell →
      ∀ i, M.mem i ell → ∃ j, M.mem j ell ∧ Rd_entry_d j ell (V 1) ∧
        Rd_entry_d j ell (Urow 1) ∧ (i = j ∨ M.mem i j) := by
    intro ell hell ha hlim i hi
    obtain_dep ⟨B₀, inside, cofinal, oldLegs, copiedLegs⟩ := limitRows ell hell ha hlim
    obtain_dep ⟨j, hj, above⟩ := cofinal i hi
    obtain_dep ⟨f, hf⟩ := oldLegs j hj
    obtain_dep ⟨g, hg⟩ := copiedLegs j hj
    exact ⟨j, inside j hj, tree.map_order j ell f hf,
      upperTree.map_order j ell g hg, above⟩
  have sync := js_cover_copy_order_l Z tree upperTree
    (upperTree.order.ordinal.transitive δ δupper) steps limits
  exact js_cover_upper_tip_edges_of_terminal_strategy_l Z source un upperTree limit
    tree.order sync branch readB strategyTop terminalStrategy

/-- 第 77 轮共同清洁尾段消费者的生产型包装：`upperTipEdges` 不再作为前提，
    改由原前缀末顶的局部策略同枝证书与实际复制前缀同步产生。 -/
theoremₛ js_least_witness_passive_limit_common_of_original_tip_strategy_l
    {ω a δ F B W β α T Q G E A K N L D Δ Fcopy d' Y' S' : M.Domain}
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
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i j, Rd_entry_d i j T ↔
        Rd_entry_d i j (V 1) ∨ j = δ ∧ (i = δ ∨ M.mem i b))
    (sameLowerDrops : D = V 9)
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
    (limit : M.IsLimitOrdinal δ) (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ b, It_branch_d δ (V 1) b →
      (∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (V 9))
    {b strategy : M.Domain} (branch : It_branch_d δ (V 1) b)
    (readB : ∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β)
    (strategyBranch : It_branch_d δ (Urow 1) strategy)
    (strategyLegs : ∀ i, M.mem i δ →
      ∃ j g, M.mem j strategy ∧ (i = j ∨ M.mem i j) ∧ It_map_d (Urow 3) j δ g)
    (prefixTerminalLegs : ∀ {n r : M.Domain} {v : Fin 11 → M.Domain} {i : M.Domain},
      Rd_entry_d n r F → Rt_tuple_d v r → M.SuccessorOf (v 0) i →
      ∃ j, M.mem j strategy ∧ Rd_entry_d i j (Urow 1))
    (upperMaps : Js_phalanx_actual_maps_d Z ω a (Urow 1) (Urow 2) (Urow 3) (Urow 9))
    (dropSteps : ∀ r, M.mem r (Urow 9) → ∃ i, M.SuccessorOf r i)
    (coverage : It_limit_d (Urow 1) (Urow 2) (Urow 3) δ)
    (upperLiteral : ∀ i c, Rd_entry_d i c (Urow 2) → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (row : Rd_entry_d δ d' (Urow 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (copy : Js_cover_copy_rows_d Z ω δ (V 2) (V 3) (Urow 2) (Urow 3) Fcopy) :
    ∃ b B₀ d Y S P,
      It_branch_d δ (V 1) b ∧
      (∀ {n r i : M.Domain} {v : Fin 11 → M.Domain},
        Rd_entry_d n r F → Rt_tuple_d v r → M.SuccessorOf (v 0) i → M.mem i b) ∧
      (∀ i, M.mem i B₀ ↔ Js_phalanx_limit_index_d a b (V 1) (V 9) i) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B₀ (V 2) (V 3) d Y S P := by
  have strategyTop i (hi : M.mem i strategy) : Rd_entry_d i δ (Urow 1) := by
    obtain_dep ⟨j, g, hj, above, leg⟩ := strategyLegs i (strategyBranch.subset i hi)
    have top := upperTree.map_order j δ g leg
    rcases above with same | hij
    · exact same.symm ▸ top
    · have edge : Rd_entry_d i j (Urow 1) := by
        rcases strategyBranch.chain i j hi hj with forward | backward
        · exact forward
        · rcases upperTree.order.forward j i backward with same | hji
          · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (same ▸ hij)).elim
          · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i
              ((limit.1.mem (strategyBranch.subset i hi)).transitive j hji i hij)).elim
      exact upperTree.order.trans i j δ edge top
  have terminalStrategy :=
    js_cover_terminal_strategy_of_prefix_legs_l Z source limit strategyBranch
      prefixTerminalLegs
  have upperTipEdges : ∀ i, M.mem i b → Rd_entry_d i δ (Urow 1) :=
    js_cover_upper_tip_edges_of_copy_prefixes_l Z source un upperTree δupper
      successorRows limitRows limit branch readB strategyTop terminalStrategy
  exact js_least_witness_passive_limit_common_of_shared_clean_tail_rows_l Z
    source un lowerTop lowerMaps upperTree δlower δupper mergeRead sameLowerDrops
    successorRows limitRows limit finite readDrop branch readB upperTipEdges upperMaps
    dropSteps coverage upperLiteral row target copy

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
