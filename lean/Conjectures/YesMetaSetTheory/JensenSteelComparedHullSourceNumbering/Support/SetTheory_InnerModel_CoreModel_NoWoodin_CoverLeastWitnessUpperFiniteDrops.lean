import Conjectures.YesMetaSetTheory.JensenSteelComparedHullSourceNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessUpperTerminalReadback

/-! # Claim 5.4：实际上侧策略枝的有限下降集

把实际策略枝上的下降点与上侧树表分开收集。下侧比较已经给出内部有限
下降见证；复制树序与末顶成员性把实际策略枝识别为原 terminal 并枝，故
上侧下降反射到下侧，故新分离集是有限见证的子集。终端读回再把同一集精确刻画为终端的严格前驱。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从实际策略枝上的有限下降见证生产分离集，并读回终端严格前驱。

分离集只收集 `δ` 的成员，因此终端 `δ` 本身被排除。`reflectDrop`
把上侧下降点送入下侧的有限见证。 -/
theoremₛ js_cover_upper_branch_drops_finite_l
    {ω a δ α Δ strategy : M.Domain} {Urow : Fin 11 → M.Domain}
    (upperTree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (limit : M.IsLimitOrdinal δ)
    (strategyBranch : It_branch_d δ (Urow 1) strategy)
    (strategyTop : ∀ i, M.mem i strategy → Rd_entry_d i δ (Urow 1))
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (reflectDrop : ∀ i, M.mem i strategy → M.mem i (Urow 9) → M.mem i Δ)
    (dropSteps : ∀ r, M.mem r (Urow 9) → ∃ i, M.SuccessorOf r i) :
    ∃ Δupper,
      Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δupper ∧
      (∀ i, M.mem i Δupper ↔ M.mem i δ ∧ M.mem i strategy ∧ M.mem i (Urow 9)) ∧
      (∀ i, M.mem i Δupper ↔
        M.mem i δ ∧ Rd_entry_d i δ (Urow 1) ∧ M.mem i (Urow 9)) ∧
      ¬ M.mem δ Δupper ∧
      ¬ M.mem δ (Urow 9) := by
  let upperDropTable := Urow 9
  obtainₛ Δupper, readUpper := ⟪i ∈ δ | i ∈ strategy ∧ i ∈ upperDropTable⟫ via Z
  have readUpper' (i : M.Domain) : M.mem i Δupper ↔
      M.mem i δ ∧ M.mem i strategy ∧ M.mem i (Urow 9) := by
    refine (readUpper i).trans ?_
    constructor
    · intro h
      exact ⟨h.1, h.2.1, h.2.2⟩
    · rintro ⟨hi, hs, hd⟩
      exact ⟨hi, hs, hd⟩
  have upperFinite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δupper := by
    apply ZF.finite_subset_l (kp_pair_l (ZF.modelsKP Z)) Z finite
    intro i hi
    obtain ⟨_, hs, hd⟩ := (readUpper' i).mp hi
    exact reflectDrop i hs hd
  have terminalRead := js_cover_upper_terminal_readback_of_strategy_top_l Z
    (upperTree := upperTree) (limit := limit)
    (strategyBranch := strategyBranch) (strategyTop := strategyTop)
  have readUpperStrict (i : M.Domain) : M.mem i Δupper ↔
      M.mem i δ ∧ Rd_entry_d i δ (Urow 1) ∧ M.mem i (Urow 9) := by
    refine (readUpper' i).trans ?_
    constructor
    · rintro ⟨hi, hs, hd⟩
      exact ⟨hi, (terminalRead i hi).mpr hs, hd⟩
    · rintro ⟨hi, edge, hd⟩
      exact ⟨hi, (terminalRead i hi).mp edge, hd⟩
  have noTerminal : ¬ M.mem δ Δupper := by
    intro hi
    exact KP.mem_irrefl_d (ZF.modelsKP Z) δ ((readUpper' δ).mp hi).1
  have noTop : ¬ M.mem δ (Urow 9) := by
    intro hd
    obtain_dep ⟨i, succ⟩ := dropSteps δ hd
    exact it_successor_not_limit_l Z.1 (limit.1.mem succ.predecessor_mem) succ limit
  exact ⟨Δupper, upperFinite, readUpper', readUpperStrict, noTerminal, noTop⟩

private theoremₛ js_cover_strategy_eq_terminal_of_copy_l
    {ω a δ F B W β α T Q G E A K N L D Fcopy strategy : M.Domain}
    {u V Urow : Fin 11 → M.Domain}
    (source : Js_cover_terminal_branch_record_d Z ω a δ F B W u)
    (un : Js_cover_prefix_union_d F δ V)
    (lowerTop : Js_phalanx_tables_d Z a β T Q G E A K N L D)
    (upperTree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (δlower : M.mem δ β) (δupper : M.mem δ α)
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
    (limit : M.IsLimitOrdinal δ)
    (copy : Js_cover_copy_rows_d Z ω β Q G (Urow 2) (Urow 3) Fcopy)
    {b : M.Domain}
    (branch : It_branch_d δ (V 1) b)
    (readB : ∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ)
    (strategyBranch : It_branch_d δ (Urow 1) strategy)
    (strategyTips : ∀ {n r i : M.Domain} {v : Fin 11 → M.Domain},
      Rd_entry_d n r F → Rt_tuple_d v r → M.SuccessorOf (v 0) i → M.mem i strategy) :
    strategy = b := by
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
  exact source.branch_eq_union_of_tips_l Z un branch readB strategyInPrefix strategyTips

/-- 实际比较的极限复制档案消费者，不再接受上侧有限下降集及其精确规格。

复制树序和实际末顶记录先识别策略枝与 terminal 并枝，再把原有限下降见证
转成实际策略枝上的见证。有限下降生产者据此构造 `Δupper`，并将它送入
既有 actual-extension 极限档案消费者。 -/
theoremₛ js_least_witness_passive_limit_common_of_archive_actual_extension_finite_drops_l
    {ω a δ F B W β α T Q G E A K N L D Δ H Fcopy₀ strategy : M.Domain}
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
  have sameStrategy := js_cover_strategy_eq_terminal_of_copy_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (upperTree := upperTree)
    (δlower := δlower) (δupper := δupper)
    (readModels := readModels) (readMaps := readMaps)
    (successorRows := successorRows) (lowerLimitRows := lowerLimitRows)
    (limit := limit)
    (copy := copy) (branch := branch) (readB := readB)
    (strategyBranch := strategyBranch) (strategyTips := strategyTips)
  have reflectDrop i (hs : M.mem i strategy) (hd : M.mem i (Urow 9)) :
      M.mem i Δ := by
    have hiδ := strategyBranch.subset i hs
    obtain_dep ⟨j, succ⟩ := dropSteps i hd
    obtain_dep ⟨k, c, cPred, cSource, d, p, κ, ell, F', degree,
      c', cPred', cSource', d', p', κ', ell', F'', degree',
      old, copied, sameSource⟩ :=
      successorRows j i hiδ (upperTree.drop_bound i hd).2 succ
    have lowerDrop := (old.copy_geometry_l copied sameSource).reflects_drop hd
    exact (readDrop b branch readB i).mpr ⟨sameStrategy ▸ hs, lowerDrop⟩
  have anchored := js_cover_strategy_top_of_terminal_copy_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (lowerMaps := lowerMaps)
    (upperTree := upperTree) (δlower := δlower) (δupper := δupper)
    (mergeRead := mergeRead) (sameLowerDrops := sameLowerDrops)
    (readModels := readModels) (readMaps := readMaps)
    (successorRows := successorRows) (lowerLimitRows := lowerLimitRows)
    (limit := limit) (finite := finite) (readDrop := readDrop)
    (copy := copy) (strategyBranch := strategyBranch) (strategyTips := strategyTips)
  obtain_dep ⟨Δupper, upperFinite, upperDrops, _, _, _⟩ :=
    js_cover_upper_branch_drops_finite_l Z
      (upperTree := upperTree) (limit := limit)
      (strategyBranch := strategyBranch) (strategyTop := anchored.1)
      (finite := finite) (reflectDrop := reflectDrop) (dropSteps := dropSteps)
  exact js_least_witness_passive_limit_common_of_archive_actual_extension_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (lowerMaps := lowerMaps)
    (upperTree := upperTree) (δlower := δlower) (δupper := δupper)
    (mergeRead := mergeRead) (sameLowerDrops := sameLowerDrops)
    (readModels := readModels) (readMaps := readMaps)
    (successorRows := successorRows) (lowerLimitRows := lowerLimitRows)
    (limit := limit) (finite := finite) (readDrop := readDrop)
    (copy := copy) (strategyBranch := strategyBranch) (strategyTips := strategyTips)
    (archive := archive) (rootBefore := rootBefore)
    (upperFinite := upperFinite) (upperDrops := upperDrops)
    (upperMaps := upperMaps) (dropSteps := dropSteps)
    (coverage := coverage) (upperLiteral := upperLiteral)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
