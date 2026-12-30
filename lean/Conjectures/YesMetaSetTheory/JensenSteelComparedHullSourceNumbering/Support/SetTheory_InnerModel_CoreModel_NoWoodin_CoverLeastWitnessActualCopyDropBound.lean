import Conjectures.YesMetaSetTheory.JensenSteelComparedHullSourceNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessActualCofinalStrategyBranch
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullSourceNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessUpperEdgesFromComparison
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullSourceNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessUpperFiniteDrops

/-! # Claim 5.4：实际复制尾段的有限下降前缀

实际复制树序和后继行把上侧策略枝的每个下降点反射到下侧有限下降集。
保留 Round 90 已证明的严格前驱分离集，再从实际清洁尾段选取一个严格端点，
使全部上侧下降点恰好是该端点以下的策略枝下降点。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 实际复制数据把上侧严格前驱下降集界在下侧有限集的一个清洁严格端点内。 -/
theoremₛ js_cover_actual_copy_upper_drop_prefix_l
    {ω a δ β α T Q G E Applied Degree N L D Δ strategy : M.Domain}
    {Urow : Fin 11 → M.Domain}
    (lowerTree : Js_phalanx_tables_d Z a β T Q G E Applied Degree N L D)
    (lowerMaps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (upperTree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (upperMaps : Js_phalanx_actual_maps_d Z ω a (Urow 1) (Urow 2) (Urow 3) (Urow 9))
    (δlower : M.mem δ β) (haδ : M.mem a δ)
    (limit : M.IsLimitOrdinal δ) (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (lowerReadDrop : ∀ i, M.mem i Δ ↔
      M.mem i δ ∧ Rd_entry_d i δ T ∧ M.mem i D)
    (noLowerDrop : ¬ M.mem δ D)
    (upperDropSteps : ∀ r, M.mem r (Urow 9) → ∃ i, M.SuccessorOf r i)
    (sync : ∀ i j, M.mem j δ → (Rd_entry_d i j T ↔ Rd_entry_d i j (Urow 1)))
    (steps : ∀ i j, M.mem j δ → M.mem a j → M.SuccessorOf j i →
      Js_cover_copy_successor_d T (Urow 1) D (Urow 9) j)
    (upperEdges : ∀ i, M.mem i δ → Rd_entry_d i δ T →
      M.mem a i → M.MemberSubset Δ i → Rd_entry_d i δ (Urow 1))
    (upperBranch : It_branch_d δ (Urow 1) strategy)
    (upperTop : ∀ i, M.mem i strategy → Rd_entry_d i δ (Urow 1)) :
    ∃ Δupper cut,
      Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δupper ∧
      (∀ i, M.mem i Δupper ↔ M.mem i δ ∧ M.mem i strategy ∧ M.mem i (Urow 9)) ∧
      (∀ i, M.mem i Δupper ↔
        M.mem i δ ∧ Rd_entry_d i δ (Urow 1) ∧ M.mem i (Urow 9)) ∧
      ¬ M.mem δ Δupper ∧
      ¬ M.mem δ (Urow 9) ∧
      M.mem cut δ ∧
      M.mem cut strategy ∧
      Rd_entry_d cut δ (Urow 1) ∧
      ¬ M.mem cut (Urow 9) ∧
      M.MemberSubset Δ cut ∧
      (∀ i, M.mem i Δupper → M.mem i cut) ∧
      (∀ i, M.mem i Δupper ↔
        M.mem i cut ∧ M.mem i strategy ∧ M.mem i (Urow 9)) := by
  obtain_dep ⟨H, readH, cofinal, _, _⟩ :=
    js_cover_common_tail_of_reflected_drops_l Z lowerTree lowerMaps upperTree upperMaps
      δlower haδ limit finite lowerReadDrop noLowerDrop upperDropSteps sync steps upperEdges
  have reflectDrop (r : M.Domain) (hr : M.mem r δ)
      (hrTop : Rd_entry_d r δ (Urow 1)) (hrDrop : M.mem r (Urow 9)) :
      M.mem r Δ := by
    obtain_dep ⟨j, hj, rj⟩ := cofinal r hr
    obtain_dep ⟨hjδ, hjTop, hjRoot, hjDrops⟩ := (readH j).mp hj
    have edge : Rd_entry_d r j (Urow 1) := by
      rcases upperTree.order.chain r j δ hrTop
        (upperEdges j hjδ hjTop hjRoot hjDrops) with forward | reverse
      · exact forward
      · rcases upperTree.order.forward j r reverse with eq | hjr
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) r (eq ▸ rj)).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) r
            ((limit.1.mem hr).transitive j hjr r rj)).elim
    have lowerEdge := lowerTree.order.trans r j δ ((sync r j hjδ).mpr edge) hjTop
    obtain_dep ⟨i, succ⟩ := upperDropSteps r hrDrop
    have rootBelow := (upperTree.drop_bound r hrDrop).2
    exact (lowerReadDrop r).mpr
      ⟨hr, lowerEdge, (steps i r hr rootBelow succ).reflects_drop hrDrop⟩
  obtain_dep ⟨Δupper, dropsFinite, upperDrops, upperStrict, noTerminal, noTop⟩ :=
    js_cover_upper_branch_drops_finite_l Z
      (upperTree := upperTree) (limit := limit)
      (strategyBranch := upperBranch) (strategyTop := upperTop)
      (finite := finite)
      (reflectDrop := fun i hi hd =>
        reflectDrop i (upperBranch.subset i hi) (upperTop i hi) hd)
      (dropSteps := upperDropSteps)
  obtain_dep ⟨cut, hcut, _⟩ := cofinal a haδ
  obtain_dep ⟨hcutδ, hcutLower, hacut, hcutΔ⟩ := (readH cut).mp hcut
  have hcutUpper : Rd_entry_d cut δ (Urow 1) :=
    upperEdges cut hcutδ hcutLower hacut hcutΔ
  have hcutStrategy : M.mem cut strategy := by
    obtain_dep ⟨next, nextδ, cutNext⟩ := limit.2.2 cut hcutδ
    obtain_dep ⟨j, hj, above⟩ := upperBranch.cofinal next nextδ
    have cutJ : M.mem cut j := by
      rcases above with eq | nextJ
      · simpa only [eq] using cutNext
      · exact (limit.1.mem (upperBranch.subset j hj)).transitive next nextJ cut cutNext
    rcases upperTree.order.chain cut j δ hcutUpper (upperTop j hj) with forward | reverse
    · exact upperBranch.down cut j forward hj
    · rcases upperTree.order.forward j cut reverse with eq | jCut
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) cut (eq ▸ cutJ)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) cut
          ((limit.1.mem hcutδ).transitive j jCut cut cutJ)).elim
  have hcutNoDrop : ¬ M.mem cut (Urow 9) := by
    intro hd
    have hcLower : M.mem cut Δ := reflectDrop cut hcutδ hcutUpper hd
    exact KP.mem_irrefl_d (ZF.modelsKP Z) cut (hcutΔ cut hcLower)
  have dropsBelow (i : M.Domain) (hi : M.mem i Δupper) : M.mem i cut := by
    obtain_dep ⟨_, hs, hd⟩ := (upperDrops i).mp hi
    have hiΔ : M.mem i Δ :=
      reflectDrop i (upperBranch.subset i hs) (upperTop i hs) hd
    exact hcutΔ i hiΔ
  have readPrefix (i : M.Domain) : M.mem i Δupper ↔
      M.mem i cut ∧ M.mem i strategy ∧ M.mem i (Urow 9) := by
    constructor
    · intro hi
      obtain_dep ⟨_, hs, hd⟩ := (upperDrops i).mp hi
      exact ⟨dropsBelow i hi, hs, hd⟩
    · rintro ⟨hic, hs, hd⟩
      exact (upperDrops i).mpr
        ⟨limit.1.transitive cut hcutδ i hic, hs, hd⟩
  exact ⟨Δupper, cut, dropsFinite, upperDrops, upperStrict, noTerminal, noTop,
    hcutδ, hcutStrategy, hcutUpper, hcutNoDrop, hcutΔ, dropsBelow, readPrefix⟩

/-- 实际 archive 消费者：用复制尾段生产有限严格端点，再送入既有极限复制档案。 -/
theoremₛ js_least_witness_passive_limit_common_of_archive_actual_copy_drop_prefix_l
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
    ∃ Δupper cut,
      Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δupper ∧
      (∀ i, M.mem i Δupper ↔ M.mem i δ ∧ M.mem i strategy ∧ M.mem i (Urow 9)) ∧
      (∀ i, M.mem i Δupper ↔
        M.mem i δ ∧ Rd_entry_d i δ (Urow 1) ∧ M.mem i (Urow 9)) ∧
      ¬ M.mem δ Δupper ∧
      ¬ M.mem δ (Urow 9) ∧
      M.mem cut δ ∧
      M.mem cut strategy ∧
      Rd_entry_d cut δ (Urow 1) ∧
      ¬ M.mem cut (Urow 9) ∧
      M.MemberSubset Δ cut ∧
      (∀ i, M.mem i Δupper → M.mem i cut) ∧
      (∀ i, M.mem i Δupper ↔
        M.mem i cut ∧ M.mem i strategy ∧ M.mem i (Urow 9)) ∧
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
    intro hd
    exact KP.mem_irrefl_d (ZF.modelsKP Z) δ (tree.drop_bound δ (sameLowerDrops ▸ hd)).1
  have oldBound := lowerTop.order.ordinal.transitive δ δlower
  have prefixCopy : Js_cover_copy_rows_d Z ω δ (V 2) (V 3) (Urow 2) (Urow 3) Fcopy₀ := by
    refine ⟨copy.function, fun i hi => copy.total i (oldBound i hi), ?_, ?_⟩
    · intro i p c X R d Y S ip ic id lower upper
      have hi : M.mem i δ := (tree.model_domain i).mpr ⟨c, ic⟩
      exact copy.typed i p c X R d Y S ip ((readModels i c hi).mpr ic) id lower upper
    · intro i j f hi hj hf
      exact copy.square i j f (oldBound i hi) (oldBound j hj) ((readMaps i j f hj).mpr hf)
  have limits : ∀ ell, M.mem ell δ → M.mem a ell → M.IsLimitOrdinal ell →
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
  have prefixSync := js_cover_copy_order_l Z tree upperTree
    (upperTree.order.ordinal.transitive δ δupper) steps limits
  have oldColumns (i j : M.Domain) (hj : M.mem j δ) :
      Rd_entry_d i j T ↔ Rd_entry_d i j (V 1) := by
    constructor
    · intro h
      rcases (mergeRead branch readB i j).mp h with old | ⟨eq, _⟩
      · exact old
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (eq ▸ hj)).elim
    · exact fun old => (mergeRead branch readB i j).mpr (Or.inl old)
  have sync (i j : M.Domain) (hj : M.mem j δ) :
      Rd_entry_d i j T ↔ Rd_entry_d i j (Urow 1) :=
    (oldColumns i j hj).trans (prefixSync i j hj)
  have mergedSteps : ∀ i j, M.mem j δ → M.mem a j → M.SuccessorOf j i →
      Js_cover_copy_successor_d T (Urow 1) D (Urow 9) j := by
    intro i j hj haj succ
    obtain ⟨⟨predecessor, low, up⟩, reflect⟩ := steps i j hj haj succ
    refine ⟨⟨predecessor, ⟨low.1, ?_⟩, up⟩, ?_⟩
    · intro k
      have predBelow := limit.1.transitive j hj predecessor low.1
      exact (oldColumns k j hj).trans
        ((low.2 k).trans (or_congr Iff.rfl (oldColumns k predecessor predBelow).symm))
    · intro h
      exact sameLowerDrops.symm ▸ reflect h
  obtain_dep ⟨_, Tail, _, _, insideTail, cofinalTail, _, lowerLegsTail, upperLegsTail⟩ :=
    js_cover_common_strategy_tail_of_limit_copy_l Z source un lowerTop lowerMaps
      upperTree δlower mergeRead sameLowerDrops limit finite readDrop copy
      strategyBranch anchored.1
  have upperEdges : ∀ i, M.mem i δ → Rd_entry_d i δ T →
      M.mem a i → M.MemberSubset Δ i → Rd_entry_d i δ (Urow 1) := by
    intro i hiδ hiEdge hai hiDrops
    obtain_dep ⟨k, hk, hik⟩ := cofinalTail i hiδ
    have hkδ := insideTail k hk
    obtain_dep ⟨f, hf⟩ := lowerLegsTail k hk
    have hkLower : Rd_entry_d k δ T := lowerTop.map_order k δ f hf
    have ikLower : Rd_entry_d i k T := by
      rcases lowerTop.order.chain i k δ hiEdge hkLower with forward | reverse
      · exact forward
      · rcases lowerTop.order.forward k i reverse with eq | hki
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (eq ▸ hik)).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i
            ((limit.1.mem hiδ).transitive k hki i hik)).elim
    have ikUpper := (sync i k hkδ).mp ikLower
    obtain_dep ⟨g, hg⟩ := upperLegsTail k hk
    exact upperTree.order.trans i k δ ikUpper (upperTree.map_order k δ g hg)
  obtain_dep ⟨Δupper, cut, upperFinite, upperDrops, upperStrict, noTerminal, noTop,
      hcutδ, hcutStrategy, hcutUpper, hcutNoDrop, hcutΔ, dropsBelow, readPrefix⟩ :=
    js_cover_actual_copy_upper_drop_prefix_l Z lowerTop lowerMaps upperTree upperMaps
      δlower rootBefore limit finite lowerReadDrop noLowerDrop dropSteps
      sync mergedSteps upperEdges strategyBranch anchored.1
  obtain_dep ⟨Fcopy, bOut, B₀, d, Y, S, P, domain, copyRows, readCopy, branchOut,
      tips, readIndex, memModel, cone⟩ :=
    js_least_witness_passive_limit_common_of_archive_actual_extension_l Z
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
  refine ⟨Δupper, cut, upperFinite, upperDrops, upperStrict, noTerminal, noTop,
    hcutδ, hcutStrategy, hcutUpper, hcutNoDrop, hcutΔ, dropsBelow, readPrefix, ?_⟩
  exact ⟨Fcopy, bOut, B₀, d, Y, S, P, domain, copyRows, readCopy, branchOut,
    tips, readIndex, memModel, cone⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
