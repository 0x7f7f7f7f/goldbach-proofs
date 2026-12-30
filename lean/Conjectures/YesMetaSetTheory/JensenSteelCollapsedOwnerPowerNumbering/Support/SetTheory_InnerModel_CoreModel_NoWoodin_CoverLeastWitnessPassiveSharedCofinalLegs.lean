import Conjectures.YesMetaSetTheory.JensenSteelCollapsedOwnerPowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessPassiveLimitConePullback
import Conjectures.YesMetaSetTheory.JensenSteelPassiveLimitTerminalEdges.CoverLeastWitnessPassiveLimitLayer

/-! # Claim 5.4：被动极限的共同清洁尾段与真实入腿行

原前缀并树 `V` 的高度是 `δ`，没有 `δ` 节点。下侧 `lowerTop` 与上侧
`upperTree` 是加顶树；`mergeRead` 精确描述新加的 `δ` 列。先在原并树的
有限下降尾段上工作，再利用加顶树读回与 successor 复制档案把上方下降反射
回原并树，得到同一背景模型中的共同共尾清洁尾段和上下两张 map rows。
最后把这两张行直接交给第 76 轮的策略极限锥回拉定理。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_limit_map_row_l
    {a α T Q G E A K N L D s B : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E A K N L D)
    (legs : ∀ i, M.mem i B → ∃ f, It_map_d G i s f) :
    ∃ P, M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) P ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) B P ∧
      ∀ i f, Rd_entry_d i f P ↔ M.mem i B ∧ It_map_d G i s f := by
  obtainₛ _R, _range, P, pf, readP := ⟪i ∈ B ↦ f | It_map_d(G, i, s, f)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case unique =>
    intro i _ f g hf hg
    obtain_dep ⟨r, rt, rf⟩ := hf
    obtain_dep ⟨t, tt, tg⟩ := hg
    exact tree.maps.2 r f g rf (kpair_unique_l M Z.1 tt rt ▸ tg)
  exact ⟨P, pf.1, pf.2.1, readP⟩

/-- 从原并树的清洁尾段产生上下共用的共尾指标集及真实 map rows。
    `upperTipEdges` 只读取加顶树中同一原枝通往 `δ` 的边，不是整条复制比较。 -/
theoremₛ js_cover_shared_clean_tail_rows_l
    {ω a δ F B W β α T Q G E A K N L D Δ : M.Domain}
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
    {b : M.Domain} (branch : It_branch_d δ (V 1) b)
    (readB : ∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β)
    (upperTipEdges : ∀ i, M.mem i b → Rd_entry_d i δ (Urow 1))
    (upperMaps : Js_phalanx_actual_maps_d Z ω a (Urow 1) (Urow 2) (Urow 3) (Urow 9))
    (dropSteps : ∀ r, M.mem r (Urow 9) → ∃ i, M.SuccessorOf r i) :
    ∃ Tail Pl Pu,
      (∀ i, M.mem i Tail → M.mem i δ) ∧
      (∀ i, M.mem i δ → ∃ j, M.mem j Tail ∧ (i = j ∨ M.mem i j)) ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Pl ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) Tail Pl ∧
      M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Pu ∧ M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) Tail Pu ∧
      (∀ i f, Rd_entry_d i f Pl ↔ M.mem i Tail ∧ It_map_d G i δ f) ∧
      (∀ i f, Rd_entry_d i f Pu ↔ M.mem i Tail ∧ It_map_d (Urow 3) i δ f) ∧
      (∀ i, M.mem i Tail → Js_phalanx_limit_index_d a b (V 1) (V 9) i) ∧
      (∀ i, M.mem i Tail → Js_phalanx_limit_index_d a b (Urow 1) (Urow 9) i) := by
  have certified := un.certify_l Z (source.family.to_cover_prefix_family_l Z)
  have tree := un.length ▸ certified.tree
  have oldDrop := readDrop b branch readB
  have oldBound {i : M.Domain} (hi : M.mem i b) : M.mem i δ := by
    obtain_dep ⟨r, β, rβ, hiβ⟩ := (readB i).mp hi
    obtain_dep ⟨n, v, nr, code⟩ := source.records r β rβ
    exact (source.family.row_cut_l Z nr code).row.bounded i
      ((source.record_branch_l Z nr code rβ).1.subset i hiβ)
  have edgeLower {i : M.Domain} (hi : M.mem i b) : Rd_entry_d i δ T :=
    (mergeRead branch readB i δ).mpr (Or.inr ⟨rfl, Or.inr hi⟩)
  have branchOfLowerEdge {i : M.Domain} (hiδ : M.mem i δ)
      (edge : Rd_entry_d i δ T) : M.mem i b := by
    rcases (mergeRead branch readB i δ).mp edge with old | ⟨_, eq | hib⟩
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (tree.order.bound i δ old).2).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (eq ▸ hiδ)).elim
    · exact hib
  have lowerReadDrop : ∀ i, M.mem i Δ ↔
      M.mem i δ ∧ Rd_entry_d i δ T ∧ M.mem i D := by
    intro i
    constructor
    · intro hi
      obtain_dep ⟨hib, hd⟩ := (oldDrop i).mp hi
      exact ⟨oldBound hib, edgeLower hib, sameLowerDrops.symm ▸ hd⟩
    · rintro ⟨hi, edge, hd⟩
      exact (oldDrop i).mpr ⟨branchOfLowerEdge hi edge, sameLowerDrops ▸ hd⟩
  have noLowerDrop : ¬ M.mem δ D := by
    intro hd
    have hδV : M.mem δ (V 9) := sameLowerDrops ▸ hd
    exact KP.mem_irrefl_d (ZF.modelsKP Z) δ (tree.drop_bound δ hδV).1
  obtain_dep ⟨Tail, _, readTail, _, _, cofinalTail, availableTail⟩ :=
    js_phalanx_limit_tail_l Z lowerTop lowerMaps δlower tree.last_root
      limit finite lowerReadDrop noLowerDrop
  have cofinalIdx : ∀ i, M.mem i δ → ∃ j, M.mem j Tail ∧ (i = j ∨ M.mem i j) := by
    intro i hi
    obtain_dep ⟨j, hj, hij⟩ := cofinalTail i hi
    exact ⟨j, hj, Or.inr hij⟩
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
    exact ⟨j, inside j hj, tree.map_order j ell f hf, upperTree.map_order j ell g hg, above⟩
  have sync := js_cover_copy_order_l Z tree upperTree
    (upperTree.order.ordinal.transitive δ δupper) steps limits
  have tailBranch {i : M.Domain} (hi : M.mem i Tail) : M.mem i b :=
    branchOfLowerEdge ((readTail i).mp hi).1 ((readTail i).mp hi).2.1
  have upperNoBlocker (i : M.Domain) (hiTail : M.mem i Tail) :
      ∀ r, Rd_entry_d i r (Urow 1) → Rd_entry_d r δ (Urow 1) → r ≠ i →
        ¬ (M.mem r a ∨ r = a ∨ M.mem r (Urow 9)) := by
    intro r hir hrTop hri blocked
    obtain_dep ⟨_, _, hai, dropBelow⟩ := (readTail i).mp hiTail
    have rOrd := upperTree.order.ordinal.mem (upperTree.order.bound i r hir).2
    have hirOrd := (upperTree.order.forward i r hir).resolve_left (fun eq => hri eq.symm)
    have ara : M.mem a r := rOrd.transitive i hirOrd a hai
    rcases blocked with ra | eq | drop
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) r (rOrd.transitive a ara r ra)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) a (eq ▸ ara)
    · obtain_dep ⟨k, succ⟩ := dropSteps r drop
      rcases upperTree.order.forward r δ hrTop with eq | hrδ
      · subst r
        exact it_successor_not_limit_l Z.1 (limit.1.mem succ.predecessor_mem) succ limit
      · obtain_dep ⟨j, hjTail, hrj⟩ := cofinalTail r hrδ
        have hjb := tailBranch hjTail
        have hjδ := branch.subset j hjb
        have rj : Rd_entry_d r j (Urow 1) := by
          rcases upperTree.order.chain r j δ hrTop (upperTipEdges j hjb) with rj | jr
          · exact rj
          · rcases upperTree.order.forward j r jr with eq | hjr
            · exact (KP.mem_irrefl_d (ZF.modelsKP Z) r (eq ▸ hrj)).elim
            · exact (KP.mem_irrefl_d (ZF.modelsKP Z) r (rOrd.transitive j hjr r hrj)).elim
        have hrb := branch.down r j ((sync r j hjδ).mpr rj) hjb
        have geom := steps k r hrδ ara succ
        have hrΔ := (oldDrop r).mpr ⟨hrb, geom.reflects_drop drop⟩
        exact KP.mem_irrefl_d (ZF.modelsKP Z) r (rOrd.transitive i hirOrd r (dropBelow r hrΔ))
  have lowerClean (i : M.Domain) (hiTail : M.mem i Tail) :
      Js_phalanx_limit_index_d a b (V 1) (V 9) i := by
    obtain_dep ⟨hiδ, _, hai, dropBelow⟩ := (readTail i).mp hiTail
    refine ⟨tailBranch hiTail, ?_⟩
    intro r hrb hir hri blocked
    have hrδ := branch.subset r hrb
    have rOrd := tree.order.ordinal.mem hrδ
    have hirOrd : M.mem i r :=
      (tree.order.forward i r hir).resolve_left (fun eq => hri eq.symm)
    have ara : M.mem a r := rOrd.transitive i hirOrd a hai
    rcases blocked with ra | eq | drop
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) r (rOrd.transitive a ara r ra)
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) a (eq ▸ ara)
    · have hrΔ : M.mem r Δ := (oldDrop r).mpr ⟨hrb, drop⟩
      exact KP.mem_irrefl_d (ZF.modelsKP Z) r (rOrd.transitive i hirOrd r (dropBelow r hrΔ))
  have upperClean (i : M.Domain) (hiTail : M.mem i Tail) :
      Js_phalanx_limit_index_d a b (Urow 1) (Urow 9) i := by
    have hib := tailBranch hiTail
    refine ⟨hib, ?_⟩
    intro r hrb hir hri blocked
    exact upperNoBlocker i hiTail r hir (upperTipEdges r hrb) hri blocked
  have lowerLegs (i : M.Domain) (hi : M.mem i Tail) : ∃ f, It_map_d G i δ f :=
    availableTail i δ hi ((readTail i).mp hi).2.1 (lowerTop.order.refl δ δlower)
  have upperLegs (i : M.Domain) (hi : M.mem i Tail) : ∃ f, It_map_d (Urow 3) i δ f := by
    have hib := tailBranch hi
    have edgeUpper := upperTipEdges i hib
    exact upperMaps.available i δ edgeUpper
      (upperNoBlocker i hi)
  obtain_dep ⟨Pl, lowerFunction, lowerDomain, readLower⟩ :=
    js_cover_limit_map_row_l Z lowerTop lowerLegs
  obtain_dep ⟨Pu, upperFunction, upperDomain, readUpper⟩ :=
    js_cover_limit_map_row_l Z upperTree upperLegs
  exact ⟨Tail, Pl, Pu, fun i hi => ((readTail i).mp hi).1, cofinalIdx,
    lowerFunction, lowerDomain, upperFunction, upperDomain, readLower, readUpper,
    lowerClean, upperClean⟩

/-- 第 76 轮回拉消费者的生产型包装：共同共尾指标集和上下 map rows 均在内部产生。 -/
theoremₛ js_least_witness_passive_limit_common_of_shared_clean_tail_rows_l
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
    {b : M.Domain} (branch : It_branch_d δ (V 1) b)
    (readB : ∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β)
    (upperTipEdges : ∀ i, M.mem i b → Rd_entry_d i δ (Urow 1))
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
  obtain_dep ⟨Tail, Pl, Pu, insideIdx, cofinalIdx, _, lowerDomain, _, upperDomain,
    readLower, readUpper, _, _⟩ :=
    js_cover_shared_clean_tail_rows_l Z source un lowerTop lowerMaps upperTree δlower δupper
      mergeRead sameLowerDrops successorRows limitRows limit finite readDrop branch readB
      upperTipEdges upperMaps dropSteps
  have lowerLegs (j : M.Domain) (hj : M.mem j Tail) : ∃ f, It_map_d G j δ f := by
    obtain_dep ⟨f, hf⟩ := (lowerDomain j).mp hj
    exact ⟨f, ((readLower j f).mp hf).2⟩
  have upperLegs (j : M.Domain) (hj : M.mem j Tail) : ∃ f, It_map_d (Urow 3) j δ f := by
    obtain_dep ⟨f, hf⟩ := (upperDomain j).mp hj
    exact ⟨f, ((readUpper j f).mp hf).2⟩
  exact js_least_witness_passive_limit_common_of_actual_strategy_row_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (upperTree := upperTree)
    (δupper := δupper) (successorRows := successorRows) (limitRows := limitRows)
    (limit := limit) (insideIdx := insideIdx) (cofinalIdx := cofinalIdx)
    (lowerLegs := lowerLegs) (upperLegs := upperLegs) (mergeRead := mergeRead)
    (finite := finite) (readDrop := readDrop) (upperMaps := upperMaps)
    (dropSteps := dropSteps) (coverage := coverage) (upperLiteral := upperLiteral)
    (row := row) (target := target) (copy := copy)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
