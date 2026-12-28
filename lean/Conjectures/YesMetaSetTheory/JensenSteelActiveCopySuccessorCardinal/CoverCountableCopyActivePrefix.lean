import Conjectures.YesMetaSetTheory.JensenSteelActiveCopySuccessorCardinal.CoverCountableCopyActiveSuccessor

/-! # §5.22 活动复制后继的完整双前缀

第 46 轮的活动后继已经给出两条树、模型、稀疏映射、操作、施加和度数行，
以及同一张新增对象复制图。这里只补上原表尚缺的 `ν`、`lambdaValue` 两列。

依论文 Definition 4.5，`ν(E)` 是生成元相关的交换界，`lambdaValue(E)` 在 II 型时为
`ln(E)`，否则仍为 `ν(E)`。因此本文件不从活动载荷的 `κ/ell` 推导这两列：
原侧两值读取自原坏树的权威 `N/L` 表在本次操作指标 `i` 的实际行；上侧两值
由同一个拥有者复制箭头 `σ` 对这两个原值取像。结论保留确切像边，但不声称
这些像已经由生成元理论识别为新扩张子的实际 `ν(E')/lambdaValue(E')`。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)

include ZC in
private theoremₛ js_phalanx_active_successor_prefix_l
    {a s i β T Q G E A K N L D v T₁ Q₁ G₁ E₁ A₁ K₁
      q c p e j degree : M.Domain}
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l ZC) a s T Q G E A K N L D)
    (previous : M.SuccessorOf s i)
    (order : It_order_d v T₁)
    (extension : It_extension_d s i β T Q G E v T₁ Q₁ G₁ E₁)
    (models : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Q₁) (maps : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) G₁)
    (moves : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) E₁) (applies : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) A₁)
    (degrees : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) K₁)
    (readQ : ∀ x d, Rd_entry_d x d Q₁ ↔ Rd_entry_d x d Q ∨ x = s ∧ d = q)
    (readG : ∀ x y f, It_map_d G₁ x y f ↔ It_map_d G x y f ∨
      y = s ∧ ((x = s ∧ f = e) ∨ (x = β ∧ f = j)))
    (readE : ∀ x d, Rd_entry_d x d E₁ ↔ Rd_entry_d x d E ∨ x = i ∧ d = p)
    (readA : ∀ x d, Rd_entry_d x d A₁ ↔ Rd_entry_d x d A ∨ x = s ∧ d = c)
    (readK : ∀ x d, Rd_entry_d x d K₁ ↔ Rd_entry_d x d K ∨ x = s ∧ d = degree)
    (inOrder : ∀ x y f, It_map_d G₁ x y f → Rd_entry_d x y T₁)
    (ν : M.Domain) (lambdaValue : M.Domain) :
    ∃ N₁ L₁,
      Js_phalanx_tables_d (ZFC.models_zf_l ZC) a v T₁ Q₁ G₁ E₁ A₁ K₁ N₁ L₁ D ∧
      (∀ x value, Rd_entry_d x value N₁ ↔
        Rd_entry_d x value N ∨ x = i ∧ value = ν) ∧
      (∀ x value, Rd_entry_d x value L₁ ↔
        Rd_entry_d x value L ∨ x = i ∧ value = lambdaValue) ∧
      Rd_entry_d i ν N₁ ∧ Rd_entry_d i lambdaValue L₁ := by
  have no : ¬ M.mem s s := KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) s
  have atIndex x : M.mem x v ↔ M.mem x s ∨ x = s :=
    (extension.1 x).trans (or_congr Iff.rfl
      ⟨(ZFC.models_zf_l ZC).1.eq_of_same_members x s, fun eq => eq ▸ fun _ => Iff.rfl⟩)
  have freshN value (row : Rd_entry_d i value N) : False := by
    obtain_dep ⟨r, hr, succ⟩ := (tree.nu_domain i).mp ⟨value, row⟩
    exact no (Structure.SuccessorOf.eq (ZFC.models_zf_l ZC).1 succ previous ▸ hr)
  have freshL value (row : Rd_entry_d i value L) : False := by
    obtain_dep ⟨r, hr, succ⟩ := (tree.lambda_domain i).mp ⟨value, row⟩
    exact no (Structure.SuccessorOf.eq (ZFC.models_zf_l ZC).1 succ previous ▸ hr)
  obtain_dep ⟨N₁, nus, readN⟩ := it_move_push_l (ZF.modelsKP (ZFC.models_zf_l ZC)) tree.nus freshN (p := ν)
  obtain_dep ⟨L₁, lambdas, readL⟩ := it_move_push_l (ZF.modelsKP (ZFC.models_zf_l ZC)) tree.lambdas freshL (p := lambdaValue)
  have rowN : Rd_entry_d i ν N₁ := (readN i ν).mpr (Or.inr ⟨rfl, rfl⟩)
  have rowL : Rd_entry_d i lambdaValue L₁ := (readL i lambdaValue).mpr (Or.inr ⟨rfl, rfl⟩)
  have rootInside {r : M.Domain} (root : M.mem r a ∨ r = a) : M.mem r s :=
    root.elim (fun hr => tree.order.ordinal.transitive a tree.last_root r hr)
      (fun eq => eq.symm ▸ tree.last_root)
  have antisymm {x y : M.Domain} (xy : Rd_entry_d x y T) (yx : Rd_entry_d y x T) : x = y := by
    have ox := tree.order.ordinal.mem (tree.order.bound x y xy).1
    rcases tree.order.forward x y xy with eq | xy'
    · exact eq
    · rcases tree.order.forward y x yx with eq | yx'
      · exact eq.symm
      · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l ZC)) x (ox.transitive y yx' x xy')).elim
  have sameTip {x : M.Domain} (succ : M.SuccessorOf s x) : x = i :=
    Structure.SuccessorOf.predecessor_eq (ZFC.models_zf_l ZC).1
      (tree.order.ordinal.mem succ.predecessor_mem) succ previous
  have owner : i = a ∨ M.mem a i := ((previous a).mp tree.last_root).elim Or.inr
    (fun eq => Or.inl ((ZFC.models_zf_l ZC).1.eq_of_same_members a i eq).symm)
  have modelDomain x : (∃ d, Rd_entry_d x d Q₁) ↔ M.mem x v := by
    constructor
    · rintro ⟨d, row⟩
      rcases (readQ x d).mp row with old | ⟨sameIndex, _⟩
      · exact (atIndex x).mpr (Or.inl ((tree.model_domain x).mpr ⟨d, old⟩))
      · exact (atIndex x).mpr (Or.inr sameIndex)
    · intro hx
      rcases (atIndex x).mp hx with old | sameIndex
      · obtain_dep ⟨d, row⟩ := (tree.model_domain x).mp old
        exact ⟨d, (readQ x d).mpr (Or.inl row)⟩
      · subst x
        exact ⟨q, (readQ s q).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  have moveDomain x : (∃ d, Rd_entry_d x d E₁) ↔
      (x = a ∨ M.mem a x) ∧ ∃ r, M.mem r v ∧ M.SuccessorOf r x := by
    constructor
    · rintro ⟨d, row⟩
      rcases (readE x d).mp row with old | ⟨sameIndex, _⟩
      · obtain_dep ⟨root, r, hr, succ⟩ := (tree.move_domain x).mp ⟨d, old⟩
        exact ⟨root, r, (atIndex r).mpr (Or.inl hr), succ⟩
      · subst x
        exact ⟨owner, s, (atIndex s).mpr (Or.inr rfl), previous⟩
    · rintro ⟨root, r, hr, succ⟩
      rcases (atIndex r).mp hr with old | sameIndex
      · obtain_dep ⟨d, row⟩ := (tree.move_domain x).mpr ⟨root, r, old, succ⟩
        exact ⟨d, (readE x d).mpr (Or.inl row)⟩
      · subst r
        have same := sameTip succ
        subst x
        exact ⟨p, (readE i p).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  have nuDomain x : (∃ value, Rd_entry_d x value N₁) ↔
      ∃ r, M.mem r v ∧ M.SuccessorOf r x := by
    constructor
    · rintro ⟨value, row⟩
      rcases (readN x value).mp row with old | ⟨sameIndex, _⟩
      · obtain_dep ⟨r, hr, succ⟩ := (tree.nu_domain x).mp ⟨value, old⟩
        exact ⟨r, (atIndex r).mpr (Or.inl hr), succ⟩
      · subst x
        exact ⟨s, (atIndex s).mpr (Or.inr rfl), previous⟩
    · rintro ⟨r, hr, succ⟩
      rcases (atIndex r).mp hr with old | sameIndex
      · obtain_dep ⟨value, row⟩ := (tree.nu_domain x).mpr ⟨r, old, succ⟩
        exact ⟨value, (readN x value).mpr (Or.inl row)⟩
      · subst r
        have same := sameTip succ
        subst x
        exact ⟨ν, rowN⟩
  have lambdaDomain x : (∃ value, Rd_entry_d x value L₁) ↔
      ∃ r, M.mem r v ∧ M.SuccessorOf r x := by
    constructor
    · rintro ⟨value, row⟩
      rcases (readL x value).mp row with old | ⟨sameIndex, _⟩
      · obtain_dep ⟨r, hr, succ⟩ := (tree.lambda_domain x).mp ⟨value, old⟩
        exact ⟨r, (atIndex r).mpr (Or.inl hr), succ⟩
      · subst x
        exact ⟨s, (atIndex s).mpr (Or.inr rfl), previous⟩
    · rintro ⟨r, hr, succ⟩
      rcases (atIndex r).mp hr with old | sameIndex
      · obtain_dep ⟨value, row⟩ := (tree.lambda_domain x).mpr ⟨r, old, succ⟩
        exact ⟨value, (readL x value).mpr (Or.inl row)⟩
      · subst r
        have same := sameTip succ
        subst x
        exact ⟨lambdaValue, rowL⟩
  have degreeDomain x : (∃ d, Rd_entry_d x d K₁) ↔ M.mem x v := by
    constructor
    · rintro ⟨d, row⟩
      rcases (readK x d).mp row with old | ⟨sameIndex, _⟩
      · exact (atIndex x).mpr (Or.inl ((tree.degree_domain x).mpr ⟨d, old⟩))
      · exact (atIndex x).mpr (Or.inr sameIndex)
    · intro hx
      rcases (atIndex x).mp hx with old | sameIndex
      · obtain_dep ⟨d, row⟩ := (tree.degree_domain x).mp old
        exact ⟨d, (readK x d).mpr (Or.inl row)⟩
      · subst x
        exact ⟨degree, (readK s degree).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  have appliedBound x d (row : Rd_entry_d x d A₁) : M.mem x v ∧ M.mem a x := by
    rcases (readA x d).mp row with old | ⟨sameIndex, _⟩
    · obtain ⟨hx, hax⟩ := tree.applied_bound x d old
      exact ⟨(atIndex x).mpr (Or.inl hx), hax⟩
    · subst x
      exact ⟨(atIndex s).mpr (Or.inr rfl), tree.last_root⟩
  have mapRoot x y f r (edge : It_map_d G₁ x y f)
      (root : M.mem r a ∨ r = a) (xr : Rd_entry_d x r T₁) (ry : Rd_entry_d r y T₁) : x = r := by
    rcases (readG x y f).mp edge with old | ⟨sameTarget, diag | leg⟩
    · have hy := (tree.order.bound x y (tree.map_order x y f old)).2
      have oldXr : Rd_entry_d x r T :=
        ((extension.2.1 x r).mp xr).resolve_right (fun new => no (new.1 ▸ rootInside root))
      have oldRy : Rd_entry_d r y T :=
        ((extension.2.1 r y).mp ry).resolve_right (fun new => no (new.1 ▸ hy))
      exact tree.map_root x y f r old root oldXr oldRy
    · obtain ⟨sameSource, _⟩ := diag
      subst x y
      have rr := rootInside root
      rcases (extension.2.1 s r).mp xr with old | ⟨same, _⟩
      · exact (no (tree.order.bound s r old).1).elim
      · exact (no (same ▸ rr)).elim
    · obtain ⟨sameSource, _⟩ := leg
      subst x y
      have rr := rootInside root
      have oldβr : Rd_entry_d β r T :=
        ((extension.2.1 β r).mp xr).resolve_right (fun new => no (new.1 ▸ rr))
      have oldrβ : Rd_entry_d r β T := by
        rcases (extension.2.1 r s).mp ry with old | ⟨_, same | old⟩
        · exact (no (tree.order.bound r s old).2).elim
        · exact (no (same ▸ rr)).elim
        · exact old
      exact antisymm oldβr oldrβ
  have mapDrop x y f r (edge : It_map_d G₁ x y f) (drop : M.mem r D)
      (xr : Rd_entry_d x r T₁) (ry : Rd_entry_d r y T₁) : r = x := by
    have rr := (tree.drop_bound r drop).1
    rcases (readG x y f).mp edge with old | ⟨sameTarget, diag | leg⟩
    · have hy := (tree.order.bound x y (tree.map_order x y f old)).2
      have oldXr : Rd_entry_d x r T :=
        ((extension.2.1 x r).mp xr).resolve_right (fun new => no (new.1 ▸ rr))
      have oldRy : Rd_entry_d r y T :=
        ((extension.2.1 r y).mp ry).resolve_right (fun new => no (new.1 ▸ hy))
      exact tree.map_drop x y f r old drop oldXr oldRy
    · obtain ⟨sameSource, _⟩ := diag
      subst x y
      rcases (extension.2.1 s r).mp xr with old | ⟨same, _⟩
      · exact (no (tree.order.bound s r old).1).elim
      · exact (no (same ▸ rr)).elim
    · obtain ⟨sameSource, _⟩ := leg
      subst x y
      have oldβr : Rd_entry_d β r T :=
        ((extension.2.1 β r).mp xr).resolve_right (fun new => no (new.1 ▸ rr))
      have oldrβ : Rd_entry_d r β T := by
        rcases (extension.2.1 r s).mp ry with old | ⟨_, same | old⟩
        · exact (no (tree.order.bound r s old).2).elim
        · exact (no (same ▸ rr)).elim
        · exact old
      exact (antisymm oldβr oldrβ).symm
  have sv : M.mem s v := (atIndex s).mpr (Or.inr rfl)
  have av : M.mem a v := order.ordinal.transitive s sv a tree.last_root
  refine ⟨N₁, L₁,
    ⟨order, av, ?_, models, (fun x => (modelDomain x).symm), maps, inOrder, mapRoot, moves, moveDomain,
      applies, appliedBound, degrees, (fun x => (degreeDomain x).symm), nus, nuDomain, lambdas, lambdaDomain,
      ?_, mapDrop⟩, readN, readL, rowN, rowL⟩
  · intro x y root xy
    exact (extension.2.1 x y).mpr (Or.inl (tree.root_order x y root xy))
  · intro x drop
    obtain ⟨hx, hax⟩ := tree.drop_bound x drop
    exact ⟨(atIndex x).mpr (Or.inl hx), hax⟩

include ZC in
private theoremₛ js_active_exchange_column_restriction_l
    {s i v original old extended value : M.Domain}
    (oldOrdinal : M.IsOrdinal s) (previous : M.SuccessorOf s i) (next : M.SuccessorOf v s)
    (originalGraph : M.IsSetFunction (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) original) (atOwner : Rd_entry_d i value original)
    (readOld : ∀ h x, Rd_entry_d h x old ↔
      (∃ r, M.mem r s ∧ M.SuccessorOf r h) ∧ Rd_entry_d h x original)
    (readNew : ∀ h x, Rd_entry_d h x extended ↔ Rd_entry_d h x old ∨ h = i ∧ x = value) :
    ∀ h x, Rd_entry_d h x extended ↔
      (∃ r, M.mem r v ∧ M.SuccessorOf r h) ∧ Rd_entry_d h x original := by
  intro h x
  constructor
  · intro row
    rcases (readNew h x).mp row with prior | ⟨rfl, rfl⟩
    · obtain_dep ⟨⟨r, hr, step⟩, originalRow⟩ := (readOld h x).mp prior
      exact ⟨⟨r, (next r).mpr (Or.inl hr), step⟩, originalRow⟩
    · exact ⟨⟨s, next.predecessor_mem, previous⟩, atOwner⟩
  · rintro ⟨⟨r, hr, step⟩, originalRow⟩
    rcases (next r).mp hr with prior | same
    · exact (readNew h x).mpr (Or.inl ((readOld h x).mpr ⟨⟨r, prior, step⟩, originalRow⟩))
    · have eq : r = s := (ZFC.models_zf_l ZC).1.eq_of_same_members r s same
      subst r
      have sameOwner := Structure.SuccessorOf.predecessor_eq (ZFC.models_zf_l ZC).1
        (oldOrdinal.mem step.predecessor_mem) step previous
      subst h
      exact (readNew i x).mpr (Or.inr ⟨rfl, originalGraph.2 i x value originalRow atOwner⟩)

/-- 消费第 46 轮详细后继。原侧 `ν/lambdaValue` 读取权威坏树在 `i` 的实际行；
    上侧值由同一拥有者复制箭头 `σ` 取像。输出保留确切像边及两侧完整表，
    但不把像值宣称为新扩张子的实际 `ν(E')/lambdaValue(E')`。 -/
theoremₛ js_cover_special_copy_active_prefix_l
    {ω a α s i β T₀ Q₀ G₀ E₀ A₀ K₀ N₀ L₀ D₀
      T Q G E A K N L D U Q' G' E' A' K' N' L' D' H
      c c' b b' X R Y S O V O' V' KX KY KO KO' π σ κ κ' ell ell' F F'
      P W q j p degree W₀ ν lambdaValue : M.Domain}
    (bad : Js_phalanx_tables_d (ZFC.models_zf_l ZC) a α T₀ Q₀ G₀ E₀ A₀ K₀ N₀ L₀ D₀)
    (badCut : Js_phalanx_restriction_d s T₀ Q₀ G₀ E₀ A₀ K₀ N₀ L₀ D₀
      T Q G E A K N L D)
    (lower : Js_phalanx_tables_d (ZFC.models_zf_l ZC) a s T Q G E A K N L D)
    (upper : Js_phalanx_tables_d (ZFC.models_zf_l ZC) a s U Q' G' E' A' K' N' L' D')
    (previous : M.SuccessorOf s i) (root : M.mem β a)
    (copy : Js_cover_copy_rows_d (ZFC.models_zf_l ZC) ω s Q G Q' G' H)
    (domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) s H)
    (lowerRootRow : Rd_entry_d β c Q) (upperRootRow : Rd_entry_d β c' Q')
    (lowerOwnerRow : Rd_entry_d i b Q) (upperOwnerRow : Rd_entry_d i b' Q')
    (rootCopy : Rd_entry_d β π H) (ownerCopy : Rd_entry_d i σ H)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ KX X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' KY Y S)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ KO O V) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' KO' O' V')
    (mSource : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c X R) (mTarget : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c' Y S)
    (mOwner : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b O V) (mOwner' : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) b' O' V')
    (badMove : Rd_entry_d i p E₀)
    (badNuRow : Rd_entry_d i ν N₀) (badLambdaRow : Rd_entry_d i lambdaValue L₀)
    (nuInOwner : M.mem ν O) (lambdaInOwner : M.mem lambdaValue O)
    (rootCritical : Rd_entry_d κ κ' π) (ownerCritical : Rd_entry_d κ κ' σ)
    (lengthImage : Rd_entry_d ell ell' σ) (extenderImage : Rd_entry_d F F' σ)
    (leftAgree : Ea_agree_d ω κ X O) (rightAgree : Ea_agree_d ω κ' Y O')
    (rightInside : M.MemberSubset O' Y)
    (rightBranches : Sc_branch_d ω Y) (rightHierarchy : Sc_hierarchy_d Y)
    (rightPowers : Sc_power_d Y) (rightCover : Sc_cover_d Y)
    (rightSmall : Sh_source_d (ZF.modelsKP (ZFC.models_zf_l ZC)) ω Y)
    (ownerBranches' : Sc_branch_d ω O') (ownerPowers' : Sc_power_d O')
    (ownerCover' : Sc_cover_d O')
    (finiteMaps : Ea_maps_d ω κ X π σ)
    (limitLength : M.IsLimitOrdinal ell) (level : Er_level_d O ell W₀)
    (mdl : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) q P W)
    (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ ell F c q j)
    (payload : It_payload_d p κ ell F)
    (active : It_active_d (ZFC.models_zf_l ZC) ω b c q j p) :
    ∃ v P' W' q' j' p' k ν' lambdaValue' T₁ Q₁ G₁ E₁ A₁ K₁ N₁ L₁
      T₂ Q₂ G₂ E₂ A₂ K₂ N₂ L₂ Hnew,
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) q P W ∧ It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ ell F c q j ∧
      It_payload_d p κ ell F ∧ It_active_d (ZFC.models_zf_l ZC) ω b c q j p ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) q' P' W' ∧ It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω κ' ell' F' c' q' j' ∧
      It_payload_d p' κ' ell' F' ∧ It_active_d (ZFC.models_zf_l ZC) ω b' c' q' j' p' ∧
      Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω q q' P P' k ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω b b' O O' σ ∧
      It_order_d v T₁ ∧ It_order_d v T₂ ∧
      It_extension_d s i β T Q G E v T₁ Q₁ G₁ E₁ ∧
      It_extension_d s i β U Q' G' E' v T₂ Q₂ G₂ E₂ ∧
      Js_phalanx_tables_d (ZFC.models_zf_l ZC) a v T₁ Q₁ G₁ E₁ A₁ K₁ N₁ L₁ D ∧
      Js_phalanx_tables_d (ZFC.models_zf_l ZC) a v T₂ Q₂ G₂ E₂ A₂ K₂ N₂ L₂ D' ∧
      (∀ x value, Rd_entry_d x value N₁ ↔
        Rd_entry_d x value N ∨ x = i ∧ value = ν) ∧
      (∀ x value, Rd_entry_d x value L₁ ↔
        Rd_entry_d x value L ∨ x = i ∧ value = lambdaValue) ∧
      (∀ x value, Rd_entry_d x value N₂ ↔
        Rd_entry_d x value N' ∨ x = i ∧ value = ν') ∧
      (∀ x value, Rd_entry_d x value L₂ ↔
        Rd_entry_d x value L' ∨ x = i ∧ value = lambdaValue') ∧
      M.mem s α ∧
      (∀ h x, Rd_entry_d h x N₁ ↔
        (∃ r, M.mem r v ∧ M.SuccessorOf r h) ∧ Rd_entry_d h x N₀) ∧
      (∀ h x, Rd_entry_d h x L₁ ↔
        (∃ r, M.mem r v ∧ M.SuccessorOf r h) ∧ Rd_entry_d h x L₀) ∧
      Rd_entry_d i ν N₁ ∧ Rd_entry_d i lambdaValue L₁ ∧
      Rd_entry_d i ν' N₂ ∧ Rd_entry_d i lambdaValue' L₂ ∧
      Rd_entry_d i ν N₀ ∧ Rd_entry_d i lambdaValue L₀ ∧
      Rd_entry_d ν ν' σ ∧ Rd_entry_d lambdaValue lambdaValue' σ ∧
      M.mem ν' O' ∧ M.mem lambdaValue' O' ∧
      It_step_d (ZFC.models_zf_l ZC) ω T₁ Q₁ G₁ E₁ i s ∧ It_step_d (ZFC.models_zf_l ZC) ω T₂ Q₂ G₂ E₂ i s ∧
      Js_phalanx_applied_step_d T₁ Q₁ E₁ A₁ K₁ D i s β b c c q p κ ell F degree ∧
      Js_phalanx_applied_step_d T₂ Q₂ E₂ A₂ K₂ D' i s β b' c' c' q' p' κ' ell' F' degree ∧
      Js_cover_copy_successor_d T₁ T₂ D D' s ∧
      (∀ δ, M.mem δ s → It_limit_d T Q G δ → It_limit_d T₁ Q₁ G₁ δ) ∧
      (∀ δ, M.mem δ s → It_limit_d U Q' G' δ → It_limit_d T₂ Q₂ G₂ δ) ∧
      M.IsDomainOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) v Hnew ∧ Js_cover_copy_rows_d (ZFC.models_zf_l ZC) ω v Q₁ G₁ Q₂ G₂ Hnew ∧
      (∀ h f, Rd_entry_d h f Hnew ↔ Rd_entry_d h f H ∨ h = s ∧ f = k) ∧
      (∀ x y, M.mem x ell → Rd_entry_d x y σ → Rd_entry_d x y k) ∧
      Rd_entry_d ell ell' k := by
  obtain_dep ⟨v, P', W', q', j', p', k, _, _, T₁, Q₁, G₁, E₁, A₁, K₁,
      T₂, Q₂, G₂, E₂, A₂, K₂, Hnew, mdl, ultra, payload, active, targetModel, ultra',
      payload', active', factor, ownerMap, order, order', extension, extension', models,
      maps, moves, applies, degrees, readQ, readG, readE, readA, readK, inOrder, models',
      maps', moves', applies', degrees', readQ', readG', readE', readA', readK', inOrder',
      step, step', row, row', geometry, keep, keep', full, copiedRows, readH, fixed,
      fixedLength⟩ :=
    js_cover_special_copy_active_successor_detailed_l ZC lower upper previous root copy domain
      lowerRootRow upperRootRow lowerOwnerRow upperOwnerRow rootCopy ownerCopy source target
      owner owner' mSource mTarget mOwner mOwner' rootCritical ownerCritical lengthImage
      extenderImage leftAgree rightAgree rightInside rightBranches rightHierarchy rightPowers
      rightCover rightSmall ownerBranches' ownerPowers' ownerCover' finiteMaps limitLength
      level mdl ultra payload active
  obtain_dep ⟨ν', ν'O', nuImage⟩ := ownerMap.1.1.2.2 ν nuInOwner
  obtain_dep ⟨lambdaValue', lambdaValue'O', lambdaImage⟩ := ownerMap.1.1.2.2 lambdaValue lambdaInOwner
  obtain_dep ⟨N₁, L₁, lowerPrefix, readN₁, readL₁, rowN₁, rowL₁⟩ :=
    js_phalanx_active_successor_prefix_l ZC lower previous order extension models maps moves
      applies degrees readQ readG readE readA readK inOrder ν lambdaValue
  obtain_dep ⟨N₂, L₂, upperPrefix, readN₂, readL₂, rowN₂, rowL₂⟩ :=
    js_phalanx_active_successor_prefix_l ZC upper previous order' extension' models' maps'
      moves' applies' degrees' readQ' readG' readE' readA' readK' inOrder' ν' lambdaValue'
  obtain_dep ⟨_, r, rα, stepBad⟩ := (bad.move_domain i).mp ⟨p, badMove⟩
  have sr := Structure.SuccessorOf.eq (ZFC.models_zf_l ZC).1 previous stepBad
  have sα : M.mem s α := sr.symm ▸ rα
  have cutN := js_active_exchange_column_restriction_l ZC lower.order.ordinal previous extension.1
    bad.nus badNuRow badCut.nu readN₁
  have cutL := js_active_exchange_column_restriction_l ZC lower.order.ordinal previous extension.1
    bad.lambdas badLambdaRow badCut.lambda readL₁
  exact ⟨v, P', W', q', j', p', k, ν', lambdaValue', T₁, Q₁, G₁, E₁, A₁, K₁, N₁, L₁,
    T₂, Q₂, G₂, E₂, A₂, K₂, N₂, L₂, Hnew, mdl, ultra, payload, active, targetModel,
    ultra', payload', active', factor, ownerMap, order, order', extension, extension',
    lowerPrefix, upperPrefix, readN₁, readL₁, readN₂, readL₂, sα, cutN, cutL, rowN₁, rowL₁, rowN₂,
    rowL₂, badNuRow, badLambdaRow, nuImage, lambdaImage, ν'O', lambdaValue'O', step, step',
    row, row', geometry, keep, keep', full, copiedRows, readH, fixed, fixedLength⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
