import Conjectures.YesMetaSetTheory.JensenSteelCollapsedOwnerPowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessPassiveOriginalTipEdges
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.CoverLeastWitnessPassiveComparisonCopyRows

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_original_tip_copy_sync_l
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
        (∀ j, M.mem j B₀ → ∃ f, It_map_d (Urow 3) j ell f)) :
    ∀ i j, M.mem j δ →
      (Rd_entry_d i j (V 1) ↔ Rd_entry_d i j (Urow 1)) := by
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
  exact js_cover_copy_order_l Z tree upperTree
    (upperTree.order.ordinal.transitive δ δupper) steps limits

private theoremₛ js_cover_strategy_mem_of_top_l
    {a δ α : M.Domain} {Urow : Fin 11 → M.Domain}
    (upperTree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (δupper : M.mem δ α)
    {strategy : M.Domain}
    (strategyBranch : It_branch_d δ (Urow 1) strategy)
    (strategyAbove : ∀ i, M.mem i δ →
      ∃ j, M.mem j strategy ∧ M.mem i j)
    (strategyTop : ∀ j, M.mem j strategy → Rd_entry_d j δ (Urow 1))
    {j : M.Domain} (hjδ : M.mem j δ)
    (top : Rd_entry_d j δ (Urow 1)) : M.mem j strategy := by
  obtain_dep ⟨k, hk, hjk⟩ := strategyAbove j hjδ
  have topk : Rd_entry_d k δ (Urow 1) := strategyTop k hk
  rcases upperTree.order.chain j k δ top topk with forward | backward
  · exact strategyBranch.down j k forward hk
  · rcases upperTree.order.forward k j backward with same | hkj
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) j (same ▸ hjk)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) j
        ((upperTree.order.ordinal.mem
          (upperTree.order.ordinal.transitive δ δupper j hjδ)).transitive k hkj j hjk)).elim

theoremₛ js_cover_prefix_terminal_legs_of_strategy_limit_row_l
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
    (lowerOrder : It_order_d δ (V 1))
    {b strategy : M.Domain}
    (branch : It_branch_d δ (V 1) b)
    (readB : ∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β)
    (strategyBranch : It_branch_d δ (Urow 1) strategy)
    (strategyAbove : ∀ i, M.mem i δ →
      ∃ j, M.mem j strategy ∧ M.mem i j)
    (strategyTop : ∀ j, M.mem j strategy → Rd_entry_d j δ (Urow 1))
    (selected : ∀ i, M.mem i δ →
      ∃ j, M.mem j b ∧ Rd_entry_d j δ (Urow 1) ∧ (i = j ∨ M.mem i j)) :
    ∀ {n r : M.Domain} {v : Fin 11 → M.Domain} {i : M.Domain},
      Rd_entry_d n r F → Rt_tuple_d v r → M.SuccessorOf (v 0) i →
      ∃ j, M.mem j strategy ∧ Rd_entry_d i j (Urow 1) := by
  have sync := js_cover_original_tip_copy_sync_l Z source un upperTree δupper
    successorRows limitRows
  intro n r v i nr code last
  have hib : M.mem i b := source.tip_mem_of_readback_l Z readB nr code last
  have hiδ : M.mem i δ := branch.subset i hib
  obtain_dep ⟨p, hpb, topP, above⟩ := selected i hiδ
  have hpδ : M.mem p δ := branch.subset p hpb
  have hpStrategy : M.mem p strategy :=
    js_cover_strategy_mem_of_top_l Z upperTree δupper strategyBranch strategyAbove
      strategyTop hpδ topP
  rcases above with same | hip
  · subst p
    obtain_dep ⟨j, hj, hij⟩ := strategyAbove i hiδ
    have topj : Rd_entry_d j δ (Urow 1) := strategyTop j hj
    rcases upperTree.order.chain i j δ topP topj with forward | backward
    · exact ⟨j, hj, forward⟩
    · rcases upperTree.order.forward j i backward with eq | hji
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (eq ▸ hij)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i
          ((upperTree.order.ordinal.mem
            (upperTree.order.ordinal.transitive δ δupper i hiδ)).transitive j hji i hij)).elim
  · have lower : Rd_entry_d i p (V 1) := by
      rcases branch.chain i p hib hpb with forward | backward
      · exact forward
      · rcases lowerOrder.forward p i backward with eq | hpi
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (eq ▸ hip)).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i
            ((limit.1.mem hiδ).transitive p hpi i hip)).elim
    exact ⟨p, hpStrategy, (sync i p hpδ).mp lower⟩

theoremₛ js_least_witness_passive_limit_common_of_archive_strategy_limit_row_l
    {ω a δ F B W β α T Q G E A K N L D Δ H d' Y' S' : M.Domain}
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
    (archive : Js_cover_prefix_copy_archive_d Z ω F (Urow 2) (Urow 3) H)
    {b strategy : M.Domain} (branch : It_branch_d δ (V 1) b)
    (readB : ∀ x, M.mem x b ↔ ∃ r β, Rd_entry_d r β B ∧ M.mem x β)
    (strategyBranch : It_branch_d δ (Urow 1) strategy)
    (strategyLegs : ∀ i, M.mem i δ →
      ∃ j g, M.mem j strategy ∧ (i = j ∨ M.mem i j) ∧ It_map_d (Urow 3) j δ g)
    (selected : ∀ i, M.mem i δ →
      ∃ j, M.mem j b ∧ Rd_entry_d j δ (Urow 1) ∧ (i = j ∨ M.mem i j))
    (upperMaps : Js_phalanx_actual_maps_d Z ω a (Urow 1) (Urow 2) (Urow 3) (Urow 9))
    (dropSteps : ∀ r, M.mem r (Urow 9) → ∃ i, M.SuccessorOf r i)
    (coverage : It_limit_d (Urow 1) (Urow 2) (Urow 3) δ)
    (upperLiteral : ∀ i c, Rd_entry_d i c (Urow 2) → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (row : Rd_entry_d δ d' (Urow 2)) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S') :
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
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B₀ (V 2) (V 3) d Y S P := by
  have family := source.family.to_cover_prefix_family_l Z
  obtain_dep ⟨Fcopy, domain, copy, readF⟩ :=
    js_cover_prefix_copy_rows_union_l Z family un archive
  have strategyAbove i (hi : M.mem i δ) :
      ∃ j, M.mem j strategy ∧ M.mem i j := by
    obtain_dep ⟨p, hp, hip⟩ := limit.2.2 i hi
    obtain_dep ⟨j, _g, hj, above, _leg⟩ := strategyLegs p hp
    refine ⟨j, hj, ?_⟩
    rcases above with same | hpj
    · subst j
      exact hip
    · exact (limit.1.mem (strategyBranch.subset j hj)).transitive p hpj i hip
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
  have certified := un.certify_l Z family
  have tree := un.length ▸ certified.tree
  have prefixTerminalLegs : ∀ {n r : M.Domain} {v : Fin 11 → M.Domain} {i : M.Domain},
      Rd_entry_d n r F → Rt_tuple_d v r → M.SuccessorOf (v 0) i →
      ∃ j, M.mem j strategy ∧ Rd_entry_d i j (Urow 1) :=
    js_cover_prefix_terminal_legs_of_strategy_limit_row_l Z source un upperTree δupper
      successorRows limitRows limit
      tree.order branch readB strategyBranch
      strategyAbove strategyTop selected
  obtain_dep ⟨b, B₀, d, Y, S, P, branch₀, tips, readIndex, target₀, cone⟩ :=
    js_least_witness_passive_limit_common_of_original_tip_strategy_l Z
      source un lowerTop lowerMaps upperTree δlower δupper mergeRead sameLowerDrops
      successorRows limitRows limit finite readDrop branch readB strategyBranch
      strategyLegs prefixTerminalLegs upperMaps dropSteps coverage upperLiteral row target copy
  exact ⟨Fcopy, b, B₀, d, Y, S, P, domain, copy, readF, branch₀, tips,
    readIndex, target₀, cone⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
