import Conjectures.YesMetaSetTheory.JensenSteelCollapsedOwnerPowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessPassiveOriginalTipStrategyProduction
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxLimitTail.PhalanxLimitTail

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Exact readback of the finite drops on the selected upper limit branch
and of the terminal predecessor relation yields actual cofinal incoming maps. -/
theoremₛ js_cover_strategy_legs_of_upper_limit_l
    {ω a δ α Δ strategy : M.Domain} {Urow : Fin 11 → M.Domain}
    (tree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (maps : Js_phalanx_actual_maps_d Z ω a (Urow 1) (Urow 2) (Urow 3) (Urow 9))
    (bound : M.mem δ α) (rootBefore : M.mem a δ) (limit : M.IsLimitOrdinal δ)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (terminalRead : ∀ i, M.mem i δ → (Rd_entry_d i δ (Urow 1) ↔ M.mem i strategy))
    (readDrop : ∀ i, M.mem i Δ ↔ M.mem i δ ∧ M.mem i strategy ∧ M.mem i (Urow 9))
    (noTopDrop : ¬ M.mem δ (Urow 9)) :
    ∀ i, M.mem i δ →
      ∃ j g, M.mem j strategy ∧ (i = j ∨ M.mem i j) ∧ It_map_d (Urow 3) j δ g := by
  have drops : ∀ i, M.mem i Δ ↔ M.mem i δ ∧ Rd_entry_d i δ (Urow 1) ∧ M.mem i (Urow 9) := by
    intro i
    refine (readDrop i).trans ⟨?_, ?_⟩
    · rintro ⟨hi, hs, hd⟩
      exact ⟨hi, (terminalRead i hi).mpr hs, hd⟩
    · rintro ⟨hi, edge, hd⟩
      exact ⟨hi, (terminalRead i hi).mp edge, hd⟩
  obtain_dep ⟨Tail, _order, readTail, _, _, cofinal, available⟩ :=
    js_phalanx_limit_tail_l Z tree maps bound rootBefore limit finite drops noTopDrop
  intro i hi
  obtain_dep ⟨j, hj, above⟩ := cofinal i hi
  have row := (readTail j).mp hj
  obtain_dep ⟨g, leg⟩ := available j δ hj row.2.1 (tree.order.refl δ bound)
  exact ⟨j, g, (terminalRead j row.1).mp row.2.1, Or.inr above, leg⟩

theoremₛ js_least_witness_passive_limit_common_of_archive_prefix_limit_row_l
    {ω a δ F B W β α T Q G E A K N L D Δ Δupper H : M.Domain}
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
      (∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ) →
      ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i (V 9))
    (archive : Js_cover_prefix_copy_archive_d Z ω F (Urow 2) (Urow 3) H)
    {b strategy : M.Domain} (branch : It_branch_d δ (V 1) b)
    (readB : ∀ x, M.mem x b ↔ ∃ r γ, Rd_entry_d r γ B ∧ M.mem x γ)
    (strategyBranch : It_branch_d δ (Urow 1) strategy)
    (rootBefore : M.mem a δ)
    (upperFinite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δupper)
    (terminalRead : ∀ i, M.mem i δ → (Rd_entry_d i δ (Urow 1) ↔ M.mem i strategy))
    (upperDrops : ∀ i, M.mem i Δupper ↔ M.mem i δ ∧ M.mem i strategy ∧ M.mem i (Urow 9))
    (noUpperTopDrop : ¬ M.mem δ (Urow 9))
    (selected : ∀ i, M.mem i δ →
      ∃ j, M.mem j b ∧ Rd_entry_d j δ (Urow 1) ∧ (i = j ∨ M.mem i j))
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
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B₀ (V 2) (V 3) d Y S P := by
  obtain_dep ⟨d', row⟩ := (upperTree.model_domain δ).mp δupper
  obtain_dep ⟨Y', S', literal, _⟩ := upperLiteral δ d' row
  have strategyLegs := js_cover_strategy_legs_of_upper_limit_l Z upperTree upperMaps
    δupper rootBefore limit upperFinite terminalRead upperDrops noUpperTopDrop
  exact js_least_witness_passive_limit_common_of_archive_strategy_limit_row_l Z
    (source := source) (un := un) (lowerTop := lowerTop) (lowerMaps := lowerMaps)
    (upperTree := upperTree) (δlower := δlower) (δupper := δupper)
    (mergeRead := mergeRead) (sameLowerDrops := sameLowerDrops)
    (successorRows := successorRows) (limitRows := limitRows)
    (limit := limit) (finite := finite) (readDrop := readDrop)
    (archive := archive) (branch := branch) (readB := readB)
    (strategyBranch := strategyBranch) (strategyLegs := strategyLegs)
    (selected := selected) (upperMaps := upperMaps) (dropSteps := dropSteps)
    (coverage := coverage) (upperLiteral := upperLiteral)
    (row := row) (target := literal)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
