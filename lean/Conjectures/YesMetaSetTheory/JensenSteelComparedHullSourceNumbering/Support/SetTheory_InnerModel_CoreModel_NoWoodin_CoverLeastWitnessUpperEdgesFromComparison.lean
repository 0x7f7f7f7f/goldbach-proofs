import Conjectures.YesMetaSetTheory.JensenSteelComparedHullSourceNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessUpperTailGeometry
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullSourceNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_SpecialPhalanxCopyOrder

/-! # 复制尾段中下降的反射

实际后继步只保证上侧下降反射到下侧。证明把下侧有限下降集作为共同尾段
的界，无需要求两侧严格前驱的下降集相等。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_cover_common_tail_of_reflected_drops_l
    {ω a δ β α T Q G E Applied Degree N L D Δ : M.Domain}
    {Urow : Fin 11 → M.Domain}
    (lowerTree : Js_phalanx_tables_d Z a β T Q G E Applied Degree N L D)
    (lowerMaps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (upperTree : Js_phalanx_tables_d Z a α
      (Urow 1) (Urow 2) (Urow 3) (Urow 4) (Urow 5)
      (Urow 6) (Urow 7) (Urow 8) (Urow 9))
    (upperMaps : Js_phalanx_actual_maps_d Z ω a (Urow 1) (Urow 2) (Urow 3) (Urow 9))
    (δlower : M.mem δ β) (haδ : M.mem a δ) (limit : M.IsLimitOrdinal δ)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (lowerReadDrop : ∀ i, M.mem i Δ ↔ M.mem i δ ∧ Rd_entry_d i δ T ∧ M.mem i D)
    (noLowerDrop : ¬ M.mem δ D)
    (upperDropSteps : ∀ r, M.mem r (Urow 9) → ∃ i, M.SuccessorOf r i)
    (sync : ∀ i j, M.mem j δ → (Rd_entry_d i j T ↔ Rd_entry_d i j (Urow 1)))
    (steps : ∀ i j, M.mem j δ → M.mem a j → M.SuccessorOf j i →
      Js_cover_copy_successor_d T (Urow 1) D (Urow 9) j)
    (upperEdges : ∀ i, M.mem i δ → Rd_entry_d i δ T →
      M.mem a i → M.MemberSubset Δ i → Rd_entry_d i δ (Urow 1)) :
    ∃ H,
      (∀ i, M.mem i H ↔ M.mem i δ ∧ Rd_entry_d i δ T ∧ M.mem a i ∧ M.MemberSubset Δ i) ∧
      (∀ i, M.mem i δ → ∃ j, M.mem j H ∧ M.mem i j) ∧
      (∀ i, M.mem i H → ∃ f, It_map_d G i δ f) ∧
      ∀ i, M.mem i H → ∃ g, It_map_d (Urow 3) i δ g := by
  obtain_dep ⟨H, _, readH, _, _, cofinal, available⟩ :=
    js_phalanx_limit_tail_l Z lowerTree lowerMaps δlower haδ limit finite
      lowerReadDrop noLowerDrop
  have top i (hi : M.mem i H) : Rd_entry_d i δ (Urow 1) := by
    obtain_dep ⟨hδ, hEdge, hRoot, hDrop⟩ := (readH i).mp hi
    exact upperEdges i hδ hEdge hRoot hDrop
  have noUpperDrop : ¬ M.mem δ (Urow 9) := by
    intro h
    obtain_dep ⟨i, succ⟩ := upperDropSteps δ h
    exact it_successor_not_limit_l Z.1 (limit.1.mem succ.predecessor_mem) succ limit
  have reflect r (hr : M.mem r δ) (hrTop : Rd_entry_d r δ (Urow 1))
      (hrDrop : M.mem r (Urow 9)) : M.mem r Δ := by
    obtain_dep ⟨j, hj, rj⟩ := cofinal r hr
    obtain_dep ⟨hjδ, hjTop, _, _⟩ := (readH j).mp hj
    have edge : Rd_entry_d r j (Urow 1) := by
      rcases upperTree.order.chain r j δ hrTop (top j hj) with forward | reverse
      · exact forward
      · rcases upperTree.order.forward j r reverse with eq | h
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) r (eq ▸ rj)).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) r ((limit.1.mem hr).transitive j h r rj)).elim
    have lowerEdge := lowerTree.order.trans r j δ ((sync r j hjδ).mpr edge) hjTop
    obtain_dep ⟨i, succ⟩ := upperDropSteps r hrDrop
    have rootBelow := (upperTree.drop_bound r hrDrop).2
    exact (lowerReadDrop r).mpr
      ⟨hr, lowerEdge, (steps i r hr rootBelow succ).reflects_drop hrDrop⟩
  refine ⟨H, readH, cofinal, ?_, ?_⟩
  · intro i hi
    exact available i δ hi ((readH i).mp hi).2.1 (lowerTree.order.refl δ δlower)
  · intro i hi
    obtain_dep ⟨hiδ, _, ai, dropBelow⟩ := (readH i).mp hi
    apply upperMaps.available i δ (top i hi)
    intro r ir rδ different blocked
    have irOrd := (upperTree.order.forward i r ir).resolve_left (fun eq => different eq.symm)
    rcases blocked with ra | eq | rd
    · have ia := (limit.1.mem haδ).transitive r ra i irOrd
      exact KP.mem_irrefl_d (ZF.modelsKP Z) i ((limit.1.mem hiδ).transitive a ai i ia)
    · have ia : M.mem i a := eq ▸ irOrd
      exact KP.mem_irrefl_d (ZF.modelsKP Z) i ((limit.1.mem hiδ).transitive a ai i ia)
    · have hr := (upperTree.order.forward r δ rδ).resolve_left
        (fun eq => noUpperDrop (eq ▸ rd))
      have ri := dropBelow r (reflect r hr rδ rd)
      exact KP.mem_irrefl_d (ZF.modelsKP Z) r ((limit.1.mem hr).transitive i irOrd r ri)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
