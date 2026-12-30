import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreRightCriticalStep
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreActivePayload
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparisonDisagreementIndex

/-! # The completed index of the W-side first critical movement

The actual W-side terminal map determines the first successor which moves
its critical point. Its extender payload is read from the move table and
matched with the full row in the original extender sequence. Agreement of
the two compared sequences below the exchange cut bounds the completed
Jensen index. For an applied extender below the cut, the returned proper
restriction gives the precise relation with the completed extender.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_local_core_right_critical_indexed_application_l
    {ω zero c γ T Q E G t g W R d Y S κ image owners rows : M.Domain}
    (tree : It_tree_d Z ω c γ T Q G E)
    (empty : ∀ x, ¬ M.mem x zero)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (tw : M.TransitiveSet W)
    (targetRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (ty : M.TransitiveSet Y)
    (literal : ∀ i a, Rd_entry_d i a Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) a)
    (terminal : It_map_d G zero t g) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W g κ image)
    (indexed : Steel_indexed_moves_d Z ω Q E owners rows) :
    ∃ s i pred b a q e h p X P image₁ L F index A row full,
      M.mem s γ ∧ Rd_entry_d s t T ∧ M.SuccessorOf s i ∧ It_pred_d T pred s ∧
      Rd_entry_d i b Q ∧ Rd_entry_d pred a Q ∧ Rd_entry_d s q Q ∧
      It_map_d G pred s e ∧ It_map_d G s t h ∧ Rd_entry_d i p E ∧
      It_active_d Z ω b a q e p ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) a X P ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X e κ image₁ ∧
      It_payload_d p κ L F ∧ M.IsOrdinal index ∧
      Steel_indexed_application_d ω Q E owners rows i index ∧
      Rd_entry_d i A owners ∧ Rd_entry_d i row rows ∧ M.mem row A ∧
      Rd_triple_d row index κ full ∧
      ((L = index ∧ F = full) ∨ (M.mem L index ∧ ∀ v U, Rd_entry_d v U F ↔
        (∃ n, M.mem n ω ∧ Fn0_d n L v) ∧ Rd_entry_d v U full)) ∧
      ∀ v u, M.mem v s → Rd_entry_d v t T → It_map_d G zero v u → Rd_entry_d κ κ u := by
  obtain_dep ⟨s, i, pred, b, a, q, e, h, p, X, P, image₁, hs, st, succ, parent,
      ownerRow, predRow, stageRow, firstMap, tail, operation, active, source, _,
      stepCritical, prefixFixed⟩ :=
    js_local_core_right_critical_step_l Z tree.toIt_tree_core_d empty root tw targetRow
      target ty literal terminal critical
  obtain_dep ⟨L, F, _, _, _, payload, _, _, _, _, _⟩ :=
    js_local_core_right_active_payload_l Z tree.sources literal ownerRow predRow
      stageRow source stepCritical active
  obtain_dep ⟨index, application⟩ := indexed.total i p κ L F operation payload
  have indexData := application
  obtain_dep ⟨_, A, row, p', κ', L', F', full, _, owner, selected, rowMem, tag,
      recordedMove, recordedPayload, indexOrdinal, restricted⟩ := indexData
  have samePayload := tree.toIt_tree_core_d.move_function.2 i p' p recordedMove operation
  subst p'
  obtain ⟨sameCritical, sameLength, sameGraph⟩ := recordedPayload.unique_l payload
  subst κ' L' F'
  exact ⟨s, i, pred, b, a, q, e, h, p, X, P, image₁, L, F, index, A, row, full,
    hs, st, succ, parent, ownerRow, predRow, stageRow, firstMap, tail, operation, active,
    source, stepCritical, payload, indexOrdinal, application, owner, selected, rowMem,
    tag, restricted, prefixFixed⟩

/-- The original competing sequence supplies a least disagreement and agrees
    with the W-side sequence below the exchange cut. The two remaining
    index cases are equality with the cut and strict extension past it.
    If the applied payload is short, its graph is cut out of the completed
    row on precisely the finite supports in the applied length. -/
theoremₛ js_local_core_right_selected_disagreement_index_l
    {ω zero c γ T Q E G t g W R d Y S κ image owners rows competitorOwners α : M.Domain}
    (tree : It_tree_d Z ω c γ T Q G E)
    (empty : ∀ x, ¬ M.mem x zero)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (tw : M.TransitiveSet W)
    (targetRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (ty : M.TransitiveSet Y)
    (literal : ∀ i a, Rd_entry_d i a Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) a)
    (terminal : It_map_d G zero t g) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W g κ image)
    (indexed : Steel_indexed_moves_d Z ω Q E owners rows) (oα : M.IsOrdinal α)
    (comparison : ∀ i index A, Steel_indexed_application_d ω Q E owners rows i index →
      Rd_entry_d i A owners →
      ∃ j B, Rd_entry_d j B competitorOwners ∧ Js_cover_first_disagreement_d A B index ∧
        ∀ k r point graph, M.mem k α → Rd_triple_d r k point graph →
          (M.mem r A ↔ M.mem r B)) :
    ∃ s i pred e h p L F index A row full j B,
      Rd_entry_d s t T ∧ M.SuccessorOf s i ∧ It_pred_d T pred s ∧
      It_map_d G pred s e ∧ It_map_d G s t h ∧ Rd_entry_d i p E ∧
      It_payload_d p κ L F ∧ Rd_entry_d i A owners ∧ Rd_entry_d i row rows ∧
      M.mem row A ∧ Rd_triple_d row index κ full ∧
      Rd_entry_d j B competitorOwners ∧ Js_cover_first_disagreement_d A B index ∧
      (α = index ∨ M.mem α index) ∧
      (M.mem L α → M.mem L index ∧ ∀ v U, Rd_entry_d v U F ↔
        (∃ n, M.mem n ω ∧ Fn0_d n L v) ∧ Rd_entry_d v U full) ∧
      ∀ v u, M.mem v s → Rd_entry_d v t T → It_map_d G zero v u → Rd_entry_d κ κ u := by
  obtain_dep ⟨s, i, pred, _, _, _, e, h, p, _, _, _, L, F, index, A, row, full,
      _, st, succ, parent, _, _, _, firstMap, tail, operation, _, _, _, payload,
      indexOrdinal, application, owner, selected, rowMem, tag, restricted, prefixFixed⟩ :=
    js_local_core_right_critical_indexed_application_l Z tree empty root tw
      targetRow target ty literal terminal critical indexed
  obtain_dep ⟨j, B, competitor, disagree, agree⟩ := comparison i index A application owner
  have bound : α = index ∨ M.mem α index := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oα indexOrdinal with same | lt | below
    · exact Or.inl same
    · exact Or.inr lt
    · obtain_dep ⟨r, point, graph, code, member⟩ := disagree.differs
      have same := agree index r point graph below code
      exact (member.elim (fun h => h.2 (same.mp h.1)) (fun h => h.2 (same.mpr h.1))).elim
  have short (hL : M.mem L α) : M.mem L index ∧ ∀ v U, Rd_entry_d v U F ↔
      (∃ n, M.mem n ω ∧ Fn0_d n L v) ∧ Rd_entry_d v U full := by
    rcases restricted with ⟨eq, _⟩ | proper
    · have below : M.mem index α := eq ▸ hL
      rcases bound with same | strict
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) α (same.symm ▸ below)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) index (indexOrdinal.transitive α strict index below)).elim
    · exact proper
  exact ⟨s, i, pred, e, h, p, L, F, index, A, row, full, j, B, st, succ, parent,
    firstMap, tail, operation, payload, owner, selected, rowMem, tag, competitor,
    disagree, bound, short, prefixFixed⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
