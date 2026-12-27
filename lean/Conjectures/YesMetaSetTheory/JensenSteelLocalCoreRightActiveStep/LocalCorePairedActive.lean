import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreTerminalCritical.LocalCorePairedCritical
import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreRightActiveStep.LocalCoreRightCriticalStep
import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreRightActiveStep.LocalCoreActivePayload

/-! # An actual right extender at the common critical point of §6.1

Assuming the terminal phalanx branch comes from the old weasel root, the
paired terminal maps share a critical point below the exchange ordinal.
The right diagram then supplies an actual extender and its collapsed
ultrapower at the least branch stage that moves this point.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Jensen–Steel 6.1 and CMIP 6.11. On the old-root branch, the common
    terminal critical point is the critical point of a specific original
    right extender. Preserve the original left start, the right step
    its source and ultrapower, and fixation by the earlier right maps. -/
theoremₛ js_local_core_paired_right_active_l
    {ω zero one β T Q G E A Degrees N L D α t f c W R d Y S
      γ T' Q' G' E' t' g labels keys eval targetEval thickSets : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem one s → M.SuccessorOf s i → It_step_d Z ω T Q G E i s)
    (sources : ∀ h v, Rd_entry_d h v Q → It_source_d Z ω v)
    (literal : ∀ h v, Rd_entry_d h v Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) v)
    (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (oα : M.IsOrdinal α) (afterRoots : M.mem one t) (terminal : It_map_d G zero t f)
    (rootRow : Rd_entry_d zero c Q) (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (tw : M.TransitiveSet W)
    (tipRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (ty : M.TransitiveSet Y)
    (rightTree : It_tree_d Z ω c γ T' Q' G' E')
    (rightLiteral : ∀ h v, Rd_entry_d h v Q' → It_mem_d (kp_pair_l (ZF.modelsKP Z)) v)
    (rightTerminal : It_map_d G' zero t' g) (rightTip : Rd_entry_d t' d Q')
    (ωW : M.mem ω W) (terms : M.MemberSubset labels ω)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) eval keys W) (targetGraph : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) targetEval)
    (finiteInside : ∀ n s, M.mem n ω → Fn0_d n W s →
      M.mem s W ∧ ∃ B, M.mem B W ∧ Fn0_d n B s)
    (transport : ∀ {j u s p x s' x'}, (j = f ∨ j = g) → Rd_entry_d u u j →
      M.mem u labels → KPair_d M p u s → Rd_entry_d p x eval → Rd_entry_d s s' j →
      Rd_entry_d x x' j → ∃ q, KPair_d M q u s' ∧ Rd_entry_d q x' targetEval)
    (thick : ∀ Δ, (∀ x, M.mem x Δ ↔ M.mem x W ∧ Rd_entry_d x x f ∧ Rd_entry_d x x g) →
      M.mem Δ thickSets)
    (lowerDef : ∀ x, M.mem x α → Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω W labels eval thickSets x) :
    ∃ s i p e h κ ℓ F κ' crit critImage,
      Js_cover_branch_start_d one β T G E zero t s i p e h ∧
      It_payload_d p κ ℓ F ∧ M.mem κ α ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W e κ κ' ∧
      (crit = κ ∨ M.mem crit κ) ∧ M.mem crit α ∧
      Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f crit critImage ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W g crit critImage ∧
      ∃ s' i' k' b' a' q' e' h' p' X P x K Y₀ S₀ ℓ' F',
        M.mem s' γ ∧ Rd_entry_d s' t' T' ∧ M.SuccessorOf s' i' ∧ It_pred_d T' k' s' ∧
        Rd_entry_d i' b' Q' ∧ Rd_entry_d k' a' Q' ∧ Rd_entry_d s' q' Q' ∧
        It_map_d G' k' s' e' ∧ It_map_d G' s' t' h' ∧ Rd_entry_d i' p' E' ∧
        It_payload_d p' crit ℓ' F' ∧ M.mem crit ℓ' ∧
        Smem_d (kp_pair_l (ZF.modelsKP Z)) a' X P ∧ Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω crit K X P ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) q' Y₀ S₀ ∧ M.TransitiveSet Y₀ ∧
        It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω crit ℓ' F' a' q' e' ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X e' crit x ∧
        ∀ v u, M.mem v s' → Rd_entry_d v t' T' → It_map_d G' zero v u → Rd_entry_d crit crit u := by
  obtain_dep ⟨s, i, p, e, h, κ, ℓ, F, κ', crit, critImage, start, payload, below, firstCrit,
    le, critBelow, leftCrit, rightCrit⟩ := js_local_core_paired_terminal_critical_l Z tree maps steps sources
      literal empty second first exchange oα afterRoots terminal rootRow root tw tipRow target ty
      rightTree.toIt_tree_core_d rightTerminal rightTip ωW terms sourceGraph targetGraph finiteInside transport thick lowerDef
  obtain_dep ⟨s', i', k', b', a', q', e', h', p', X, P, x, hs', branch, succ, pred, owner, parent, tip,
    edge, tail, move, active, parentModel, _, edgeCrit, fixed⟩ :=
    js_local_core_right_critical_step_l Z rightTree.toIt_tree_core_d empty root tw rightTip target ty
      rightLiteral rightTerminal rightCrit
  obtain_dep ⟨ℓ', F', K, Y₀, S₀, payload', critLength, source, middle, trans, ultra⟩ :=
    js_local_core_right_active_payload_l Z rightTree.sources rightLiteral owner parent tip parentModel edgeCrit active
  exact ⟨s, i, p, e, h, κ, ℓ, F, κ', crit, critImage, start, payload, below, firstCrit, le, critBelow,
    leftCrit, rightCrit, s', i', k', b', a', q', e', h', p', X, P, x, K, Y₀, S₀, ℓ', F', hs', branch, succ,
    pred, owner, parent, tip, edge, tail, move, payload', critLength, parentModel, source, middle, trans,
    ultra, edgeCrit, fixed⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
