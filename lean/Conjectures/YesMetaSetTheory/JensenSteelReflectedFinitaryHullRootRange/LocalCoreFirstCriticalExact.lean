import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreTerminalCritical.LocalCoreFirstCritical
import Conjectures.YesMetaSetTheory.JensenSteelReflectedFinitaryHullRootRange.PhalanxExchangeTailFixed

/-! # The critical point of the original weasel-root leg in §6.1

On the old-root branch the first extender is applied to `W` and has
critical point below the zero-root exchange ordinal. On the remaining
branch the earliest-predecessor rule changes the bound. The actual tail
fixes the critical point of this first extender and everything below it.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Jensen–Steel 6.1 and Steel CMIP 6.11. The least moved ordinal of the
    actual weasel-root comparison map is the critical point of its first
    extender. The original tail fixes the first critical point itself, as
    needed to compare the components indexed by that point. -/
theoremₛ js_local_core_weasel_exact_terminal_critical_l
    {ω zero one β T Q G E A Degrees N L D α t f c W R d Y S : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem one s → M.SuccessorOf s i → It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s β → M.mem one s → M.IsLimitOrdinal s → It_limit_d T Q G s)
    (sources : ∀ h v, Rd_entry_d h v Q → It_source_d Z ω v)
    (literal : ∀ h v, Rd_entry_d h v Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) v)
    (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (oα : M.IsOrdinal α) (afterRoots : M.mem one t) (terminal : It_map_d G zero t f)
    (rootRow : Rd_entry_d zero c Q) (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (tw : M.TransitiveSet W)
    (tipRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (ty : M.TransitiveSet Y) :
    ∃ s i p e h κ ℓ F κImage image,
      Js_cover_branch_start_d one β T G E zero t s i p e h ∧
      It_payload_d p κ ℓ F ∧ M.mem κ α ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W e κ κImage ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f κ image ∧
      Rd_entry_d κ κ h ∧ ∀ x, M.mem x κ → Rd_entry_d x x h := by
  obtain_dep ⟨s, i, p, e, h, κ, ℓ, F, κImage, least, image, start, payload, below, crit, le, _, endCrit⟩ :=
    js_local_core_weasel_terminal_critical_l Z tree maps steps sources literal empty second first
      exchange oα afterRoots terminal rootRow root tipRow target ty
  obtain_dep ⟨b, stageRow⟩ := (tree.model_domain s).mp start.node
  obtain_dep ⟨X, P, stage, tx⟩ := literal s b stageRow
  have firstMap := maps.typed zero s e c W R b X P start.first_map rootRow stageRow root.1 stage.1
  have endMap := maps.typed zero t f c W R d Y S terminal rootRow tipRow root.1 target.1
  have up : M.mem κ κImage := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) crit.ordinal crit.ordinal_image with same | higher | lower
    · exact (crit.moved same).elim
    · exact higher
    · have monotone := firstMap.ordinal_le_l Z maps.omega tw tx root stage crit.image crit.ordinal
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) κImage (monotone κImage lower)).elim
  have κX := tx κImage (firstMap.1.1.output_mem_of_pairMember crit.image) κ up
  obtainₛ bound, successor := ⟪succₛ(κ)⟫
  have inCut : M.MemberSubset bound α := fun x hx => ((successor x).mp hx).elim
    (oα.transitive κ below x) (fun eq => (Z.1.eq_of_same_members x κ eq).symm ▸ below)
  have inStage : M.MemberSubset bound X := fun x hx => ((successor x).mp hx).elim
    (tx κ κX x) (fun eq => (Z.1.eq_of_same_members x κ eq).symm ▸ κX)
  have zeroBefore := (tree.order.ordinal.mem start.node).transitive one start.after_roots zero second.predecessor_mem
  have fixed := js_phalanx_exchange_tail_fixed_l Z tree maps steps limits sources literal first exchange
    zeroBefore (Or.inr start.after_roots) oα (KP.successor_isOrdinal (ZF.modelsKP Z) crit.ordinal successor)
    inCut stageRow stage inStage t h start.tail_map
  have stays x (hx : M.mem x κ) := fixed x ((successor x).mpr (Or.inl hx))
  have exactCrit : least = κ := by
    rcases le with same | lt
    · exact same
    · have unchanged := maps.commute zero s t e h f start.first_map start.tail_map terminal least least least
        (crit.fixed least lt) (stays least lt)
      exact (endCrit.moved (endMap.1.1.1.2 least least image unchanged endCrit.image)).elim
  exact ⟨s, i, p, e, h, κ, ℓ, F, κImage, image, start, payload, below, crit,
    exactCrit ▸ endCrit, fixed κ successor.predecessor_mem, stays⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
