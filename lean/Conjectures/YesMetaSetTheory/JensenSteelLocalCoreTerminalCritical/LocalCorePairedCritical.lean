import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreTerminalCritical.LocalCoreFirstCritical
import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreCommonFixedPointHull.LocalCoreComparisonHull

/-! # The two old-root comparison maps have the same critical point

The two original terminal maps land in the same model. Their common fixed
points generate a hull containing every ordinal below the exchange cut.
The first moved ordinal of the phalanx map therefore has the same image
and is the first moved ordinal of the weasel map.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Jensen–Steel 6.1 and CMIP 6.11. In the old-root case the two actual
    terminal maps have a common critical point below the exchange ordinal.
    The first active phalanx payload and its original factors are retained. -/
theoremₛ js_local_core_paired_terminal_critical_l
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
    (rightTree : It_tree_core_d Z ω c γ T' Q' G' E')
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
    ∃ s i p e h κ ℓ F κ' crit critImage, Js_cover_branch_start_d one β T G E zero t s i p e h ∧
      It_payload_d p κ ℓ F ∧ M.mem κ α ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W e κ κ' ∧
      (crit = κ ∨ M.mem crit κ) ∧ M.mem crit α ∧
      Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f crit critImage ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W g crit critImage := by
  obtain_dep ⟨s, i, p, e, h, κ, ℓ, F, κ', crit, critImage, start, payload, below, firstCrit, le, critBelow, leftCrit⟩ :=
    js_local_core_weasel_terminal_critical_l Z tree maps steps sources literal empty second first
      exchange oα afterRoots terminal rootRow root tipRow target ty
  have left := maps.typed zero t f c W R d Y S terminal rootRow tipRow root.1 target.1
  have right := rightTree.diagram.elementary zero t' g c W R d Y S rightTerminal
    (rightTree.root zero empty) rightTip root.1 target.1
  have agree x (hx : M.mem x α) := js_local_core_def_common_image_l Z maps.omega ωW tw ty
    root target left right terms sourceGraph targetGraph finiteInside transport thick x (lowerDef x hx)
  obtain_dep ⟨y, fy, gy⟩ := agree crit critBelow
  have value := left.1.1.1.2 crit y critImage fy leftCrit.image
  refine ⟨s, i, p, e, h, κ, ℓ, F, κ', crit, critImage, start, payload, below, firstCrit, le, critBelow, leftCrit,
    ⟨leftCrit.ordinal, leftCrit.source, leftCrit.ordinal_image, value ▸ gy, leftCrit.moved, ?_⟩⟩
  intro x hx
  obtain_dep ⟨z, fz, gz⟩ := agree x (oα.transitive crit critBelow x hx)
  have fixed := left.1.1.1.2 x z x fz (leftCrit.fixed x hx)
  exact fixed ▸ gz

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
