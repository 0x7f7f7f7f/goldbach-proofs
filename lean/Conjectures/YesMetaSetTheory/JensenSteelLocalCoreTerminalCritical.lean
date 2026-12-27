import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreWeaselFirstArrow.LocalCoreComparisonBranch
import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreCommonFixedPointHull.LocalCoreComparisonHull
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial
import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreTerminalCritical.LocalCoreFirstCritical
import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreTerminalCritical.LocalCorePairedCritical

theorem Conjectures.YesMetaSetTheory.JensenSteelLocalCoreTerminalCritical :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let finiteFn := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  let branchStart (one β T G E zero t s i p e h : M.Domain) : Prop :=
    M.mem s β ∧ M.mem one s ∧ M.SuccessorOf s i ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T zero s ∧ entry s t T ∧
      (∀ q, M.mem one q → entry q t T → s = q ∨ M.mem s q) ∧
      entry i p E ∧ YesMetaZFC.SetTheory.LargeCardinal.It_map_d G zero s e ∧ YesMetaZFC.SetTheory.LargeCardinal.It_map_d G s t h
  (∀ {ω zero one β T Q G E A Degrees N L D α t f c W R d Y S : M.Domain}
      (tree : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z one β T Q G E A Degrees N L D)
      (maps : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z ω one T Q G D)
      (steps : ∀ i s, M.mem s β → M.mem one s → M.SuccessorOf s i → YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z ω T Q G E i s)
      (sources : ∀ h v, entry h v Q → YesMetaZFC.SetTheory.LargeCardinal.It_source_d Z ω v)
      (literal : ∀ h v, entry h v Q → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I v)
      (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
      (first : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_first_exchange_d T E N) (exchange : entry zero α N)
      (oα : M.IsOrdinal α) (afterRoots : M.mem one t) (terminal : YesMetaZFC.SetTheory.LargeCardinal.It_map_d G zero t f)
      (rootRow : entry zero c Q) (root : YesMetaZFC.SetTheory.Internal.Smem_d I c W R)
      (tipRow : entry t d Q) (target : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S) (ty : M.TransitiveSet Y),
      ∃ s i p e g κ ℓ F κ' crit critImage, branchStart one β T G E zero t s i p e g ∧
        YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ ℓ F ∧ M.mem κ α ∧ YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I W e κ κ' ∧
        (crit = κ ∨ M.mem crit κ) ∧ M.mem crit α ∧ YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I W f crit critImage) ∧
  (∀ {ω zero one β T Q G E A Degrees N L D α t f c W R d Y S
       γ T' Q' G' E' t' g labels keys eval targetEval thickSets : M.Domain}
      (tree : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z one β T Q G E A Degrees N L D)
      (maps : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z ω one T Q G D)
      (steps : ∀ i s, M.mem s β → M.mem one s → M.SuccessorOf s i → YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z ω T Q G E i s)
      (sources : ∀ h v, entry h v Q → YesMetaZFC.SetTheory.LargeCardinal.It_source_d Z ω v)
      (literal : ∀ h v, entry h v Q → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I v)
      (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
      (first : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_first_exchange_d T E N) (exchange : entry zero α N)
      (oα : M.IsOrdinal α) (afterRoots : M.mem one t) (terminal : YesMetaZFC.SetTheory.LargeCardinal.It_map_d G zero t f)
      (rootRow : entry zero c Q) (root : YesMetaZFC.SetTheory.Internal.Smem_d I c W R) (tw : M.TransitiveSet W)
      (tipRow : entry t d Q) (target : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S) (ty : M.TransitiveSet Y)
      (rightTree : YesMetaZFC.SetTheory.LargeCardinal.It_tree_core_d Z ω c γ T' Q' G' E')
      (rightTerminal : YesMetaZFC.SetTheory.LargeCardinal.It_map_d G' zero t' g) (rightTip : entry t' d Q')
      (ωW : M.mem ω W) (terms : M.MemberSubset labels ω)
      (sourceGraph : M.IsSetFunctionFromTo I eval keys W) (targetGraph : M.IsSetFunction I targetEval)
      (finiteInside : ∀ n s, M.mem n ω → finiteFn n W s →
        M.mem s W ∧ ∃ B, M.mem B W ∧ finiteFn n B s)
      (transport : ∀ {j u s p x s' x'}, (j = f ∨ j = g) → entry u u j →
        M.mem u labels → YesMetaZFC.SetTheory.KPair_d M p u s → entry p x eval → entry s s' j →
        entry x x' j → ∃ q, YesMetaZFC.SetTheory.KPair_d M q u s' ∧ entry q x' targetEval)
      (thick : ∀ Δ, (∀ x, M.mem x Δ ↔ M.mem x W ∧ entry x x f ∧ entry x x g) →
        M.mem Δ thickSets)
      (lowerDef : ∀ x, M.mem x α → YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_def_member_d I ω W labels eval thickSets x),
      ∃ s i p e h κ ℓ F κ' crit critImage, branchStart one β T G E zero t s i p e h ∧
        YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p κ ℓ F ∧ M.mem κ α ∧ YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I W e κ κ' ∧
        (crit = κ ∨ M.mem crit κ) ∧ M.mem crit α ∧
        YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I W f crit critImage ∧ YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I W g crit critImage) := by
  intro M Z
  dsimp only
  constructor
  · intro ω zero one β T Q G E A Degrees N L D α t f c W R d Y S
    intro tree maps steps sources literal empty second first exchange oα afterRoots terminal rootRow root tipRow target ty
    obtain ⟨s, i, p, e, g, κ, ℓ, F, κ', crit, critImage, start, data⟩ :=
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_local_core_weasel_terminal_critical_l
        Z tree maps steps sources literal empty second first exchange oα afterRoots terminal rootRow root tipRow target ty
    exact ⟨s, i, p, e, g, κ, ℓ, F, κ', crit, critImage,
      ⟨start.node, start.after_roots, start.successor, start.predecessor, start.on_branch,
        start.least, start.operation, start.first_map, start.tail_map⟩, data⟩
  · intro ω zero one β T Q G E A Degrees N L D α t f c W R d Y S
    intro γ T' Q' G' E' t' g labels keys eval targetEval thickSets
    intro tree maps steps sources literal empty second first exchange oα afterRoots terminal rootRow root tw tipRow target ty
    intro rightTree rightTerminal rightTip ωW terms sourceGraph targetGraph finiteInside transport thick lowerDef
    obtain ⟨s, i, p, e, h, κ, ℓ, F, κ', crit, critImage, start, data⟩ :=
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_local_core_paired_terminal_critical_l
        Z tree maps steps sources literal empty second first exchange oα afterRoots terminal rootRow root tw tipRow target ty
        rightTree rightTerminal rightTip ωW terms sourceGraph targetGraph finiteInside transport thick lowerDef
    exact ⟨s, i, p, e, h, κ, ℓ, F, κ', crit, critImage,
      ⟨start.node, start.after_roots, start.successor, start.predecessor, start.on_branch,
        start.least, start.operation, start.first_map, start.tail_map⟩, data⟩
