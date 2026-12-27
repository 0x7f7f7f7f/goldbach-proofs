import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreTerminalCritical.CoverComparisonFirstArrow
import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreWeaselFirstArrow.LocalCoreComparisonBranch
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxHeightFromOriginalExtender.PhalanxOwnerPowers

/-! # The old weasel root moves below the exchange ordinal

Jensen–Steel 6.1 and Steel CMIP 6.11. The predecessor of the first nonroot
node rules out padding. The active row yields the critical point of the
actual first ultrapower. The tail preserves its strict movement since
elementary maps of transitive carriers never decrease ordinals.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_local_core_first_active_l
    {ω zero one β T Q G E A Degrees N L D t s i p e g c : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E A Degrees N L D)
    (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
    (start : Js_cover_branch_start_d one β T G E zero t s i p e g)
    (step : It_step_d Z ω T Q G E i s) (rootRow : Rd_entry_d zero c Q) :
    ∃ b d κ ℓ F, Rd_entry_d i b Q ∧ Rd_entry_d s d Q ∧
      It_payload_d p κ ℓ F ∧ It_active_d Z ω b c d e p := by
  obtain_dep ⟨k, b, c₀, d, e₀, p₀, pred, owner, parent, middle, arrow, operation, kind⟩ := step
  have samePred := pred.unique_l Z tree.order start.predecessor start.node
  subst k
  have sameParent := tree.models.2 zero c₀ c parent rootRow
  have sameOperation := tree.moves.2 i p₀ p operation start.operation
  subst c₀ p₀
  have sameArrow : e₀ = e := by
    obtain_dep ⟨u, uv, ue⟩ := arrow
    obtain_dep ⟨v, vu, ve⟩ := start.first_map
    exact tree.maps.2 u e₀ e ue (kpair_unique_l M Z.1 vu uv ▸ ve)
  subst e₀
  rcases kind with ⟨_, predEq, _, _⟩ | active
  · rcases ((tree.move_domain i).mp ⟨p, start.operation⟩).1 with eq | oneI
    · have oneZero := eq.symm.trans predEq.symm
      exact (empty zero (oneZero ▸ second.predecessor_mem)).elim
    · exact (empty one (predEq.symm ▸ oneI)).elim
  · have data := active
    obtain_dep ⟨κ, ℓ, F, _, _, _, _, payload, _⟩ := data
    exact ⟨b, d, κ, ℓ, F, owner, middle, payload, active⟩

/-- Select the least moved ordinal inside the original cut by separation on
    the actual terminal graph. Ordinal monotonicity excludes downward moves. -/
private theoremₛ js_local_core_least_moved_l
    {ω W R Y S c d f α κ ν : M.Domain}
    (hw : M.IsOmega ω) (tw : M.TransitiveSet W) (ty : M.TransitiveSet Y)
    (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d W Y f) (oα : M.IsOrdinal α)
    (below : M.mem κ α) (moved : Rd_entry_d κ ν f) (increases : M.mem κ ν) :
    ∃ crit critImage, (crit = κ ∨ M.mem crit κ) ∧ M.mem crit α ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f crit critImage := by
  obtainₛ B, read := ⟪x ∈ α | ∃ y, Rd_entry_d(x, y, f) ∧ x ∈ y⟫
  have κB := (read κ).mpr ⟨below, ν, moved, increases⟩
  obtain_dep ⟨crit, hB, least⟩ := oα.wellOrder.least B (fun x hx => ((read x).mp hx).1) ⟨κ, κB⟩
  obtain_dep ⟨hα, critImage, image, strictly⟩ := (read crit).mp hB
  have oCrit := oα.mem hα
  have critW := map.1.1.input_mem_of_pairMember image
  have oCritImage := map.ordinal_l Z hw tw ty root target image oCrit
  have critLe := (least κ κB).imp (Z.1.eq_of_same_members crit κ) id
  refine ⟨crit, critImage, critLe, hα,
    ⟨oCrit, critW, oCritImage, image, fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) crit (eq.symm ▸ strictly), ?_⟩⟩
  intro x hx
  have ox := oCrit.mem hx
  obtain_dep ⟨y, _, xy⟩ := map.1.1.2.2 x (tw crit critW x hx)
  have oy := map.ordinal_l Z hw tw ty root target xy ox
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ox oy with eq | xyOrd | yxOrd
  · exact eq.symm ▸ xy
  · have xB := (read x).mpr ⟨oα.transitive crit hα x hx, y, xy, xyOrd⟩
    rcases least x xB with eq | critX
    · have same := Z.1.eq_of_same_members crit x eq
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) crit (same.symm ▸ hx)).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) crit (oCrit.transitive x hx crit critX)).elim
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) y ((map.ordinal_le_l Z hw tw ty root target xy ox) y yxOrd)).elim

/-- The original old-root map has a critical point below the exchange
    ordinal. The first active payload and both original factors are kept
    for the compatibility argument at the common target. -/
theoremₛ js_local_core_weasel_terminal_critical_l
    {ω zero one β T Q G E A Degrees N L D α t f c W R d Y S : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem one s → M.SuccessorOf s i → It_step_d Z ω T Q G E i s)
    (sources : ∀ h v, Rd_entry_d h v Q → It_source_d Z ω v)
    (literal : ∀ h v, Rd_entry_d h v Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) v)
    (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (oα : M.IsOrdinal α) (afterRoots : M.mem one t) (terminal : It_map_d G zero t f)
    (rootRow : Rd_entry_d zero c Q) (root : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R)
    (tipRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (ty : M.TransitiveSet Y) :
    ∃ s i p e g κ ℓ F κ' crit critImage, Js_cover_branch_start_d one β T G E zero t s i p e g ∧
      It_payload_d p κ ℓ F ∧ M.mem κ α ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W e κ κ' ∧
      (crit = κ ∨ M.mem crit κ) ∧ M.mem crit α ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f crit critImage := by
  obtain_dep ⟨s, i, p, e, g, start⟩ := js_cover_first_branch_arrow_l Z tree maps
    (Or.inl second.predecessor_mem) afterRoots terminal
  obtain_dep ⟨b, d₀, κ, ℓ, F, ownerRow, middleRow, payload, active⟩ :=
    js_local_core_first_active_l Z tree empty second start
      (steps i s start.node start.after_roots start.successor) rootRow
  have below := (js_local_core_exchange_root_iff_l Z tree empty second first exchange
    start.successor start.predecessor start.operation payload).mp rfl
  obtain_dep ⟨O, U, _, ownerModel, owner⟩ :=
    (sources i b ownerRow).mem_l Z (literal i b ownerRow)
  obtain_dep ⟨W₀, R₀, _, rootModel, parent⟩ :=
    (sources zero c rootRow).mem_l Z (literal zero c rootRow)
  obtain ⟨sameW, sameR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) rootModel.1 root.1
  subst W₀ R₀
  obtain_dep ⟨X, P, middle, tx⟩ := literal s d₀ middleRow
  obtain_dep ⟨loc, agree, ultra⟩ :=
    active.read_l Z owner parent ownerModel root middle tx payload
  have ord := loc.ordinals_l (ZF.modelsKP Z) owner.transitive owner.code
  obtain_dep ⟨_, κO, _, _, pre⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) owner.code).mp loc
  simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at pre
  obtain_dep ⟨_, ownerκ⟩ := owner.rebase_l κO (ord.1.transitive ω pre.1.2.2.1)
    (sc_ordinal_small_l Z owner.omega owner.transitive ownerModel owner.theory κO ord.1)
  obtain_dep ⟨_, source⟩ := agree.subset_l.alphabet_l Z ownerκ parent ord.1
  have reverse : Ea_agree_d ω κ W O := fun n B C hn space sub => (agree n B C hn space sub).symm
  have powers := js_phalanx_owner_finite_powers_l Z owner loc
  have family := (loc.measures_l Z owner.omega (ownerκ.read_source_l Z) ownerκ.code ownerκ.theory powers).transfer_l agree
  have firstMap := ultra.elementary_l Z root.1 middle.1
  obtain_dep ⟨κ', κ'X, image⟩ := firstMap.1.1.2.2 κ source.cardinal_mem
  have critical := ultra.critical_l Z source family ownerκ reverse loc pre.1.2.2.2.2.1 root middle image
  have tail := maps.typed s t g d₀ X P d Y S start.tail_map middleRow tipRow middle.1 target.1
  have κκ' : M.mem κ κ' := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) critical.ordinal critical.ordinal_image with eq | lt | gt
    · exact (critical.moved eq).elim
    · exact lt
    · have le := firstMap.ordinal_le_l Z maps.omega source.transitive tx root middle image critical.ordinal
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) κ' (le κ' gt)).elim
  obtain_dep ⟨ν, _, tailImage⟩ := tail.1.1.2.2 κ' κ'X
  have κν := (tail.ordinal_le_l Z maps.omega tx ty middle target tailImage critical.ordinal_image) κ κκ'
  have moved := maps.commute zero s t e g f start.first_map start.tail_map terminal κ κ' ν image tailImage
  have last := maps.typed zero t f c W R d Y S terminal rootRow tipRow root.1 target.1
  obtain_dep ⟨crit, critImage, le, critBelow, terminalCrit⟩ := js_local_core_least_moved_l Z
    maps.omega source.transitive ty root target last oα below moved κν
  exact ⟨s, i, p, e, g, κ, ℓ, F, κ', crit, critImage, start, payload, below, critical, le, critBelow, terminalCrit⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
