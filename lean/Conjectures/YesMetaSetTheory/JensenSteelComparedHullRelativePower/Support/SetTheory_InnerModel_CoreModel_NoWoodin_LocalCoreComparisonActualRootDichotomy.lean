import Conjectures.YesMetaSetTheory.JensenSteelComparedHullRelativePower.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreComparisonFixedEmbedding


/-! # Actual terminal-root cases in the local two-root comparison

Classify a single terminal map by its source root. The map itself
produces the no-drop evidence on the second-root branch. An old-root
map to the second root is excluded by the tree table’s root condition.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- The actual second-root map supplies both its tree edge and its
    branch-wide no-drop evidence.  The existing terminal producer then
    returns the elementary map and fixation below the exchange cut. -/
theoremₛ js_local_core_actual_second_root_terminal_l
    {ω zero one β T Q G E Applied Degrees N L D α t f c X R d Y S : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E Applied Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem one s → M.SuccessorOf s i →
      It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s β → M.mem one s → M.IsLimitOrdinal s →
      It_limit_d T Q G s)
    (sources : ∀ i d, Rd_entry_d i d Q → It_source_d Z ω d)
    (literal : ∀ i d, Rd_entry_d i d Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) d)
    (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (oα : M.IsOrdinal α)
    (lastRootRow : Rd_entry_d one c Q) (lastRoot : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (low : M.MemberSubset α X)
    (targetRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (terminal : It_map_d G one t f) :
    ∃ g, It_map_d G one t g ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y g ∧
      ∀ x, M.mem x α → Rd_entry_d x x g := by
  have onBranch : Rd_entry_d one t T := tree.map_order one t f terminal
  have noDrop : ∀ i, Rd_entry_d one i T → Rd_entry_d i t T → i ≠ one →
      ¬ M.mem i D := by
    intro i oneI iT different drop
    exact different (tree.map_drop one t f i terminal drop oneI iT)
  obtain_dep ⟨g, lastMap, lastArrow, _, lastFixed⟩ :=
    js_local_core_terminal_embedding_l Z tree maps steps limits sources literal
      second first exchange oα lastRootRow lastRoot low targetRow target
      onBranch noDrop
  exact ⟨g, lastMap, lastArrow, lastFixed⟩

/-- Read both possibilities for the source of the actual terminal map. -/
theoremₛ js_local_core_actual_root_dichotomy_l
    {ω zero one β T Q G E Applied Degrees N L D α t r f
      lastCode X R lastTipCode Y S oldRootCode W R₀ oldTipCode Y₀ S₀
      τ allowed hullTable hullGraph : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E Applied Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem one s → M.SuccessorOf s i →
      It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s β → M.mem one s → M.IsLimitOrdinal s →
      It_limit_d T Q G s)
    (sources : ∀ i d, Rd_entry_d i d Q → It_source_d Z ω d)
    (literal : ∀ i d, Rd_entry_d i d Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) d)
    (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (oα : M.IsOrdinal α)
    (lastRootRow : Rd_entry_d one lastCode Q)
    (lastRoot : Smem_d (kp_pair_l (ZF.modelsKP Z)) lastCode X R) (low : M.MemberSubset α X)
    (lastTipRow : r = one → Rd_entry_d t lastTipCode Q)
    (lastTarget : Smem_d (kp_pair_l (ZF.modelsKP Z)) lastTipCode Y S)
    (rootRow : Rd_entry_d zero oldRootCode Q)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) oldRootCode W R₀) (rootTransitive : M.TransitiveSet W)
    (tipRow : r = zero → Rd_entry_d t oldTipCode Q)
    (tipModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) oldTipCode Y₀ S₀) (tipTransitive : M.TransitiveSet Y₀)
    (defW : ∀ ξ, M.mem ξ τ →
      Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω W hullTable hullGraph allowed ξ)
    (oτ : M.IsOrdinal τ) (ατ : α = τ ∨ M.mem α τ)
    (rootSource : M.mem r one ∨ r = one)
    (terminal : It_map_d G r t f) :
    (r = one ∧ ∃ h, It_map_d G one t h ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω lastCode lastTipCode X Y h ∧
      ∀ x, M.mem x α → Rd_entry_d x x h) ∨
    (r = zero ∧ (t = zero ∨ M.mem one t ∧ ∃ s i p e h κ ℓ F κImage image stageCode X₀ P₀,
        Js_cover_branch_start_d one β T G E zero t s i p e h ∧
        It_payload_d p κ ℓ F ∧ M.mem κ α ∧ M.mem κ τ ∧
        Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω W hullTable hullGraph allowed κ ∧
        Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W e κ κImage ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f κ image ∧
        Rd_entry_d κ κ h ∧ (∀ x, M.mem x κ → Rd_entry_d x x h) ∧
        (¬ ∃ x, Rd_entry_d x κ f) ∧
        Rd_entry_d s stageCode Q ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X₀ P₀ ∧
        M.TransitiveSet X₀)) := by
  have roots : r = zero ∨ r = one := by
    rcases rootSource with rOne | rOne
    · rcases (second r).mp rOne with below | same
      · exact (empty r below).elim
      · exact Or.inl (Z.1.eq_of_same_members r zero same)
    · exact Or.inr rOne
  rcases roots with root | root
  · apply Or.inr
    refine ⟨root, ?_⟩
    have oldTerminal : It_map_d G zero t f := root ▸ terminal
    have oldOrder := tree.map_order zero t f oldTerminal
    have ot := tree.order.ordinal.mem (tree.order.bound zero t oldOrder).2
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (tree.order.ordinal.mem tree.last_root) ot with
      same | oneT | tOne
    · have rootEdge := tree.root_order zero one (Or.inr rfl) second.predecessor_mem
      have endEdge : Rd_entry_d one t T := same ▸ tree.order.refl one tree.last_root
      have impossible := tree.map_root zero t f one oldTerminal (Or.inr rfl) rootEdge endEdge
      exact (KP.mem_irrefl_d (ZF.modelsKP Z) one (impossible ▸ second.predecessor_mem)).elim
    · have selected := js_local_core_actual_comparison_selected_old_root_l Z tree
        maps steps limits sources literal empty second first exchange oα oneT
        oldTerminal rootRow rootModel rootTransitive (tipRow root) tipModel tipTransitive
        defW oτ ατ
      exact Or.inr ⟨oneT, selected⟩
    · rcases (second t).mp tOne with below | equalMembers
      · exact (empty t below).elim
      · exact Or.inl (Z.1.eq_of_same_members t zero equalMembers)
  · exact Or.inl ⟨root, js_local_core_actual_second_root_terminal_l Z tree maps
      steps limits sources literal second first exchange oα lastRootRow lastRoot
      low (lastTipRow root) lastTarget (root ▸ terminal)⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
