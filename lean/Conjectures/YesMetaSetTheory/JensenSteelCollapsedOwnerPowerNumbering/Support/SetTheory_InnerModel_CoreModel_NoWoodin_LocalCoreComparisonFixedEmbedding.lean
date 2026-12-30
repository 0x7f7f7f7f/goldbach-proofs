import Conjectures.YesMetaSetTheory.JensenSteelCollapsedOwnerPowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreComparisonFixedTrace

/-! # The actual terminal embedding on the M-side comparison branch

The old-root terminal copy is used only to read back the actual map on the
last-root branch.  Elementarity and fixation below the exchange cut then come
from the original comparison graph and its exchange-step bounds; neither an
elementary last-root map nor its fixation is an input.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Read back the actual last-root terminal map.  A drop on that branch would
also be a drop on the old-root terminal branch, forcing the last root to be
the empty old root. -/
theoremₛ js_local_core_terminal_map_readback_l
    {ω zero one β T Q G E A Degrees N L D t f₀ : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
    (terminal : It_map_d G zero t f₀) (onBranch : Rd_entry_d one t T) :
    ∃ f, It_map_d G one t f := by
  have zeroOne : M.mem zero one := second.predecessor_mem
  have rootEdge : Rd_entry_d zero one T :=
    tree.root_order zero one (Or.inr rfl) zeroOne
  apply maps.available one t onBranch
  intro r oneR rT different blocked
  have zeroR := tree.order.trans zero one r rootEdge oneR
  have ht := tree.order.bound r t rT
  have oR := tree.order.ordinal.mem ht.1
  rcases blocked with rOne | same | drop
  · rcases tree.order.forward one r oneR with eq | oneR'
    · exact different eq.symm
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) r (oR.transitive one oneR' r rOne)
  · exact different same
  · have rZero := tree.map_drop zero t f₀ r terminal drop zeroR rT
    rcases tree.order.forward one r oneR with eq | oneR'
    · have oneZero : one = zero := eq.trans rZero
      exact empty zero (oneZero ▸ second.predecessor_mem)
    · have oneZero : M.mem one zero := rZero ▸ oneR'
      exact KP.mem_irrefl_d (ZF.modelsKP Z) one
        ((tree.order.ordinal.mem tree.last_root).transitive zero zeroOne one oneZero)

/-- The concrete terminal-map producer for Jensen--Steel 6.1.  The map is read
from the actual last-root branch; the existing last-root comparison theorem
supplies elementarity, absence of drops, and pointwise fixation below `α`. -/
theoremₛ js_local_core_terminal_embedding_l
    {ω zero one β T Q G E A Degrees N L D α t f₀ c X R d Y S : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem one s → M.SuccessorOf s i →
      It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s β → M.mem one s → M.IsLimitOrdinal s →
      It_limit_d T Q G s)
    (sources : ∀ i d, Rd_entry_d i d Q → It_source_d Z ω d)
    (literal : ∀ i d, Rd_entry_d i d Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) d)
    (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (oα : M.IsOrdinal α) (terminal : It_map_d G zero t f₀)
    (lastRootRow : Rd_entry_d one c Q) (lastRoot : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (low : M.MemberSubset α X)
    (targetRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (onBranch : Rd_entry_d one t T) :
    ∃ f, It_map_d G one t f ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y f ∧
      (∀ i, Rd_entry_d one i T → Rd_entry_d i t T → i ≠ one → ¬ M.mem i D) ∧
      ∀ x, M.mem x α → Rd_entry_d x x f := by
  obtain_dep ⟨f, lastMap⟩ :=
    js_local_core_terminal_map_readback_l Z tree maps empty second terminal onBranch
  obtain_dep ⟨lastArrow, noDrop, lastFixed⟩ :=
    js_cover_comparison_last_root_embedding_l Z tree maps steps limits sources literal
      first second.predecessor_mem exchange oα rfl lastRootRow lastRoot low
      targetRow target lastMap
  exact ⟨f, lastMap, lastArrow, noDrop, lastFixed⟩

/-- A first consumer of the producer: any critical point of the produced
M-side terminal map is at least the exchange cut.  This is not the separate
W-side extender-length obligation. -/
theoremₛ js_local_core_terminal_embedding_critical_ge_l
    {ω zero one β T Q G E A Degrees N L D α t f₀ c X R d Y S : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem one s → M.SuccessorOf s i →
      It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s β → M.mem one s → M.IsLimitOrdinal s →
      It_limit_d T Q G s)
    (sources : ∀ i d, Rd_entry_d i d Q → It_source_d Z ω d)
    (literal : ∀ i d, Rd_entry_d i d Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) d)
    (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (oα : M.IsOrdinal α) (terminal : It_map_d G zero t f₀)
    (lastRootRow : Rd_entry_d one c Q) (lastRoot : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (low : M.MemberSubset α X)
    (targetRow : Rd_entry_d t d Q) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (onBranch : Rd_entry_d one t T)
    (critical : ∀ f, It_map_d G one t f →
      ∃ κ κImage, Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f κ κImage) :
    ∃ f κ κImage, It_map_d G one t f ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y f ∧
      (∀ x, M.mem x α → Rd_entry_d x x f) ∧
      Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f κ κImage ∧ (α = κ ∨ M.mem α κ) := by
  obtain_dep ⟨f, lastMap, lastArrow, _, lastFixed⟩ :=
    js_local_core_terminal_embedding_l Z tree maps steps limits sources literal
      empty second first exchange oα terminal lastRootRow lastRoot low
      targetRow target onBranch
  obtain_dep ⟨κ, κImage, crit⟩ := critical f lastMap
  refine ⟨f, κ, κImage, lastMap, lastArrow, lastFixed, crit, ?_⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oα crit.ordinal with eq | below | above
  · exact Or.inl eq
  · exact Or.inr below
  · exact (crit.moved (lastArrow.1.1.1.2 κ κ κImage (lastFixed κ above) crit.image)).elim

/-- Actual common-trace consumer.  Unlike
`js_local_core_last_root_fixed_common_trace_l`, the last-root terminal map is
not an input: it is read back from `onBranch` and the old-root terminal copy. -/
theoremₛ js_local_core_terminal_embedding_fixed_common_trace_l
    {ω ν h β Tree Models Maps Moves Payloads Degrees Exchanges Levels Drops t f₀
      c₀ W₀ R₀ c X R d Y S κ κImage cut i δ θ τ sourceAllowed targetAllowed C U V
      labels sourceDomain targetDomain finiteSpace sourceGraphFn targetGraphFn : M.Domain}
    (tree : Js_phalanx_tables_d Z ν β Tree Models Maps Moves Payloads Degrees
      Exchanges Levels Drops)
    (maps : Js_phalanx_actual_maps_d Z ω ν Tree Models Maps Drops)
    (steps : ∀ i s, M.mem s β → M.mem ν s → M.SuccessorOf s i →
      It_step_d Z ω Tree Models Maps Moves i s)
    (limits : ∀ s, M.mem s β → M.mem ν s → M.IsLimitOrdinal s →
      It_limit_d Tree Models Maps s)
    (sources : ∀ i d, Rd_entry_d i d Models → It_source_d Z ω d)
    (literal : ∀ i d, Rd_entry_d i d Models → It_mem_d (kp_pair_l (ZF.modelsKP Z)) d)
    (empty : ∀ x, ¬ M.mem x h) (second : M.SuccessorOf ν h)
    (first : Js_first_exchange_d Tree Moves Exchanges)
    (exchange : Rd_entry_d h cut Exchanges) (oCut : M.IsOrdinal cut)
    (afterRoots : M.mem ν t) (onBranch : Rd_entry_d ν t Tree)
    (terminal : It_map_d Maps h t f₀)
    (oldRootRow : Rd_entry_d h c₀ Models) (oldRoot : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₀ W₀ R₀)
    (tW₀ : M.TransitiveSet W₀)
    (terminalCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W₀ f₀ κ κImage)
    (lastRootRow : Rd_entry_d ν c Models) (lastRoot : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (tX : M.TransitiveSet X) (low : M.MemberSubset cut X)
    (targetRow : Rd_entry_d t d Models) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (tY : M.TransitiveSet Y)
    (ordinalMap : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) i δ θ)
    (agrees : ∀ f, It_map_d Maps ν t f → ∀ a b,
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b f)
    (δX : M.MemberSubset δ X) (θY : M.MemberSubset θ Y)
    (sourceSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) X δ τ sourceAllowed A)
    (targetSpec : ∀ A, M.mem A V ↔ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y θ τ targetAllowed A)
    (sourceFilter : FilterZF.IsFilter_d (ℳ := M) X U)
    (targetFilter : FilterZF.IsFilter_d (ℳ := M) Y V)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP Z)) δ τ sourceAllowed C)
    (continuous : ∀ a b, M.mem a C → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ a → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) x z i ∧ M.mem y z)
    (allowed : ∀ a b, M.mem a C → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i → M.mem b targetAllowed)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) sourceGraphFn sourceDomain X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) targetGraphFn targetDomain Y)
    (tuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X finiteSpace)
    (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) sourceDomain labels finiteSpace)
    (rows : ∀ f, It_map_d Maps ν t f →
      Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y labels sourceGraphFn targetGraphFn f) :
    ∃ f P Q P₀ Q₀,
      It_map_d Maps ν t f ∧
      Js_local_core_prefix_spec_d Z ω X labels sourceGraphFn U P ∧
      Js_local_core_prefix_spec_d Z ω Y labels targetGraphFn V Q ∧
      (∀ x, M.mem x P₀ ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X labels sourceGraphFn U x) ∧
      (∀ y, M.mem y Q₀ ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω Y labels targetGraphFn V y) ∧
      Ev_image_d (kp_pair_l (ZF.modelsKP Z)) f P₀ Q₀ ∧
      M.mem κ cut ∧
      (∀ x, M.mem x cut → M.PairMember (kp_pair_l (ZF.modelsKP Z)) x x f) ∧
      (∀ x, M.mem x cut → (M.mem x P ↔ M.mem x Q)) ∧
      (M.mem κ P ↔ M.mem κ Q) := by
  obtain_dep ⟨s, i₀, p, e₀, g, ℓ, F, K₀, b, V₀, U₀, y,
      start, criticalBelow, payload, critℓ, payloadSource, stageRow, stageModel,
      stageTransitive, ultra, firstCritical⟩ :=
    js_local_core_weasel_terminal_payload_at_l Z tree maps steps limits sources literal
      empty second first exchange oCut afterRoots terminal oldRootRow oldRoot tW₀
      targetRow target tY terminalCritical
  obtain_dep ⟨f, lastMap, lastArrow, _, lastFixed⟩ :=
    js_local_core_terminal_embedding_l Z tree maps steps limits sources literal
      empty second first exchange oCut terminal lastRootRow lastRoot low
      targetRow target onBranch
  have agreesMap : ∀ a b, M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b f :=
    agrees f lastMap
  have rowsMap : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y labels sourceGraphFn targetGraphFn f :=
    rows f lastMap
  obtain_dep ⟨P, sourcePrefix⟩ := js_local_core_prefix_representation_exists_l Z
    (ω := ω) (X := X) (T := labels) (K := sourceGraphFn) (U := U)
  obtain_dep ⟨Q, targetPrefix⟩ := js_local_core_prefix_representation_exists_l Z
    (ω := ω) (X := Y) (T := labels) (K := targetGraphFn) (U := V)
  obtain_dep ⟨P₀, defX, _⟩ := js_thick_def_exists_l (kp_pair_l (ZF.modelsKP Z)) Z
    (ω := ω) (T := labels) (U := U) sourceGraph
  obtain_dep ⟨Q₀, defY, _⟩ := js_thick_def_exists_l (kp_pair_l (ZF.modelsKP Z)) Z
    (ω := ω) (T := labels) (U := V) targetGraph
  have hω := maps.omega
  have refinements := js_thick_iteration_comparison_refinement_l Z hω tX tY
    lastRoot target ordinalMap lastArrow agreesMap δX θY sourceSpec targetSpec
    sourceFilter targetFilter strong continuous allowed
  have sourceSeeds : ∀ A, M.mem A U → M.MemberSubset A X := fun A hA =>
    ((sourceSpec A).mp hA).1
  have targetRefine : ∀ B, M.mem B V → ∃ A B', M.mem A U ∧
      M.MemberSubset B' B ∧ Ev_image_d (kp_pair_l (ZF.modelsKP Z)) f A B' := by
    intro B hB
    obtain_dep ⟨A, B', hA, sub, _, image⟩ := refinements.2 B hB
    exact ⟨A, B', hA, sub, image⟩
  have trace := js_local_core_prefix_fixed_trace_l Z hω tX oCut lastRoot target
    lastArrow lastFixed sourceSeeds targetRefine refinements.1 sourceGraph targetGraph
    tuples tableDomain rowsMap sourcePrefix targetPrefix
  have hullTrace := js_thick_def_iteration_image_l Z hω tX tY lastRoot target
    ordinalMap lastArrow agreesMap δX θY sourceSpec targetSpec sourceFilter targetFilter
    strong continuous allowed sourceGraph targetGraph tuples tableDomain rowsMap defX defY
  exact ⟨f, P, Q, P₀, Q₀, lastMap, sourcePrefix, targetPrefix, defX, defY, hullTrace,
    criticalBelow, lastFixed, trace, trace κ criticalBelow⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
