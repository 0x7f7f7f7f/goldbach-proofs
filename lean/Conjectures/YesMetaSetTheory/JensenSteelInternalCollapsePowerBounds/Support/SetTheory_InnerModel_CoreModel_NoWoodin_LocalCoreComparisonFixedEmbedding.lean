import Conjectures.YesMetaSetTheory.JensenSteelInternalCollapsePowerBounds.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreComparisonFixedTrace
import Conjectures.YesMetaSetTheory.JensenSteelPrefixAndLocalSourceBounds.LocalCoreDefinabilityOldRoot
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.LocalCoreOldRootTailThickRule


/-! # The actual terminal embedding on the M-side comparison branch

The terminal map is constructed on the actual selected second-root branch from
that branch's no-drop evidence.  Elementarity and fixation below the exchange
cut then come from the original comparison graph and its exchange-step bounds.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Construct the actual last-root terminal map from the selected branch and
its no-drop evidence.  Root blockers are excluded by the tree order; drop
blockers are excluded by the supplied branch-wide cleanliness evidence. -/
theoremₛ js_local_core_terminal_map_readback_l
    {ω one β T Q G E A Degrees N L D t : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (onBranch : Rd_entry_d one t T)
    (noDrop : ∀ i, Rd_entry_d one i T → Rd_entry_d i t T → i ≠ one → ¬ M.mem i D) :
    ∃ f, It_map_d G one t f := by
  apply maps.available one t onBranch
  intro r oneR rT different blocked
  have ht := tree.order.bound r t rT
  have oR := tree.order.ordinal.mem ht.1
  rcases blocked with rOne | same | drop
  · rcases tree.order.forward one r oneR with eq | oneR'
    · exact different eq.symm
    · exact KP.mem_irrefl_d (ZF.modelsKP Z) r (oR.transitive one oneR' r rOne)
  · exact different same
  · exact noDrop r oneR rT different drop

/-- The concrete terminal-map producer for Jensen--Steel 6.1.  The map is
constructed on the actual selected last-root branch; the existing last-root
comparison theorem supplies elementarity, absence of drops, and pointwise
fixation below `α`. -/
theoremₛ js_local_core_terminal_embedding_l
    {ω zero one β T Q G E A Degrees N L D α t c X R d Y S : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E A Degrees N L D)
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
    (onBranch : Rd_entry_d one t T)
    (noDrop : ∀ i, Rd_entry_d one i T → Rd_entry_d i t T → i ≠ one → ¬ M.mem i D) :
    ∃ f, It_map_d G one t f ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y f ∧
      (∀ i, Rd_entry_d one i T → Rd_entry_d i t T → i ≠ one → ¬ M.mem i D) ∧
      ∀ x, M.mem x α → Rd_entry_d x x f := by
  obtain_dep ⟨f, lastMap⟩ :=
    js_local_core_terminal_map_readback_l Z tree maps onBranch noDrop
  obtain_dep ⟨lastArrow, clean, lastFixed⟩ :=
    js_cover_comparison_last_root_embedding_l Z tree maps steps limits sources literal
      first second.predecessor_mem exchange oα rfl lastRootRow lastRoot low
      targetRow target lastMap
  exact ⟨f, lastMap, lastArrow, clean, lastFixed⟩

/-- A first consumer of the producer: any critical point of the produced
M-side terminal map is at least the exchange cut.  This is not the separate
W-side extender-length obligation. -/
theoremₛ js_local_core_terminal_embedding_critical_ge_l
    {ω zero one β T Q G E A Degrees N L D α t c X R d Y S : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E A Degrees N L D)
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
    (onBranch : Rd_entry_d one t T)
    (noDrop : ∀ i, Rd_entry_d one i T → Rd_entry_d i t T → i ≠ one → ¬ M.mem i D)
    (critical : ∀ f, It_map_d G one t f →
      ∃ κ κImage, Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f κ κImage) :
    ∃ f κ κImage, It_map_d G one t f ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y f ∧
      (∀ x, M.mem x α → Rd_entry_d x x f) ∧
      Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X f κ κImage ∧ (α = κ ∨ M.mem α κ) := by
  obtain_dep ⟨f, lastMap, lastArrow, _, lastFixed⟩ :=
    js_local_core_terminal_embedding_l Z tree maps steps limits sources literal
      second first exchange oα lastRootRow lastRoot low targetRow target
      onBranch noDrop
  obtain_dep ⟨κ, κImage, crit⟩ := critical f lastMap
  refine ⟨f, κ, κImage, lastMap, lastArrow, lastFixed, crit, ?_⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oα crit.ordinal with eq | below | above
  · exact Or.inl eq
  · exact Or.inr below
  · exact (crit.moved (lastArrow.1.1.1.2 κ κ κImage (lastFixed κ above) crit.image)).elim

/-- Transport the common thick trace along the actual selected branch.  The
trace agrees at every point below the exchange cut. -/
theoremₛ js_local_core_terminal_embedding_fixed_common_trace_l
    {ω ν h β Tree Models Maps Moves Payloads Degrees Exchanges Levels Drops t
      c X R d Y S cut i δ θ τ sourceAllowed targetAllowed C U V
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
    (second : M.SuccessorOf ν h)
    (first : Js_first_exchange_d Tree Moves Exchanges)
    (exchange : Rd_entry_d h cut Exchanges) (oCut : M.IsOrdinal cut)
    (onBranch : Rd_entry_d ν t Tree)
    (noDrop : ∀ i, Rd_entry_d ν i Tree → Rd_entry_d i t Tree → i ≠ ν → ¬ M.mem i Drops)
    (lastRootRow : Rd_entry_d ν c Models) (lastRoot : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (tX : M.TransitiveSet X) (low : M.MemberSubset cut X)
    (targetRow : Rd_entry_d t d Models) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (tY : M.TransitiveSet Y)
    (ordinalMap : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) i δ θ)
    (agrees : ∀ f, It_map_d Maps ν t f → ∀ a b,
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b f)
    (δX : M.MemberSubset δ X) (θY : M.MemberSubset θ Y)
    (sourceSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) X δ τ sourceAllowed A)
    (targetSpec : ∀ B, M.mem B V ↔ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y θ τ targetAllowed B)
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
      (∀ x, M.mem x cut → M.PairMember (kp_pair_l (ZF.modelsKP Z)) x x f) ∧
      ∀ x, M.mem x cut → (M.mem x P ↔ M.mem x Q) := by
  obtain_dep ⟨f, lastMap, lastArrow, _, lastFixed⟩ :=
    js_local_core_terminal_embedding_l Z tree maps steps limits sources literal
      second first exchange oCut lastRootRow lastRoot low targetRow target
      onBranch noDrop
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
    lastFixed, trace⟩

/-- The actual old-root comparison selects its first branch, both critical
points, tail fixation, and the stage model used by the reflection argument. -/
theoremₛ js_local_core_actual_comparison_selected_old_root_l
    {ω zero one β T Q G E A Degrees N L D α t f c W R d Y S τ allowed
      hullTable hullGraph : M.Domain}
    (tree : Js_phalanx_tables_d Z one β T Q G E A Degrees N L D)
    (maps : Js_phalanx_actual_maps_d Z ω one T Q G D)
    (steps : ∀ i s, M.mem s β → M.mem one s → M.SuccessorOf s i →
      It_step_d Z ω T Q G E i s)
    (limits : ∀ s, M.mem s β → M.mem one s → M.IsLimitOrdinal s →
      It_limit_d T Q G s)
    (sources : ∀ h v, Rd_entry_d h v Q → It_source_d Z ω v)
    (literal : ∀ h v, Rd_entry_d h v Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) v)
    (empty : ∀ x, ¬ M.mem x zero) (second : M.SuccessorOf one zero)
    (first : Js_first_exchange_d T E N) (exchange : Rd_entry_d zero α N)
    (oα : M.IsOrdinal α) (afterRoots : M.mem one t)
    (terminalMap : It_map_d G zero t f)
    (rootRow : Rd_entry_d zero c Q)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (rootTransitive : M.TransitiveSet W)
    (tipRow : Rd_entry_d t d Q)
    (tipModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (tipTransitive : M.TransitiveSet Y)
    (defW : ∀ ξ, M.mem ξ τ →
      Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω W hullTable hullGraph allowed ξ)
    (oτ : M.IsOrdinal τ) (ατ : α = τ ∨ M.mem α τ) :
    ∃ s i p e h κ ℓ F κImage image stageCode X P,
      Js_cover_branch_start_d one β T G E zero t s i p e h ∧
      It_payload_d p κ ℓ F ∧ M.mem κ α ∧ M.mem κ τ ∧
      Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω W hullTable hullGraph allowed κ ∧
      Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W e κ κImage ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f κ image ∧
      Rd_entry_d κ κ h ∧ (∀ x, M.mem x κ → Rd_entry_d x x h) ∧
      (¬ ∃ x, Rd_entry_d x κ f) ∧
      Rd_entry_d s stageCode Q ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P ∧ M.TransitiveSet X := by
  obtain_dep ⟨s, i, p, e, h, κ, ℓ, F, κImage, image, start, payload, below, κτ,
      defκ, firstCritical, terminalCritical, tailFixed, tailStays, notInRange⟩ :=
    js_local_core_weasel_definable_exchange_point_l Z tree maps steps limits sources
      literal empty second first exchange oα afterRoots terminalMap rootRow rootModel
      rootTransitive tipRow tipModel tipTransitive defW oτ ατ
  obtain_dep ⟨stageCode, stageRow⟩ := (tree.model_domain s).mp start.node
  obtain_dep ⟨X, P, stageModel, stageTransitive⟩ := literal s stageCode stageRow
  exact ⟨s, i, p, e, h, κ, ℓ, F, κImage, image, stageCode, X, P, start, payload,
    below, κτ, defκ, firstCritical, terminalCritical, tailFixed, tailStays,
    notInRange, stageRow, stageModel, stageTransitive⟩

/-- If the selected old-root payload had length below the exchange cut, the
canonical reflected tail graph would put its terminal critical point in the
terminal root range.  Thus the selected first payload has length at least the
exchange cut. -/
theoremₛ js_local_core_actual_comparison_first_length_ge_l
    {ω zero one β treeTable modelTable mapTable extenderTable auxiliary
      degreesTable exchangeTable lambdaTable collapseTable terminalNode f
      rootCode W R tipCode Y S s i p e h κ ℓ F κImage image stageCode X P
      seed targetSeed rootDefault rootCodes rootParams rootDomain rootRuleGraph
      tailDefault tailCodeSet tailTupleSpace hullTable hullDomain hullGraph
      sourceAllowed targetAllowed allowed α : M.Domain}
    (_tree : Js_phalanx_tables_d Z one β treeTable modelTable mapTable extenderTable
      auxiliary degreesTable exchangeTable lambdaTable collapseTable)
    (maps : Js_phalanx_actual_maps_d Z ω one treeTable modelTable mapTable collapseTable)
    (start : Js_cover_branch_start_d one β treeTable mapTable extenderTable zero
      terminalNode s i p e h)
    (terminalMap : It_map_d mapTable zero terminalNode f)
    (rootRow : Rd_entry_d zero rootCode modelTable)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) rootCode W R) (rootTransitive : M.TransitiveSet W)
    (tipRow : Rd_entry_d terminalNode tipCode modelTable)
    (tipModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) tipCode Y S) (tipTransitive : M.TransitiveSet Y)
    (stageRow : Rd_entry_d s stageCode modelTable)
    (stageModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) stageCode X P) (stageTransitive : M.TransitiveSet X)
    (_payload : It_payload_d p κ ℓ F) (_firstCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W e κ κImage)
    (terminalCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f κ image)
    (tailFixed : Rd_entry_d κ κ h)
    (rootSeedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) f seed targetSeed)
    (seedRoot : M.MemberSubset seed W)
    (rootRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω rootCode W rootDefault rootCodes rootParams
      hullTable rootDomain rootRuleGraph)
    (hωW : M.mem ω W)
    (rootPair : ∀ a b, M.mem a W → M.mem b W →
      ∃ code, M.mem code W ∧ Pair_d M code a b)
    (rootUnion : ∀ value, M.mem value W →
      ∃ code, M.mem code W ∧ M.IsUnionOf code value)
    (rootTailDefault : Rd_entry_d rootDefault tailDefault e)
    (tailRule : Ssk_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault tailCodeSet tailTupleSpace
      hullTable hullDomain hullGraph)
    (tailFunctional : ∀ {t a i s y z}, M.mem t hullTable → KPair_d M t a i →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s y →
      Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω stageCode X tailDefault a i s z → y = z)
    (hωX : M.mem ω X)
    (pair : ∀ a b, M.mem a X → M.mem b X →
      ∃ code, M.mem code X ∧ Pair_d M code a b)
    (union : ∀ value, M.mem value X →
      ∃ code, M.mem code X ∧ M.IsUnionOf code value)
    (seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) h seed targetSeed)
    (seedStage : M.MemberSubset seed X)
    (sourceSeedMem : M.mem seed sourceAllowed)
    (targetSeedMem : M.mem targetSeed targetAllowed)
    (oα : M.IsOrdinal α) (oℓ : M.IsOrdinal ℓ)
    (defκ : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω W hullTable hullGraph allowed κ)
    (stageDefOfRootDef : Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω W hullTable hullGraph allowed κ →
      M.mem ℓ α →
      Js_thick_def_member_d (kp_pair_l (ZF.modelsKP Z)) ω X hullTable hullGraph sourceAllowed κ) :
    α = ℓ ∨ M.mem α ℓ := by
  have notShort : ¬ M.mem ℓ α := by
    intro short
    exact js_local_core_weasel_old_root_tail_thick_rule_contradiction_l Z
      (auxiliary := auxiliary) (degreesTable := degreesTable)
      (exchangeTable := exchangeTable) (lambdaTable := lambdaTable)
      (ℓ := ℓ) (F := F) (κImage := κImage)
      maps start terminalMap rootRow rootModel rootTransitive tipRow tipModel
      tipTransitive stageRow stageModel stageTransitive terminalCritical tailFixed
      rootSeedImage seedRoot rootRule hωW rootPair rootUnion rootTailDefault tailRule
      tailFunctional hωX pair union seedImage seedStage
      (stageDefOfRootDef defκ short) sourceSeedMem targetSeedMem
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oα oℓ with same | below | above
  · exact Or.inl same
  · exact Or.inr below
  · exact (notShort above).elim

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
