import Conjectures.YesMetaSetTheory.JensenSteelCollapsedOwnerPowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreDifferentParameterTrace
import Conjectures.YesMetaSetTheory.JensenSteelCollapsedOwnerPowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverComparisonLastRoot
import Conjectures.YesMetaSetTheory.JensenSteelPrefixAndLocalSourceBounds.ThickDefComparison

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_thick_iteration_comparison_refinement_l
    {ω c d R S i e X Y δ θ τ sourceAllowed targetAllowed C U V : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (ordinalMap : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) i δ θ)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (agrees : ∀ a b, M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b e)
    (δX : M.MemberSubset δ X) (θY : M.MemberSubset θ Y)
    (sourceSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) X δ τ sourceAllowed A)
    (targetSpec : ∀ A, M.mem A V ↔ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y θ τ targetAllowed A)
    (sourceFilter : FilterZF.IsFilter_d (ℳ := M) X U)
    (targetFilter : FilterZF.IsFilter_d (ℳ := M) Y V)
    (strong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP Z)) δ τ sourceAllowed C)
    (continuous : ∀ a b, M.mem a C → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ a → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) x z i ∧ M.mem y z)
    (allowed : ∀ a b, M.mem a C → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i → M.mem b targetAllowed) :
    (∀ A, M.mem A U → ∃ A' B, M.mem A' U ∧ M.MemberSubset A' A ∧
      M.mem B V ∧ Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A' B) ∧
    (∀ B, M.mem B V → ∃ A B', M.mem A U ∧ M.MemberSubset B' B ∧
      M.mem B' V ∧ Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A B') := by
  refine ⟨?_, ?_⟩
  · intro A hA
    exact js_thick_iteration_seed_image_l Z ordinalMap arrow.1.1 agrees δX θY
      sourceSpec targetSpec sourceFilter strong continuous allowed hA
  · intro B hB
    obtain_dep ⟨A, D, hA, DB, AD⟩ := js_thick_iteration_seed_pull_l Z hω tX tY
      source target ordinalMap arrow agrees δX θY sourceSpec targetSpec targetFilter
      strong continuous allowed hB
    obtain_dep ⟨A', B', hA', A'A, hB', A'B'⟩ :=
      js_thick_iteration_seed_image_l Z ordinalMap arrow.1.1 agrees δX θY
        sourceSpec targetSpec sourceFilter strong continuous allowed hA
    refine ⟨A', B', hA', ?_, hB', A'B'⟩
    intro b hb
    obtain_dep ⟨a, ha, ab⟩ := (A'B' b).mp hb
    exact DB b ((AD b).mpr ⟨a, A'A a ha, ab⟩)

theoremₛ js_local_core_last_root_fixed_common_trace_l
    {ω ν h β Tree Models Maps Moves Payloads Degrees Exchanges Levels Drops t f₀ f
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
    (afterRoots : M.mem ν t)
    (terminal : It_map_d Maps h t f₀)
    (oldRootRow : Rd_entry_d h c₀ Models) (oldRoot : Smem_d (kp_pair_l (ZF.modelsKP Z)) c₀ W₀ R₀)
    (tW₀ : M.TransitiveSet W₀)
    (terminalCritical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W₀ f₀ κ κImage)
    (lastRootRow : Rd_entry_d ν c Models) (lastRoot : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (tX : M.TransitiveSet X) (low : M.MemberSubset cut X)
    (targetRow : Rd_entry_d t d Models) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (tY : M.TransitiveSet Y)
    (lastMap : It_map_d Maps ν t f)
    (ordinalMap : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) i δ θ)
    (agrees : ∀ a b, M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b f)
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
    (rows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y labels sourceGraphFn targetGraphFn f) :
    ∃ P Q P₀ Q₀,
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
  obtain_dep ⟨lastArrow, _, lastFixed⟩ :=
    js_cover_comparison_last_root_embedding_l Z tree maps steps limits sources literal
      first second.predecessor_mem exchange oCut rfl lastRootRow lastRoot low
      targetRow target lastMap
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
    lastRoot target ordinalMap lastArrow agrees δX θY sourceSpec targetSpec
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
    tuples tableDomain rows sourcePrefix targetPrefix
  have hullTrace := js_thick_def_iteration_image_l Z hω tX tY lastRoot target
    ordinalMap lastArrow agrees δX θY sourceSpec targetSpec sourceFilter targetFilter
    strong continuous allowed sourceGraph targetGraph tuples tableDomain rows defX defY
  exact ⟨P, Q, P₀, Q₀, sourcePrefix, targetPrefix, defX, defY, hullTrace,
    criticalBelow, lastFixed, trace, trace κ criticalBelow⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
