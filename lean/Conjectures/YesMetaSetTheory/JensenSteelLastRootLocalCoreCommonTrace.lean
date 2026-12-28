import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreFixedComparisonTrace.LocalCoreDifferentParameterTrace
import Conjectures.YesMetaSetTheory.JensenSteelWeaselLocalDefinabilityPrefix.LocalCorePrefixRepresentation
import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreCommonFixedPointHull.LocalCoreComparisonHull
import Conjectures.YesMetaSetTheory.JensenSteelLastRootLocalCoreCommonTrace.LocalCoreComparisonFixedTrace

theorem Conjectures.YesMetaSetTheory.JensenSteelLastRootLocalCoreCommonTrace :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω ν h β Tree Models Maps Moves Payloads Degrees Exchanges Levels Drops t f₀ f
      c₀ W₀ R₀ c X R d Y S κ κImage cut i δ θ τ sourceAllowed targetAllowed C U V
      labels sourceDomain targetDomain finiteSpace sourceGraphFn targetGraphFn : M.Domain}
    (tree : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z ν β Tree Models Maps Moves Payloads Degrees
      Exchanges Levels Drops)
    (maps : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z ω ν Tree Models Maps Drops)
    (steps : ∀ i s, M.mem s β → M.mem ν s → M.SuccessorOf s i →
      YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z ω Tree Models Maps Moves i s)
    (limits : ∀ s, M.mem s β → M.mem ν s → M.IsLimitOrdinal s →
      YesMetaZFC.SetTheory.LargeCardinal.It_limit_d Tree Models Maps s)
    (sources : ∀ i d, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i d Models → YesMetaZFC.SetTheory.LargeCardinal.It_source_d Z ω d)
    (literal : ∀ i d, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i d Models → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I d)
    (empty : ∀ x, ¬ M.mem x h) (second : M.SuccessorOf ν h)
    (first : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_first_exchange_d Tree Moves Exchanges)
    (exchange : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d h cut Exchanges) (oCut : M.IsOrdinal cut)
    (afterRoots : M.mem ν t)
    (terminal : YesMetaZFC.SetTheory.LargeCardinal.It_map_d Maps h t f₀)
    (oldRootRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d h c₀ Models) (oldRoot : YesMetaZFC.SetTheory.Internal.Smem_d I c₀ W₀ R₀)
    (tW₀ : M.TransitiveSet W₀)
    (terminalCritical : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I W₀ f₀ κ κImage)
    (lastRootRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ν c Models) (lastRoot : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (tX : M.TransitiveSet X) (low : M.MemberSubset cut X)
    (targetRow : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d t d Models) (target : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
    (tY : M.TransitiveSet Y)
    (lastMap : YesMetaZFC.SetTheory.LargeCardinal.It_map_d Maps ν t f)
    (ordinalMap : M.IsCofinalOrdinalSequence I i δ θ)
    (agrees : ∀ a b, M.PairMember I a b i → M.PairMember I a b f)
    (δX : M.MemberSubset δ X) (θY : M.MemberSubset θ Y)
    (sourceSpec : ∀ A, M.mem A U ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I X δ τ sourceAllowed A)
    (targetSpec : ∀ A, M.mem A V ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I Y θ τ targetAllowed A)
    (sourceFilter : YesMetaZFC.SetTheory.FilterZF.IsFilter_d (ℳ := M) X U)
    (targetFilter : YesMetaZFC.SetTheory.FilterZF.IsFilter_d (ℳ := M) Y V)
    (strong : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_strong_thick_d I δ τ sourceAllowed C)
    (continuous : ∀ a b, M.mem a C → M.IsCofinality I τ a → M.PairMember I a b i →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember I x z i ∧ M.mem y z)
    (allowed : ∀ a b, M.mem a C → M.PairMember I a b i → M.mem b targetAllowed)
    (sourceGraph : M.IsSetFunctionFromTo I sourceGraphFn sourceDomain X)
    (targetGraph : M.IsSetFunctionFromTo I targetGraphFn targetDomain Y)
    (tuples : YesMetaZFC.SetTheory.Fseq_space_d I ω X finiteSpace)
    (tableDomain : M.IsCartesianProduct I sourceDomain labels finiteSpace)
    (rows : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_hull_rows_d I ω X Y labels sourceGraphFn targetGraphFn f),
    ∃ P Q P₀ Q₀,
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_local_core_prefix_spec_d Z ω X labels sourceGraphFn U P ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_local_core_prefix_spec_d Z ω Y labels targetGraphFn V Q ∧
      (∀ x, M.mem x P₀ ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_def_member_d I ω X labels sourceGraphFn U x) ∧
      (∀ y, M.mem y Q₀ ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_def_member_d I ω Y labels targetGraphFn V y) ∧
      YesMetaZFC.SetTheory.Ev_image_d I f P₀ Q₀ ∧
      M.mem κ cut ∧
      (∀ x, M.mem x cut → M.PairMember I x x f) ∧
      (∀ x, M.mem x cut → (M.mem x P ↔ M.mem x Q)) ∧
      (M.mem κ P ↔ M.mem κ Q) := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_local_core_last_root_fixed_common_trace_l
