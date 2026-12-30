import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalLeastDescription

/-! # Actual descriptions for the Lemma 4.31 typical-object step

The candidate stages are separated from the actual output tables using the
three membership tests for the paired disagreement. The least eligible
stage is then decoded using the corresponding term, tuple, output, and low
enumeration rows, before the existing matrix reflection is applied.
-/
namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- An actual description at a stage.  The output table is an `ω`-indexed table
of subsets of `X`; the parameter and low-enumeration tables retain their exact
finite and countable domains. -/
structure Js_robust_typical_actual_description_d
    (ω source X R u C S T₀ D₀ K T term J : M.Domain)
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) : Type u where
  stage : M.Domain
  d : M.Domain
  n : M.Domain
  P : M.Domain
  nω : M.mem n ω
  params : Fn0_d n P d
  paramsPoolJ : M.MemberSubset P J
  paramsJ : ∀ i x, Rd_entry_d i x d → M.mem x J
  matrix : Js_gap_functional_term_matrix_d V ω source X R T₀ term d sourceModel
  input : M.Domain
  inputX : M.mem input X
  targetPool : M.Domain
  targetPoolSpec : M.IsPowerSetOf targetPool X
  targets : M.Domain
  targetsFn : Fn0_d ω targetPool targets
  target : M.Domain
  targetMem : M.mem target targetPool
  targetEq : Js_robust_typical_relation_set V ω X T K term input d = target
  low : M.Domain
  lowEnum : M.Domain
  lowEnumFn : Fn0_d ω low lowEnum
  lowX : M.MemberSubset low X

/-- Bounded truth readback for the output row of an actual description. -/
theoremₛ js_robust_typical_actual_description_target_bounded_truth_l
    {ω source X R u C S T₀ D₀ K T term J θ : M.Domain}
    {sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R}
    (desc : Js_robust_typical_actual_description_d V
      ω source X R u C S T₀ D₀ K T term J sourceModel)
    (hθX : M.mem θ X) :
    M.mem θ desc.target ↔ Js_gap_term_value_d V ω T K term desc.input desc.d θ := by
  exact js_robust_typical_target_read_l V hθX desc.targetEq

/-- The exact paired candidate used at a selected stage.  `descξ` is the
description at the selected stage and `descν` is the description at the later
paired stage `ν`.  The term row, output rows, and low-enumeration rows are part
of the descriptor, not consequences of a rank label. -/
structure Js_robust_typical_actual_reflection_candidate_data_d
    (ω source X R u C S T₀ D₀ K T terms term J H B S₄ ν criticals b θν θξ : M.Domain)
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (stage : M.Domain) : Type u where
  termsFn : Fn0_d ω T terms
  termIndex : M.Domain
  termIndexω : M.mem termIndex ω
  termRow : Rd_entry_d termIndex term terms
  reflectStage : M.Domain
  reflectSucc : M.SuccessorOf reflectStage stage
  reflectBelow : M.mem reflectStage ν
  hullRow : Rd_entry_d reflectStage J H
  gapRow : Rd_entry_d reflectStage b B
  hullMem : M.mem b J
  descξ : Js_robust_typical_actual_description_d V
    ω source X R u C S T₀ D₀ K T term J sourceModel
  descν : Js_robust_typical_actual_description_d V
    ω source X R u C S T₀ D₀ K T term J sourceModel
  descξStage : descξ.stage = stage
  descνStage : descν.stage = ν
  inputEq : descν.input = descξ.input
  inputMem : M.mem descξ.input b
  lowSubset : M.MemberSubset descξ.low b
  targetIndex : M.Domain
  targetIndexω : M.mem targetIndex ω
  targetRowν : Rd_entry_d targetIndex descν.target descν.targets
  targetRowξ : Rd_entry_d targetIndex descξ.target descξ.targets
  lowIndex : M.Domain
  lowIndexω : M.mem lowIndex ω
  lowRowν : Rd_entry_d lowIndex θν descν.lowEnum
  lowRowξ : Rd_entry_d lowIndex θξ descξ.lowEnum

private set_predicate Js_robust_typical_actual_candidate_stage_d /
    js_robust_typical_actual_candidate_stage_m
    (S₄ ν criticals earlierOutputs laterOutputs θν θξ stage) in M using (ZFC.models_zf_l V).1 :=
  ⟪stage ∈ S₄ ∧
    (∃ critical ∈ ν, rd_entry0_sat_l(stage, critical, criticals)) ∧
    ∃ earlier later, rd_entry0_sat_l(stage, earlier, earlierOutputs) ∧
      rd_entry0_sat_l(stage, later, laterOutputs) ∧ θξ ∈ earlier ∧
      θν ∈ later ∧ ¬ θξ ∈ later⟫

/-- The decoding obligation concerns recorded pairs of output rows. The
    truth signs used to select the stage are checked by separation. -/
structure Js_robust_typical_actual_reflection_catalog_d
    (ω source X R u C S T₀ D₀ K T terms term J H B S₄ ν criticals b θν θξ
      earlierOutputs laterOutputs : M.Domain)
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) : Prop where
  decode : ∀ stage critical earlier later,
    M.mem stage S₄ → M.mem stage ν → M.mem critical ν →
    Rd_entry_d stage critical criticals →
    Rd_entry_d stage earlier earlierOutputs → Rd_entry_d stage later laterOutputs →
    ∃ candidate : Js_robust_typical_actual_reflection_candidate_data_d V
      ω source X R u C S T₀ D₀ K T terms term J H B S₄ ν criticals b θν θξ
      sourceModel stage,
      candidate.descξ.target = earlier ∧ candidate.descν.target = later
  nonempty : ∃ stage, M.mem stage ν ∧
    Js_robust_typical_actual_candidate_stage_d S₄ ν criticals earlierOutputs
      laterOutputs θν θξ stage
  pairedStageMem : M.mem ν S₄

theoremₛ js_robust_typical_least_actual_reflection_candidate_l
    {ω source X R u C S T₀ D₀ K T terms term J H B S₄ ν criticals b θν θξ
      earlierOutputs laterOutputs : M.Domain}
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (hν : M.IsOrdinal ν)
    (catalog : Js_robust_typical_actual_reflection_catalog_d V
      ω source X R u C S T₀ D₀ K T terms term J H B S₄ ν criticals b θν θξ
      earlierOutputs laterOutputs sourceModel) :
    ∃ (eligible stage critical : M.Domain)
      (candidate : Js_robust_typical_actual_reflection_candidate_data_d V
        ω source X R u C S T₀ D₀ K T terms term J H B S₄ ν criticals b θν θξ
        sourceModel stage),
      (∀ η, M.mem η eligible ↔ M.mem η ν ∧
        Js_robust_typical_actual_candidate_stage_d S₄ ν criticals earlierOutputs
          laterOutputs θν θξ η) ∧
      Js_robust_typical_stage_choice_d S eligible ν criticals stage critical
        candidate.reflectStage ∧
      M.mem θξ candidate.descξ.target ∧ M.mem θν candidate.descν.target ∧
      ¬ M.mem θξ candidate.descν.target := by
  obtainₛ eligible, readEligible :=
    ⟪η ∈ ν | Js_robust_typical_actual_candidate_stage_d
      (S₄,ν,criticals,earlierOutputs,laterOutputs,θν,θξ,η)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have nonempty : ∃ η, M.mem η eligible := by
    obtain_dep ⟨η, inside, admissible⟩ := catalog.nonempty
    exact ⟨η, (readEligible η).mpr ⟨inside, admissible⟩⟩
  have subset : M.MemberSubset eligible ν :=
    fun η hη => ((readEligible η).mp hη).1
  obtain_dep ⟨stage, member, least⟩ := hν.wellOrder.least eligible subset nonempty
  obtain_dep ⟨inside, stageS₄, ⟨critical, criticalν, criticalRow⟩,
    earlier, later, earlierRow, laterRow, positiveξ, positiveν, failure⟩ :=
    (readEligible stage).mp member
  obtain_dep ⟨candidate, earlierEq, laterEq⟩ :=
    catalog.decode stage critical earlier later stageS₄ inside criticalν criticalRow earlierRow laterRow
  have stageChoice : Js_robust_typical_stage_choice_d S eligible ν criticals stage critical
      candidate.reflectStage := by
    refine ⟨member, inside, criticalRow, criticalν, ?_, candidate.reflectSucc, candidate.reflectBelow⟩
    intro η _ hη _ _
    rcases least η hη with same | below
    · exact Or.inl ((ZFC.models_zf_l V).1.eq_of_same_members stage η same)
    · exact Or.inr below
  exact ⟨eligible, stage, critical, candidate, readEligible, stageChoice,
    earlierEq.symm ▸ positiveξ, laterEq.symm ▸ positiveν, laterEq.symm ▸ failure⟩

theoremₛ js_robust_typical_actual_reflection_candidate_rows_l
    {ω source X R u C S T₀ D₀ K T terms term J H B S₄ ν criticals b θν θξ stage : M.Domain}
    {sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R}
    (candidate : Js_robust_typical_actual_reflection_candidate_data_d V
      ω source X R u C S T₀ D₀ K T terms term J H B S₄ ν criticals b θν θξ
      sourceModel stage) :
    Rd_entry_d candidate.termIndex term terms ∧
    Rd_entry_d candidate.targetIndex candidate.descν.target candidate.descν.targets ∧
    Rd_entry_d candidate.targetIndex candidate.descξ.target candidate.descξ.targets ∧
    Rd_entry_d candidate.lowIndex θν candidate.descν.lowEnum ∧
    Rd_entry_d candidate.lowIndex θξ candidate.descξ.lowEnum := by
  exact ⟨candidate.termRow, candidate.targetRowν, candidate.targetRowξ,
    candidate.lowRowν, candidate.lowRowξ⟩

/-- The positive row at `ν` and the matching low-enumeration row at `ξ` decode
to an actual initial disagreement.  This is the bounded-truth step: target
membership is read back as `Js_gap_term_value_d`, not assumed from a rank. -/
theoremₛ js_robust_typical_actual_initial_disagreement_l
    {ω source X R u C S T₀ D₀ K T term J b lowIndex θν θξ : M.Domain}
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (descξ : Js_robust_typical_actual_description_d V
      ω source X R u C S T₀ D₀ K T term J sourceModel)
    (descν : Js_robust_typical_actual_description_d V
      ω source X R u C S T₀ D₀ K T term J sourceModel)
    (hinput : descν.input = descξ.input)
    (hinputB : M.mem descξ.input b)
    (hlowBξ : M.MemberSubset descξ.low b)
    (_hlowIndexω : M.mem lowIndex ω)
    (_hlowν : Rd_entry_d lowIndex θν descν.lowEnum)
    (hlowξ : Rd_entry_d lowIndex θξ descξ.lowEnum)
    (hposν : M.mem θν descν.target)
    (hpattern : M.mem θν descν.target ↔ M.mem θξ descξ.target)
    (hfail : ¬ M.mem θξ descν.target) :
    Js_robust_disagreement_d V ω T K term descξ.d descν.d b θξ descξ.input := by
  have hθξlow : M.mem θξ descξ.low :=
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) descξ.lowEnumFn).output_mem_of_pairMember hlowξ
  have hθξX : M.mem θξ X := descξ.lowX θξ hθξlow
  have hposξ : M.mem θξ descξ.target := hpattern.mp hposν
  have hvalueξ : Js_gap_term_value_d V ω T K term descξ.input descξ.d θξ :=
    (js_robust_typical_actual_description_target_bounded_truth_l V descξ hθξX).mp hposξ
  have hnotν : ¬ Js_gap_term_value_d V ω T K term descν.input descν.d θξ := by
    intro hValue
    exact hfail ((js_robust_typical_actual_description_target_bounded_truth_l V descν hθξX).mpr hValue)
  have hnot₁ : ¬ Js_gap_term_value_d V ω T K term descξ.input descν.d θξ := by
    simpa only [hinput] using hnotν
  exact ⟨hlowBξ θξ hθξlow, hinputB, hvalueξ, hnot₁⟩

/-- Actual consumer of the least-candidate producer.  The selected term,
parameter, output, and low-enumeration rows are passed to the existing matrix
reflection theorem.  The paired catalog and all source/Tarski–Vaught data remain
explicit hypotheses. -/
theoremₛ js_robust_typical_least_actual_candidate_witness_l
    {ω source X R u C S T₀ D₀ K T terms term b J H B S₄ ν criticals θν θξ
      earlierOutputs laterOutputs : M.Domain}
    (hω : M.IsOmega ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J)
    (hullSubset : M.MemberSubset J X)
    (hbX : M.MemberSubset b X)
    (hν : M.IsOrdinal ν)
    (catalog : Js_robust_typical_actual_reflection_catalog_d V
      ω source X R u C S T₀ D₀ K T terms term J H B S₄ ν criticals b θν θξ
      earlierOutputs laterOutputs sourceModel.1) :
    ∃ (eligible stage critical reflectStage : M.Domain)
      (candidate : Js_robust_typical_actual_reflection_candidate_data_d V
        ω source X R u C S T₀ D₀ K T terms term J H B S₄ ν criticals b θν θξ
        sourceModel.1 stage)
      (θ μ : M.Domain),
      Js_robust_typical_stage_choice_d S eligible ν criticals stage critical reflectStage ∧
      (∀ η, M.mem η eligible ↔ M.mem η ν ∧
        Js_robust_typical_actual_candidate_stage_d S₄ ν criticals earlierOutputs
          laterOutputs θν θξ η) ∧
      M.mem ν S₄ ∧
      candidate.descξ.stage = stage ∧ candidate.descν.stage = ν ∧
      Rd_entry_d candidate.termIndex term terms ∧
      Rd_entry_d candidate.targetIndex candidate.descν.target candidate.descν.targets ∧
      Rd_entry_d candidate.targetIndex candidate.descξ.target candidate.descξ.targets ∧
      Rd_entry_d candidate.lowIndex θν candidate.descν.lowEnum ∧
      Rd_entry_d candidate.lowIndex θξ candidate.descξ.lowEnum ∧
      M.mem θ J ∧ M.mem μ J ∧
      Js_robust_disagreement_d V ω T K term candidate.descξ.d candidate.descν.d b θ μ := by
  obtain_dep ⟨eligible, stage, critical, candidate, readEligible, stageChoice,
      positiveξ, positiveν, failure⟩ :=
    js_robust_typical_least_actual_reflection_candidate_l V sourceModel.1 hν catalog
  obtain_dep ⟨hterm, htargetν, htargetξ, hlowν, hlowξ⟩ :=
    js_robust_typical_actual_reflection_candidate_rows_l V candidate
  have termMem : M.mem term T :=
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) candidate.termsFn).output_mem_of_pairMember hterm
  have hdis₀ : Js_robust_disagreement_d V ω T K term candidate.descξ.d
      candidate.descν.d b θξ candidate.descξ.input :=
    js_robust_typical_actual_initial_disagreement_l V sourceModel.1
      candidate.descξ candidate.descν candidate.inputEq candidate.inputMem
      candidate.lowSubset candidate.lowIndexω hlowν hlowξ positiveν
      ⟨fun _ => positiveξ, fun _ => positiveν⟩ failure
  have params₁J : ∀ j, M.mem (candidate.descν.matrix.q j) J :=
    fun j => candidate.descν.paramsJ _ _ (candidate.descν.matrix.paramRow j)
  obtain_dep ⟨θ, μ, hθJ, hμJ, hdis⟩ :=
    js_robust_typical_disagreement_reflect_from_matrices_l V
      (d₀ := candidate.descξ.d) (d₁ := candidate.descν.d) (b := b) (J := J)
      hω sourceModel skolem candidate.descξ.matrix candidate.descν.matrix termMem tv
      hullSubset hbX candidate.descξ.nω candidate.descξ.params
      candidate.descξ.paramsJ params₁J candidate.hullMem candidate.descξ.inputX hdis₀
  exact ⟨eligible, stage, critical, candidate.reflectStage, candidate, θ, μ,
    stageChoice, readEligible, catalog.pairedStageMem, candidate.descξStage, candidate.descνStage,
    hterm, htargetν, htargetξ, hlowν, hlowξ, hθJ, hμJ, hdis⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
