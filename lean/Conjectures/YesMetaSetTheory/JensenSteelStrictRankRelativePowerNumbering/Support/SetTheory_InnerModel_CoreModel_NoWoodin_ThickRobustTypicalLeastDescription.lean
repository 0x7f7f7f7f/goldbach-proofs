import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalCanonicalWitness

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

structure Js_robust_typical_ranked_description_data_d
    (ω source X R u C S T₀ D₀ K T term J : M.Domain)
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) : Type u where
  stage : M.Domain
  rankSets : M.Domain
  ranks : M.Domain
  rankSetOrdinal : ∀ A, M.mem A rankSets → M.IsOrdinal A
  rankDomain : M.Domain
  rankFn : Fn0_d rankDomain rankSets ranks
  stageRankDomain : M.mem stage rankDomain
  rankNonempty : ∀ A, M.mem A rankSets → ∃ rank, M.mem rank A
  d : M.Domain
  n : M.Domain
  P : M.Domain
  nω : M.mem n ω
  params : Fn0_d n P d
  paramsJ : ∀ i x, Rd_entry_d i x d → M.mem x J
  matrix : Js_gap_functional_term_matrix_d V ω source X R T₀ term d sourceModel
  input : M.Domain
  inputX : M.mem input X
  targets : M.Domain
  target : M.Domain
  targetEq : Js_robust_typical_relation_set V ω X T K term input d = target
  low : M.Domain
  lowEnum : M.Domain
  lowEnumFn : Fn0_d ω low lowEnum
  lowX : M.MemberSubset low X

theoremₛ js_robust_typical_least_rank_of_table_l
    {ω source X R u C S T₀ D₀ K T term J : M.Domain}
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (data : Js_robust_typical_ranked_description_data_d V
      ω source X R u C S T₀ D₀ K T term J sourceModel) :
    ∃ rankSet rank, Js_robust_typical_rank_choice_d data.stage rankSet data.ranks rank := by
  obtain_dep ⟨rankSet, hSet, hrow⟩ := data.rankFn.2.1 data.stage data.stageRankDomain
  have ordinal := data.rankSetOrdinal rankSet hSet
  obtain_dep ⟨rank, hrank, hminimal⟩ :=
    KP.mem_minimal_exists_d (ZF.modelsKP (ZFC.models_zf_l V)) (data.rankNonempty rankSet hSet)
  refine ⟨rankSet, rank, ⟨hrow, hrank, ?_⟩⟩
  intro other hother
  have hnot : ¬ M.mem other rank := hminimal other hother
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V))
      (ordinal.mem hrank) (ordinal.mem hother) with
    heq | hlt | hgt
  · exact Or.inl heq
  · exact Or.inr hlt
  · exact (hnot hgt).elim

structure Js_robust_typical_reflection_candidate_data_d
    (ω source X R u C S T₀ D₀ K T term J H B S₄ ν criticals b θν θξ : M.Domain)
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (stage : M.Domain) : Type u where
  reflectStage : M.Domain
  reflectSucc : M.SuccessorOf reflectStage stage
  reflectBelow : M.mem reflectStage ν
  hullRow : Rd_entry_d reflectStage J H
  gapRow : Rd_entry_d reflectStage b B
  hullMem : M.mem b J
  descξ : Js_robust_typical_ranked_description_data_d V
    ω source X R u C S T₀ D₀ K T term J sourceModel
  descν : Js_robust_typical_ranked_description_data_d V
    ω source X R u C S T₀ D₀ K T term J sourceModel
  descξStage : descξ.stage = stage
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
  positiveν : M.mem θν descν.target
  pattern : M.mem θν descν.target ↔ M.mem θξ descξ.target
  failure : ¬ M.mem θξ descν.target

def Js_robust_typical_reflection_stage_admissible_d
    (S₄ ν criticals stage : M.Domain) : Prop :=
  M.mem stage S₄ ∧ M.mem stage ν ∧
    ∃ critical, Rd_entry_d stage critical criticals ∧ M.mem critical ν

def Js_robust_typical_reflection_candidate_admissible_d
    (ω source X R u C S T₀ D₀ K T term J H B S₄ ν criticals b θν θξ : M.Domain)
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) (stage : M.Domain) : Prop :=
  Js_robust_typical_reflection_stage_admissible_d S₄ ν criticals stage ∧
    Nonempty (Js_robust_typical_reflection_candidate_data_d V
      ω source X R u C S T₀ D₀ K T term J H B S₄ ν criticals b θν θξ sourceModel stage)

theoremₛ js_robust_typical_least_reflection_candidate_l
    {ω source X R u C S T₀ D₀ K T term J H B S₄ ν criticals b θν θξ : M.Domain}
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (hν : M.IsOrdinal ν)
    (hS₄Ord : ∀ stage, M.mem stage S₄ → M.IsOrdinal stage)
    (candidateAt : ∀ stage,
      Js_robust_typical_reflection_stage_admissible_d S₄ ν criticals stage →
      Nonempty (Js_robust_typical_reflection_candidate_data_d V
        ω source X R u C S T₀ D₀ K T term J H B S₄ ν criticals b θν θξ sourceModel stage))
    (nonempty : ∃ stage,
      Js_robust_typical_reflection_stage_admissible_d S₄ ν criticals stage) :
    ∃ (stage critical : M.Domain)
      (candidate : Js_robust_typical_reflection_candidate_data_d V
        ω source X R u C S T₀ D₀ K T term J H B S₄ ν criticals b θν θξ sourceModel stage),
      Js_robust_typical_stage_choice_d S S₄ ν criticals stage critical candidate.reflectStage ∧
      ∀ η, Js_robust_typical_reflection_candidate_admissible_d V
        ω source X R u C S T₀ D₀ K T term J H B S₄ ν criticals b θν θξ sourceModel η →
        stage = η ∨ M.mem stage η := by
  obtainₛ allowed, readAllowed :=
    ⟪η ∈ ν | η ∈ S₄ ∧ ∃ c, rd_entry0_sat_l(η,c,criticals) ∧ c ∈ ν⟫ via (ZFC.models_zf_l V)
  have nonemptyAllowed : ∃ stage, M.mem stage allowed := by
    obtain ⟨stage, hstage⟩ := nonempty
    rcases hstage with ⟨hstageS₄, hstageν, critical, hcritical, hcriticalν⟩
    exact ⟨stage, (readAllowed stage).mpr
      ⟨hstageν, hstageS₄, critical, hcritical, hcriticalν⟩⟩
  obtain_dep ⟨stage, hstageAllowed, hstageMinimal⟩ :=
    KP.mem_minimal_exists_d (ZF.modelsKP (ZFC.models_zf_l V)) nonemptyAllowed
  rcases (readAllowed stage).mp hstageAllowed with
    ⟨hstageν, hstageS₄, critical, hcritical, hcriticalν⟩
  have hstageAdmissible : Js_robust_typical_reflection_stage_admissible_d S₄ ν criticals stage :=
    ⟨hstageS₄, hstageν, critical, hcritical, hcriticalν⟩
  let candidate := Classical.choice (candidateAt stage hstageAdmissible)
  have leastCritical : ∀ η c, M.mem η S₄ → Rd_entry_d η c criticals →
      M.mem c ν → stage = η ∨ M.mem stage η := by
    intro η c hηS₄ hηcritical hcν
    have hηOrd : M.IsOrdinal η := hS₄Ord η hηS₄
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) hηOrd hν with heq | hην | hνη
    · exact Or.inr (by simpa only [heq] using hstageν)
    · have hηAllowed : M.mem η allowed := (readAllowed η).mpr
        ⟨hην, hηS₄, c, hηcritical, hcν⟩
      have hnot : ¬ M.mem η stage := hstageMinimal η hηAllowed
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) (hν.mem hstageν) (hν.mem hην) with
        hsame | hstageη | hηstage
      · exact Or.inl hsame
      · exact Or.inr hstageη
      · exact (hnot hηstage).elim
    · exact Or.inr (hηOrd.transitive ν hνη stage hstageν)
  have least : ∀ η, Js_robust_typical_reflection_candidate_admissible_d V
      ω source X R u C S T₀ D₀ K T term J H B S₄ ν criticals b θν θξ sourceModel η →
      stage = η ∨ M.mem stage η := by
    intro η hη
    rcases hη with ⟨⟨hηS₄, _, c, hηcritical, hcν⟩, _⟩
    exact leastCritical η c hηS₄ hηcritical hcν
  let stageChoice : Js_robust_typical_stage_choice_d S S₄ ν criticals stage critical
      candidate.reflectStage := {
    stageMem := hstageS₄
    stageBelow := hstageν
    criticalRow := hcritical
    criticalBelow := hcriticalν
    least := leastCritical
    reflectSucc := candidate.reflectSucc
    reflectBelow := candidate.reflectBelow }
  exact ⟨stage, critical, candidate, stageChoice, least⟩

theoremₛ js_robust_typical_reflection_candidate_rows_l
    {ω source X R u C S T₀ D₀ K T term J H B S₄ ν criticals b θν θξ stage : M.Domain}
    {sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R}
    (candidate : Js_robust_typical_reflection_candidate_data_d V
      ω source X R u C S T₀ D₀ K T term J H B S₄ ν criticals b θν θξ sourceModel stage) :
    Rd_entry_d candidate.targetIndex candidate.descν.target candidate.descν.targets ∧
    Rd_entry_d candidate.targetIndex candidate.descξ.target candidate.descξ.targets ∧
    Rd_entry_d candidate.lowIndex θν candidate.descν.lowEnum ∧
    Rd_entry_d candidate.lowIndex θξ candidate.descξ.lowEnum := by
  exact ⟨candidate.targetRowν, candidate.targetRowξ, candidate.lowRowν, candidate.lowRowξ⟩

theoremₛ js_robust_typical_least_candidate_witness_l
    {ω source X R u C S T₀ D₀ K T term b J H B S₄ ν criticals θν θξ : M.Domain}
    (hω : M.IsOmega ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (termMem : M.mem term T)
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J)
    (hullSubset : M.MemberSubset J X)
    (hbX : M.MemberSubset b X)
    (hν : M.IsOrdinal ν)
    (hS₄Ord : ∀ stage, M.mem stage S₄ → M.IsOrdinal stage)
    (candidateAt : ∀ stage,
      Js_robust_typical_reflection_stage_admissible_d S₄ ν criticals stage →
      Nonempty (Js_robust_typical_reflection_candidate_data_d V
        ω source X R u C S T₀ D₀ K T term J H B S₄ ν criticals b θν θξ sourceModel.1 stage))
    (nonempty : ∃ stage,
      Js_robust_typical_reflection_stage_admissible_d S₄ ν criticals stage) :
    ∃ (stage critical reflectStage : M.Domain)
      (candidate : Js_robust_typical_reflection_candidate_data_d V
        ω source X R u C S T₀ D₀ K T term J H B S₄ ν criticals b θν θξ sourceModel.1 stage)
      (descξ descν : Js_robust_typical_canonical_description_d V
        ω source X R u C S T₀ D₀ K T term J sourceModel.1)
      (θ μ : M.Domain),
      Js_robust_typical_stage_choice_d S S₄ ν criticals stage critical reflectStage ∧
      (∀ η, Js_robust_typical_reflection_candidate_admissible_d V
        ω source X R u C S T₀ D₀ K T term J H B S₄ ν criticals b θν θξ sourceModel.1 η →
        stage = η ∨ M.mem stage η) ∧
      descξ.stage = stage ∧
      Js_robust_typical_rank_choice_d descξ.stage descξ.rankSet descξ.ranks descξ.rank ∧
      Js_robust_typical_rank_choice_d descν.stage descν.rankSet descν.ranks descν.rank ∧
      Rd_entry_d candidate.targetIndex candidate.descν.target candidate.descν.targets ∧
      Rd_entry_d candidate.targetIndex candidate.descξ.target candidate.descξ.targets ∧
      Rd_entry_d candidate.lowIndex θν candidate.descν.lowEnum ∧
      Rd_entry_d candidate.lowIndex θξ candidate.descξ.lowEnum ∧
      M.mem θ J ∧ M.mem μ J ∧
      Js_robust_disagreement_d V ω T K term descξ.d descν.d b θ μ := by
  obtain_dep ⟨stage, critical, candidate, stageChoice, least⟩ :=
    js_robust_typical_least_reflection_candidate_l V sourceModel.1 hν hS₄Ord
      candidateAt nonempty
  obtain_dep ⟨rankSetξ, rankξ, hrankξ⟩ :=
    js_robust_typical_least_rank_of_table_l V sourceModel.1 candidate.descξ
  obtain_dep ⟨rankSetν, rankν, hrankν⟩ :=
    js_robust_typical_least_rank_of_table_l V sourceModel.1 candidate.descν
  let descξ : Js_robust_typical_canonical_description_d V
      ω source X R u C S T₀ D₀ K T term J sourceModel.1 := {
    stage := candidate.descξ.stage
    rankSet := rankSetξ
    ranks := candidate.descξ.ranks
    rank := rankξ
    rankChoice := hrankξ
    d := candidate.descξ.d
    n := candidate.descξ.n
    P := candidate.descξ.P
    nω := candidate.descξ.nω
    params := candidate.descξ.params
    paramsJ := candidate.descξ.paramsJ
    matrix := candidate.descξ.matrix
    input := candidate.descξ.input
    inputX := candidate.descξ.inputX
    targets := candidate.descξ.targets
    target := candidate.descξ.target
    targetEq := candidate.descξ.targetEq
    low := candidate.descξ.low
    lowEnum := candidate.descξ.lowEnum
    lowEnumFn := candidate.descξ.lowEnumFn
    lowX := candidate.descξ.lowX }
  let descν : Js_robust_typical_canonical_description_d V
      ω source X R u C S T₀ D₀ K T term J sourceModel.1 := {
    stage := candidate.descν.stage
    rankSet := rankSetν
    ranks := candidate.descν.ranks
    rank := rankν
    rankChoice := hrankν
    d := candidate.descν.d
    n := candidate.descν.n
    P := candidate.descν.P
    nω := candidate.descν.nω
    params := candidate.descν.params
    paramsJ := candidate.descν.paramsJ
    matrix := candidate.descν.matrix
    input := candidate.descν.input
    inputX := candidate.descν.inputX
    targets := candidate.descν.targets
    target := candidate.descν.target
    targetEq := candidate.descν.targetEq
    low := candidate.descν.low
    lowEnum := candidate.descν.lowEnum
    lowEnumFn := candidate.descν.lowEnumFn
    lowX := candidate.descν.lowX }
  obtain_dep ⟨htargetν, htargetξ, hlowν, hlowξ⟩ :=
    js_robust_typical_reflection_candidate_rows_l V candidate
  obtain_dep ⟨θ, μ, hθJ, hμJ, hdis⟩ :=
    js_robust_typical_canonical_witness_reflect_l V
      hω sourceModel skolem termMem tv hullSubset hbX stageChoice
      candidate.hullRow candidate.gapRow candidate.hullMem descξ descν
      candidate.inputEq candidate.inputMem candidate.lowSubset
      candidate.targetIndexω htargetν htargetξ
      candidate.lowIndexω hlowν hlowξ
      candidate.positiveν candidate.pattern candidate.failure
  have hdescξStage : descξ.stage = stage := candidate.descξStage
  exact ⟨stage, critical, candidate.reflectStage, candidate, descξ, descν, θ, μ,
    stageChoice, least, hdescξStage, hrankξ, hrankν,
    htargetν, htargetξ, hlowν, hlowξ, hθJ, hμJ, hdis⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
