import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalPairedOutputCatalog
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalDisagreementQuerySchema


/-!
# Canonical Skolem output for the Lemma 4.31 typical-object step

This module connects the concrete evaluations `σξ(Xξ)` and `σν(Xν)` to the
actual-description selector.  The two descriptions are reconstructed in one
source model and one hull.  Their finite parameter graphs are distinct, and
the retreat of both graphs into `Γξ+1` is derived from nesting of the actual
thick parameter carriers rather than assumed as an unrelated membership fact.

The final theorem turns a failed typical-object equality into an initial
disagreement and passes it to the existing two-matrix Tarski–Vaught reflection
consumer.  Stationary production of the canonical data is deliberately left
as a paper obligation.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- Raw data for one actual description whose target is a concrete Skolem
evaluation.  `sigmaArgument` is the paper's `Xₙ`; `sigmaMap` is the collapsing
map at that stage.  The target equality is the actual evaluation datum, while
bounded truth is proved from the existing actual-description readback. -/
structure Js_robust_typical_canonical_description_data_d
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
  alpha : M.Domain
  alphaOrdinal : M.IsOrdinal alpha
  inputAlpha : input = alpha
  targetPool : M.Domain
  targetPoolSpec : M.IsPowerSetOf targetPool X
  targets : M.Domain
  targetsFn : Fn0_d ω targetPool targets
  sigmaMap : M.Domain → M.Domain
  sigmaArgument : M.Domain
  sigmaImage : M.Domain
  sigmaImageEq : sigmaImage = sigmaMap sigmaArgument
  sigmaImageMem : M.mem sigmaImage targetPool
  targetSigma : Js_robust_typical_relation_set V ω X T K term input d = sigmaImage
  low : M.Domain
  lowEnum : M.Domain
  lowEnumFn : Fn0_d ω low lowEnum
  lowX : M.MemberSubset low X
  parameterCarrier : M.Domain
  parameterCarrierMem : M.mem d parameterCarrier

/-- Reconstruct an actual description from the concrete Skolem output data.
The constructor is transparent so every output, parameter, and low-enumeration
row remains definitionally available to the selector. -/
noncomputable def js_robust_typical_canonical_description_actual
    {ω source X R u C S T₀ D₀ K T term J : M.Domain}
    {sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R}
    (data : Js_robust_typical_canonical_description_data_d V
      ω source X R u C S T₀ D₀ K T term J sourceModel) :
    Js_robust_typical_actual_description_d V
      ω source X R u C S T₀ D₀ K T term J sourceModel where
  stage := data.stage
  d := data.d
  n := data.n
  P := data.P
  nω := data.nω
  params := data.params
  paramsPoolJ := data.paramsPoolJ
  paramsJ := data.paramsJ
  matrix := data.matrix
  input := data.input
  inputX := data.inputX
  targetPool := data.targetPool
  targetPoolSpec := data.targetPoolSpec
  targets := data.targets
  targetsFn := data.targetsFn
  target := data.sigmaImage
  targetMem := data.sigmaImageMem
  targetEq := data.targetSigma
  low := data.low
  lowEnum := data.lowEnum
  lowEnumFn := data.lowEnumFn
  lowX := data.lowX

/-- Bounded truth for the reconstructed concrete Skolem output.  This is the
existing actual-description readback, with the common ordinal parameter
`alpha` substituted for the recorded input. -/
theoremₛ js_robust_typical_canonical_description_eval_l
    {ω source X R u C S T₀ D₀ K T term J θ : M.Domain}
    {sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R}
    (data : Js_robust_typical_canonical_description_data_d V
      ω source X R u C S T₀ D₀ K T term J sourceModel)
    (hθX : M.mem θ X) :
    M.mem θ (js_robust_typical_canonical_description_actual V data).target ↔
      Js_gap_term_value_d V ω T K term data.alpha data.d θ := by
  have hread := js_robust_typical_actual_description_target_bounded_truth_l V
    (js_robust_typical_canonical_description_actual V data) hθX
  change M.mem θ data.sigmaImage ↔
    Js_gap_term_value_d V ω T K term data.input data.d θ at hread
  change M.mem θ data.sigmaImage ↔ Js_gap_term_value_d V ω T K term data.alpha data.d θ
  simpa only [data.inputAlpha] using hread

/-- The actual thick carriers used for the finite parameter graphs.  The later
carrier is nested in the earlier carrier, and the earlier carrier is an element
of the transitive `Γ`.  This is the only nesting fact used for the retreat. -/
structure Js_robust_typical_canonical_output_retreat_d
    (Γ carrierξ carrierν dξ dν : M.Domain) : Prop where
  gammaTransitive : M.TransitiveSet Γ
  carrierξMem : M.mem carrierξ Γ
  carrierNested : M.MemberSubset carrierν carrierξ
  tupleξMem : M.mem dξ carrierξ
  tupleνMem : M.mem dν carrierν

/-- Both finite parameter graphs retreat into the earlier `Γ`.  The later
retreat uses nesting of the actual thick carriers and transitivity of `Γ`. -/
theoremₛ js_robust_typical_canonical_output_retreat_l
    {Γ carrierξ carrierν dξ dν : M.Domain}
    (retreat : Js_robust_typical_canonical_output_retreat_d
      Γ carrierξ carrierν dξ dν) :
    M.mem dξ Γ ∧ M.mem dν Γ := by
  exact ⟨retreat.gammaTransitive carrierξ retreat.carrierξMem dξ retreat.tupleξMem,
    retreat.gammaTransitive carrierξ retreat.carrierξMem dν
      (retreat.carrierNested dν retreat.tupleνMem)⟩

/-- A paired canonical output at the two stages selected from `S₄`.  The paper
condition `σξ(ξ) < ν` is recorded explicitly.  The common ordinal parameter is
`alpha`; the consumer derives distinctness of the finite parameter graphs from
the failed typical-object equality. -/
structure Js_robust_typical_canonical_output_pair_d
    (ω source X R u C S T₀ D₀ K T term J Γ S₄ ν : M.Domain)
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) : Type u where
  earlier : Js_robust_typical_canonical_description_data_d V
    ω source X R u C S T₀ D₀ K T term J sourceModel
  later : Js_robust_typical_canonical_description_data_d V
    ω source X R u C S T₀ D₀ K T term J sourceModel
  earlierS₄ : M.mem earlier.stage S₄
  laterS₄ : M.mem later.stage S₄
  earlierBelow : M.mem earlier.stage ν
  laterStage : later.stage = ν
  sigmaStageBelow : M.mem (earlier.sigmaMap earlier.stage) ν
  sameAlpha : earlier.alpha = later.alpha
  retreat : Js_robust_typical_canonical_output_retreat_d
    Γ earlier.parameterCarrier later.parameterCarrier earlier.d later.d

/-- Producer for the Round 92 `candidateAt` callback.  Given the aligned term,
output, and low-enumeration rows, it reconstructs both actual descriptions in
the same source and hull and returns the exact candidate data consumed by the
paired-output selector.  It also exposes the common input and the proved
retreat of both finite parameter graphs into `Γ`. -/
theoremₛ js_robust_typical_canonical_output_candidate_l
    {ω source X R u C S T₀ D₀ K T terms term J H B S₄ ν criticals b Γ θν θξ : M.Domain}
    {sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R}
    (pair : Js_robust_typical_canonical_output_pair_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel)
    (termsFn : Fn0_d ω T terms)
    (termIndex : M.Domain) (termIndexω : M.mem termIndex ω)
    (termRow : Rd_entry_d termIndex term terms)
    (reflectStage : M.Domain)
    (reflectSucc : M.SuccessorOf reflectStage pair.earlier.stage)
    (reflectBelow : M.mem reflectStage ν)
    (hullRow : Rd_entry_d reflectStage J H)
    (gapRow : Rd_entry_d reflectStage b B)
    (hullMem : M.mem b J)
    (inputMem : M.mem pair.earlier.input b)
    (lowSubset : M.MemberSubset pair.earlier.low b)
    (targetIndex : M.Domain) (targetIndexω : M.mem targetIndex ω)
    (targetRowν : Rd_entry_d targetIndex pair.later.sigmaImage pair.later.targets)
    (targetRowξ : Rd_entry_d targetIndex pair.earlier.sigmaImage pair.earlier.targets)
    (lowIndex : M.Domain) (lowIndexω : M.mem lowIndex ω)
    (lowRowν : Rd_entry_d lowIndex θν pair.later.lowEnum)
    (lowRowξ : Rd_entry_d lowIndex θξ pair.earlier.lowEnum) :
    ∃ candidate : Js_robust_typical_actual_reflection_candidate_data_d V
        ω source X R u C S T₀ D₀ K T terms term J H B S₄ ν criticals b θν θξ
        sourceModel pair.earlier.stage,
      candidate.descξ.target = pair.earlier.sigmaMap pair.earlier.sigmaArgument ∧
      candidate.descν.target = pair.later.sigmaMap pair.later.sigmaArgument ∧
      candidate.descξ.input = pair.earlier.alpha ∧
      candidate.descν.input = pair.later.alpha ∧
      M.mem candidate.descξ.d Γ ∧ M.mem candidate.descν.d Γ := by
  let descξ := js_robust_typical_canonical_description_actual V pair.earlier
  let descν := js_robust_typical_canonical_description_actual V pair.later
  have hstageξ : descξ.stage = pair.earlier.stage := rfl
  have hstageν : descν.stage = pair.later.stage := rfl
  have hdξ : descξ.d = pair.earlier.d := rfl
  have hdν : descν.d = pair.later.d := rfl
  have hinputξ : descξ.input = pair.earlier.alpha := pair.earlier.inputAlpha
  have hinputν : descν.input = pair.later.alpha := pair.later.inputAlpha
  have htargetξ : descξ.target = pair.earlier.sigmaImage := rfl
  have htargetν : descν.target = pair.later.sigmaImage := rfl
  have hinputEq : descν.input = descξ.input := by
    rw [hinputν, hinputξ, pair.sameAlpha]
  have htargetξMap : descξ.target = pair.earlier.sigmaMap pair.earlier.sigmaArgument :=
    htargetξ.trans pair.earlier.sigmaImageEq
  have htargetνMap : descν.target = pair.later.sigmaMap pair.later.sigmaArgument :=
    htargetν.trans pair.later.sigmaImageEq
  have hretreat := js_robust_typical_canonical_output_retreat_l pair.retreat
  refine ⟨{
    termsFn := termsFn
    termIndex := termIndex
    termIndexω := termIndexω
    termRow := termRow
    reflectStage := reflectStage
    reflectSucc := reflectSucc
    reflectBelow := reflectBelow
    hullRow := hullRow
    gapRow := gapRow
    hullMem := hullMem
    descξ := descξ
    descν := descν
    descξStage := hstageξ
    descνStage := hstageν.trans pair.laterStage
    inputEq := hinputEq
    inputMem := inputMem
    lowSubset := lowSubset
    targetIndex := targetIndex
    targetIndexω := targetIndexω
    targetRowν := by rw [htargetν]; exact targetRowν
    targetRowξ := by rw [htargetξ]; exact targetRowξ
    lowIndex := lowIndex
    lowIndexω := lowIndexω
    lowRowν := lowRowν
    lowRowξ := lowRowξ }, htargetξMap, htargetνMap, hinputξ, hinputν, ?_, ?_⟩
  · change M.mem pair.earlier.d Γ
    exact hretreat.1
  · change M.mem pair.later.d Γ
    exact hretreat.2

/-- Actual proof consumer for the canonical output producer.  A failed
typical-object equality at the concrete `σξ(Xξ)` and `σν(Xν)` first forces the
two finite parameter graphs to be distinct and gives the initial disagreement.
The existing matrix reflection then returns a disagreement whose two witnesses
lie in the same hull `J`. -/
theoremₛ js_robust_typical_canonical_output_reflected_disagreement_l
    {ω source X R u C S T₀ D₀ K T term J Γ S₄ ν b θν θξ lowIndex : M.Domain}
    (hω : M.IsOmega ω)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (pair : Js_robust_typical_canonical_output_pair_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel.1)
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J)
    (hullSubset : M.MemberSubset J X)
    (hbX : M.MemberSubset b X)
    (hbJ : M.mem b J)
    (hinputB : M.mem pair.earlier.input b)
    (hlowB : M.MemberSubset pair.earlier.low b)
    (hlowIndexω : M.mem lowIndex ω)
    (_hlowν : Rd_entry_d lowIndex θν pair.later.lowEnum)
    (hlowξ : Rd_entry_d lowIndex θξ pair.earlier.lowEnum)
    (hposν : M.mem θν (pair.later.sigmaMap pair.later.sigmaArgument))
    (hpattern : M.mem θν (pair.later.sigmaMap pair.later.sigmaArgument) ↔
      M.mem θξ (pair.earlier.sigmaMap pair.earlier.sigmaArgument))
    (hfail : ¬ M.mem θξ (pair.later.sigmaMap pair.later.sigmaArgument)) :
    ∃ (descξ descν : Js_robust_typical_actual_description_d V
        ω source X R u C S T₀ D₀ K T term J sourceModel.1)
      (θ μ : M.Domain),
      descξ.stage = pair.earlier.stage ∧
      descν.stage = pair.later.stage ∧
      descξ.target = pair.earlier.sigmaMap pair.earlier.sigmaArgument ∧
      descν.target = pair.later.sigmaMap pair.later.sigmaArgument ∧
      descξ.input = pair.earlier.alpha ∧
      descν.input = pair.later.alpha ∧
      (∀ ξ, M.mem ξ X →
        (M.mem ξ descξ.target ↔
          Js_gap_term_value_d V ω T K term pair.earlier.alpha descξ.d ξ)) ∧
      (∀ ξ, M.mem ξ X →
        (M.mem ξ descν.target ↔
          Js_gap_term_value_d V ω T K term pair.later.alpha descν.d ξ)) ∧
      pair.earlier.alpha = pair.later.alpha ∧
      descξ.d ≠ descν.d ∧
      M.mem descξ.n ω ∧ M.mem descν.n ω ∧
      M.mem descξ.d Γ ∧ M.mem descν.d Γ ∧
      M.mem pair.earlier.stage S₄ ∧ M.mem pair.later.stage S₄ ∧
      M.mem pair.earlier.stage ν ∧
      M.mem (pair.earlier.sigmaMap pair.earlier.stage) ν ∧
      M.mem θ J ∧ M.mem μ J ∧
      Js_robust_disagreement_d V ω T K term descξ.d descν.d b θ μ := by
  let descξ := js_robust_typical_canonical_description_actual V pair.earlier
  let descν := js_robust_typical_canonical_description_actual V pair.later
  have hstageξ : descξ.stage = pair.earlier.stage := rfl
  have hstageν : descν.stage = pair.later.stage := rfl
  have hdξ : descξ.d = pair.earlier.d := rfl
  have hdν : descν.d = pair.later.d := rfl
  have hinputξ : descξ.input = pair.earlier.alpha := pair.earlier.inputAlpha
  have hinputν : descν.input = pair.later.alpha := pair.later.inputAlpha
  have htargetξ : descξ.target = pair.earlier.sigmaImage := rfl
  have htargetν : descν.target = pair.later.sigmaImage := rfl
  have hevalξ : ∀ ξ, M.mem ξ X →
      (M.mem ξ descξ.target ↔
        Js_gap_term_value_d V ω T K term pair.earlier.alpha descξ.d ξ) :=
    fun ξ hξ => js_robust_typical_canonical_description_eval_l V pair.earlier hξ
  have hevalν : ∀ ξ, M.mem ξ X →
      (M.mem ξ descν.target ↔
        Js_gap_term_value_d V ω T K term pair.later.alpha descν.d ξ) :=
    fun ξ hξ => js_robust_typical_canonical_description_eval_l V pair.later hξ
  have hinputEq : descν.input = descξ.input := by
    rw [hinputν, hinputξ, pair.sameAlpha]
  have htargetξMap : descξ.target = pair.earlier.sigmaMap pair.earlier.sigmaArgument :=
    htargetξ.trans pair.earlier.sigmaImageEq
  have htargetνMap : descν.target = pair.later.sigmaMap pair.later.sigmaArgument :=
    htargetν.trans pair.later.sigmaImageEq
  have hposν' : M.mem θν descν.target := by
    rw [htargetνMap]
    exact hposν
  have hpattern' : M.mem θν descν.target ↔ M.mem θξ descξ.target := by
    rw [htargetνMap, htargetξMap]
    exact hpattern
  have hfail' : ¬ M.mem θξ descν.target := by
    rw [htargetνMap]
    exact hfail
  have hθξlow : M.mem θξ pair.earlier.low :=
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) pair.earlier.lowEnumFn).output_mem_of_pairMember hlowξ
  have hθξX : M.mem θξ X := pair.earlier.lowX θξ hθξlow
  have hdDistinct : descξ.d ≠ descν.d := by
    intro hdEq
    have hposξ' : M.mem θξ descξ.target := hpattern'.mp hposν'
    have hvalueξ : Js_gap_term_value_d V ω T K term pair.earlier.alpha descξ.d θξ :=
      (hevalξ θξ hθξX).mp hposξ'
    have hvalueν : Js_gap_term_value_d V ω T K term pair.later.alpha descν.d θξ := by
      simpa only [pair.sameAlpha, hdEq] using hvalueξ
    exact hfail' ((hevalν θξ hθξX).mpr hvalueν)
  have hdis₀ : Js_robust_disagreement_d V ω T K term descξ.d descν.d b θξ descξ.input :=
    js_robust_typical_actual_initial_disagreement_l V sourceModel.1 descξ descν
      hinputEq hinputB hlowB hlowIndexω _hlowν hlowξ hposν' hpattern' hfail'
  have termMem : M.mem term T := by
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, hterm, _, _⟩ := hdis₀.2.2.1
    exact hterm
  have params₁J : ∀ j, M.mem (descν.matrix.q j) J :=
    fun j => descν.paramsJ _ _ (descν.matrix.paramRow j)
  obtain_dep ⟨θ, μ, hθJ, hμJ, hdis⟩ :=
    js_robust_typical_disagreement_reflect_from_matrices_l V (T := T)
      hω sourceModel skolem descξ.matrix descν.matrix termMem tv
      hullSubset hbX descξ.nω descξ.params descξ.paramsJ params₁J hbJ descξ.inputX hdis₀
  have hretreat := js_robust_typical_canonical_output_retreat_l pair.retreat
  have hdξΓ : M.mem descξ.d Γ := hretreat.1
  have hdνΓ : M.mem descν.d Γ := hretreat.2
  exact ⟨descξ, descν, θ, μ, hstageξ, hstageν, htargetξMap, htargetνMap,
    hinputξ, hinputν, hevalξ, hevalν, pair.sameAlpha, hdDistinct, descξ.nω, descν.nω,
    hdξΓ, hdνΓ, pair.earlierS₄, pair.laterS₄, pair.earlierBelow,
    pair.sigmaStageBelow, hθJ, hμJ, hdis⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
