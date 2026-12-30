import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalCanonicalDescriptionOutput
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalTraceStationaryBound


/-!
# Lemma 4.31 after S4: a stationary separated pair

The selector uses regularity of `Ω` and stationarity of `S₄`; it does not take
the pair `ξ < ν` or the inequality `σξ(ξ) < ν` as hypotheses.  The actual
evaluation and the paper closure bounds are recorded stage by stage.  The
nested `Γ` retreat is constructed from transitivity, carrier nesting, and
membership of the earlier carrier in `Γ`, then passed to the Round 93
canonical-output consumer.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

/-- Regularity and stationarity give a point of a stationary set strictly
above any two prescribed ordinals below `Ω`. -/
theoremₛ js_robust_stationary_above_pair_l
    {Ω S a b : M.Domain}
    (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (hS : Oc_stationary_d Ω S)
    (haΩ : M.mem a Ω) (hbΩ : M.mem b Ω) :
    ∃ ν, M.mem ν S ∧ M.mem a ν ∧ M.mem b ν := by
  have ha : M.IsOrdinal a := hΩ.isCardinal.1.mem haΩ
  have hb : M.IsOrdinal b := hΩ.isCardinal.1.mem hbΩ
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) ha hb with heq | hab | hba
  · subst b
    obtain_dep ⟨C, hC, readC⟩ := oc_tail_club_l (ZF.modelsKP (ZFC.models_zf_l V)) hΩ.isLimitOrdinal haΩ
    obtain_dep ⟨ν, hν, hνC⟩ := hS.2 C hC
    exact ⟨ν, hν, ((readC ν).mp hνC).2, ((readC ν).mp hνC).2⟩
  · obtain_dep ⟨C, hC, readC⟩ := oc_tail_club_l (ZF.modelsKP (ZFC.models_zf_l V)) hΩ.isLimitOrdinal hbΩ
    obtain_dep ⟨ν, hν, hνC⟩ := hS.2 C hC
    have hνOrd := hΩ.isCardinal.1.mem (hS.1 ν hν)
    exact ⟨ν, hν, hνOrd.transitive b ((readC ν).mp hνC).2 a hab,
      ((readC ν).mp hνC).2⟩
  · obtain_dep ⟨C, hC, readC⟩ := oc_tail_club_l (ZF.modelsKP (ZFC.models_zf_l V)) hΩ.isLimitOrdinal haΩ
    obtain_dep ⟨ν, hν, hνC⟩ := hS.2 C hC
    have hνOrd := hΩ.isCardinal.1.mem (hS.1 ν hν)
    exact ⟨ν, hν, ((readC ν).mp hνC).2,
      hνOrd.transitive a ((readC ν).mp hνC).2 b hba⟩

/-- Stage data supplied by the actual Skolem descriptions after S2--S4.  The
`gap` fields are the paper closure bounds `stage < b` and
`σstage(stage) ≤ b < Ω`; no selected pair is built into this structure. -/
structure Js_robust_typical_stationary_stage_data_d
    (Ω ω source X R u C S T₀ D₀ K T term J stage : M.Domain)
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R) : Type u where
  description : Js_robust_typical_canonical_description_data_d V
    ω source X R u C S T₀ D₀ K T term J sourceModel
  stageEq : description.stage = stage
  gap : M.Domain
  stageBelowGap : M.mem stage gap
  sigmaStageGap : description.sigmaMap stage = gap ∨ M.mem (description.sigmaMap stage) gap
  gapΩ : M.mem gap Ω

/-- Producer of the Round 93 canonical-output pair.  The earlier stage is
chosen from `S₄`, and the later stage is chosen stationarily above both it and
the actual value `σξ(ξ)`.  The common ordinal parameter is the S2 parameter;
equality of the two typical objects is not assumed. -/
theoremₛ js_robust_typical_separated_stationary_pair_l
    {ω Ω S₄ Γ source X R u C S T₀ D₀ K T term J alpha : M.Domain}
    {sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R}
    (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (hS₄ : Oc_stationary_d Ω S₄)
    (stageData : ∀ stage, M.mem stage S₄ →
      Js_robust_typical_stationary_stage_data_d V
        Ω ω source X R u C S T₀ D₀ K T term J stage sourceModel)
    (stageAlpha : ∀ stage hstage,
      (stageData stage hstage).description.alpha = alpha)
    (gammaTransitive : M.TransitiveSet Γ)
    (carrierMem : ∀ stage hstage,
      M.mem (stageData stage hstage).description.parameterCarrier Γ)
    (carrierNested : ∀ ξ ν (hξ : M.mem ξ S₄) (hν : M.mem ν S₄)
      (hξν : M.mem ξ ν),
      M.MemberSubset (stageData ν hν).description.parameterCarrier
        (stageData ξ hξ).description.parameterCarrier) :
    ∃ (ν : M.Domain) (pair : Js_robust_typical_canonical_output_pair_d V
        ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel),
      M.mem pair.earlier.d Γ ∧ M.mem pair.later.d Γ := by
  obtain_dep ⟨ξ, hξ, _⟩ := hS₄.2 Ω (oc_self_club_l hΩ.isLimitOrdinal)
  let ξdata := stageData ξ hξ
  have hξΩ : M.mem ξ Ω := hS₄.1 ξ hξ
  have hσξΩ : M.mem (ξdata.description.sigmaMap ξ) Ω := by
    rcases ξdata.sigmaStageGap with heq | hmem
    · rw [heq]
      exact ξdata.gapΩ
    · exact hΩ.isCardinal.1.transitive ξdata.gap ξdata.gapΩ _ hmem
  obtain_dep ⟨ν, hν, hξν, hσξν⟩ :=
    js_robust_stationary_above_pair_l V hΩ hS₄ hξΩ hσξΩ
  let νdata := stageData ν hν
  have hretreat : Js_robust_typical_canonical_output_retreat_d Γ
      ξdata.description.parameterCarrier νdata.description.parameterCarrier
      ξdata.description.d νdata.description.d :=
    ⟨gammaTransitive, carrierMem ξ hξ, carrierNested ξ ν hξ hν hξν,
      ξdata.description.parameterCarrierMem, νdata.description.parameterCarrierMem⟩
  let pair : Js_robust_typical_canonical_output_pair_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel := {
    earlier := ξdata.description
    later := νdata.description
    earlierS₄ := ξdata.stageEq.symm ▸ hξ
    laterS₄ := νdata.stageEq.symm ▸ hν
    earlierBelow := ξdata.stageEq.symm ▸ hξν
    laterStage := νdata.stageEq
    sigmaStageBelow := by
      change M.mem (ξdata.description.sigmaMap ξdata.description.stage) ν
      rw [ξdata.stageEq]
      exact hσξν
    sameAlpha := (stageAlpha ξ hξ).trans (stageAlpha ν hν).symm
    retreat := hretreat }
  have hdΓ := js_robust_typical_canonical_output_retreat_l pair.retreat
  exact ⟨ν, pair, hdΓ.1, hdΓ.2⟩

/-- Typical-object data consumed after the pair has been produced.  The
pattern and failure fields are the actual S3 data; they do not assert that
the two typical objects agree. -/
structure Js_robust_typical_separated_pair_typical_data_d
    (ω source X R u C S T₀ D₀ K T term J Γ S₄ ν b θν θξ lowIndex : M.Domain)
    (sourceModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (pair : Js_robust_typical_canonical_output_pair_d V
      ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel) : Type u where
  hbJ : M.mem b J
  hinputB : M.mem pair.earlier.input b
  hlowB : M.MemberSubset pair.earlier.low b
  hlowIndexω : M.mem lowIndex ω
  hlowν : Rd_entry_d lowIndex θν pair.later.lowEnum
  hlowξ : Rd_entry_d lowIndex θξ pair.earlier.lowEnum
  hposν : M.mem θν (pair.later.sigmaMap pair.later.sigmaArgument)
  hpattern : M.mem θν (pair.later.sigmaMap pair.later.sigmaArgument) ↔
    M.mem θξ (pair.earlier.sigmaMap pair.earlier.sigmaArgument)
  hfail : ¬ M.mem θξ (pair.later.sigmaMap pair.later.sigmaArgument)

/-- End-to-end consumer: produce the separated stationary pair and run the
Round 93 two-matrix Tarski--Vaught reflection on its actual descriptions. -/
theoremₛ js_robust_typical_separated_stationary_reflected_disagreement_l
    {ω Ω S₄ Γ source X R u C S T₀ D₀ K T term J alpha b θν θξ lowIndex : M.Domain}
    (hω : M.IsOmega ω)
    (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (hS₄ : Oc_stationary_d Ω S₄)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X R)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K)
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J)
    (hullSubset : M.MemberSubset J X)
    (hbX : M.MemberSubset b X)
    (stageData : ∀ stage, M.mem stage S₄ →
      Js_robust_typical_stationary_stage_data_d V
        Ω ω source X R u C S T₀ D₀ K T term J stage sourceModel.1)
    (stageAlpha : ∀ stage hstage,
      (stageData stage hstage).description.alpha = alpha)
    (gammaTransitive : M.TransitiveSet Γ)
    (carrierMem : ∀ stage hstage,
      M.mem (stageData stage hstage).description.parameterCarrier Γ)
    (carrierNested : ∀ ξ ν (hξ : M.mem ξ S₄) (hν : M.mem ν S₄)
      (hξν : M.mem ξ ν),
      M.MemberSubset (stageData ν hν).description.parameterCarrier
        (stageData ξ hξ).description.parameterCarrier)
    (typicalAt : ∀ ν (pair : Js_robust_typical_canonical_output_pair_d V
        ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel.1),
      Js_robust_typical_separated_pair_typical_data_d V
        ω source X R u C S T₀ D₀ K T term J Γ S₄ ν b θν θξ lowIndex
        sourceModel.1 pair) :
    ∃ (ν : M.Domain) (pair : Js_robust_typical_canonical_output_pair_d V
        ω source X R u C S T₀ D₀ K T term J Γ S₄ ν sourceModel.1)
      (descξ descν : Js_robust_typical_actual_description_d V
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
  obtain_dep ⟨ν, pair, _, _⟩ :=
    js_robust_typical_separated_stationary_pair_l V hΩ hS₄
      stageData stageAlpha gammaTransitive carrierMem carrierNested
  let typical := typicalAt ν pair
  obtain_dep ⟨descξ, descν, θ, μ, hstageξ, hstageν, htargetξ, htargetν,
    hinputξ, hinputν, hevalξ, hevalν, halpha, hdDistinct, hnξ, hnν,
    hdξΓ, hdνΓ, hξS₄, hνS₄, hξν, hσξν, hθJ, hμJ, hdis⟩ :=
    js_robust_typical_canonical_output_reflected_disagreement_l V hω sourceModel
      skolem pair tv hullSubset hbX typical.hbJ typical.hinputB typical.hlowB
      typical.hlowIndexω typical.hlowν typical.hlowξ typical.hposν typical.hpattern
      typical.hfail
  exact ⟨ν, pair, descξ, descν, θ, μ, hstageξ, hstageν, htargetξ, htargetν,
    hinputξ, hinputν, hevalξ, hevalν, halpha, hdDistinct, hnξ, hnν,
    hdξΓ, hdνΓ, hξS₄, hνS₄, hξν, hσξν, hθJ, hμJ, hdis⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
