import Conjectures.YesMetaSetTheory.JensenSteelNumberedPowersetReturn.Support.RegularCollapseFirstMissing
import Conjectures.YesMetaSetTheory.JensenSteelNumberedPowersetReturn.Support.RegularCertifiedCutpointRestriction
import Conjectures.YesMetaSetTheory.JensenSteelNumberedPowersetReturn.Support.CertifiedLimitActivation

/-! # 最早缺失片段的实际认证激活

消费原 Jensen 被测层中的最早缺失片段，以及同一真实截点产生的短主图。
短主图把临界点送入截点，因此截点属于原被测层，并随该层进入实际极限
载体。真实载体高度于是给出截点低于激活行高度的证明，无须假设内部
后继的严格高度界。 -/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 把原被测域中的真实最早缺失片段接入实际构造的极限阶段列。

`shortMapFin` 和 `shortMove` 是真实截点短主图的有限映射输出；
`carrierInsideTested` 陈述实际极限载体包含于原被测层。结论中的
`Stacking_limit_activation_d` 是后续 `read_in_extension_l` 的直接输入。 -/
theoremₛ stacking_certified_first_missing_activation_l
    {ω critical background stack extender collapse testedPredicate testedIndex
      testedCarrier stageIndex archive macroIndex carrier predicate scheduleLength
      heightIndices stageIndices carrierHeight cutpoint shortDomain fullGraph
      missingGraph graphDomain graphRange shortMap : M.Domain}
    (history : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) archive stageIndex)
    (target : Ja_value_d predicate macroIndex carrier)
    (heightSequence : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) heightIndices scheduleLength macroIndex)
    (stageSequence : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) stageIndices scheduleLength stageIndex)
    (retained : ∀ scheduleRow macroHeight stageRow levelCarrier tracePredicate,
      Rd_entry_d scheduleRow macroHeight heightIndices →
      Rd_entry_d scheduleRow stageRow stageIndices →
      Ja_value_d predicate macroHeight levelCarrier →
      Ra_cut_d predicate levelCarrier tracePredicate →
      ∀ laterStage, M.mem laterStage stageIndex → (stageRow = laterStage ∨ M.mem stageRow laterStage) →
        Ra_archive_prefix_d archive laterStage macroHeight levelCarrier tracePredicate)
    (nextAbsent : ∀ scheduleRow nextRow macroHeight stageRow levelCarrier tracePredicate,
      M.mem nextRow scheduleLength → M.SuccessorOf nextRow scheduleRow →
      Rd_entry_d nextRow macroHeight heightIndices →
      Rd_entry_d scheduleRow stageRow stageIndices →
      Ja_value_d predicate macroHeight levelCarrier →
      Ra_cut_d predicate levelCarrier tracePredicate →
      ¬ Ra_archive_prefix_d archive stageRow macroHeight levelCarrier tracePredicate)
    (carrierOrdinal : M.IsOrdinal carrierHeight)
    (carrierRanks : Ra_height_d carrierHeight carrier)
    (indexed : Je_seq_indexed_d predicate)
    (testedLevel : Ja_value_d testedPredicate testedIndex testedCarrier)
    (carrierInsideTested : M.MemberSubset carrier testedCarrier)
    (above : M.mem critical cutpoint)
    (shortMapFin : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) shortMap shortDomain carrier)
    (shortMove : Rd_entry_d critical cutpoint shortMap)
    (fullFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) fullGraph graphDomain graphRange)
    (fragment : Je_fragment_d cutpoint fullGraph missingGraph)
    (cert : Stacking_collapse_cert_2_2_d Z ω critical background cutpoint stack extender missingGraph)
    (absent : ¬ M.mem missingGraph testedCarrier)
    (cut : Je_cutpoint_d stack critical background collapse cutpoint)
    (earlier : ∀ earlierIndex, M.mem earlierIndex cutpoint →
      Je_cutpoint_d stack critical background collapse earlierIndex →
      ∃ earlierCarrier, M.mem earlierCarrier testedCarrier ∧
        Je_fragment_d earlierIndex missingGraph earlierCarrier) :
    ∃ passive missingRange nextStage finalStage evidence passiveCode activeCode topRow activeCarrier,
      Ra_cut_d predicate carrier passive ∧
      Ja_value_d testedPredicate testedIndex testedCarrier ∧
      M.IsPowerSetOf missingRange cutpoint ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) missingGraph graphDomain missingRange ∧
      Je_fragment_d cutpoint fullGraph missingGraph ∧
      Stacking_collapse_cert_2_2_d Z ω critical background cutpoint stack extender missingGraph ∧
      ¬ M.mem missingGraph testedCarrier ∧
      ¬ M.mem missingGraph carrier ∧
      Je_cutpoint_d stack critical background collapse cutpoint ∧
      M.mem critical cutpoint ∧
      (∀ earlierIndex, M.mem earlierIndex cutpoint →
        Je_cutpoint_d stack critical background collapse earlierIndex →
        ∃ earlierCarrier, M.mem earlierCarrier testedCarrier ∧
          Je_fragment_d earlierIndex missingGraph earlierCarrier) ∧
      M.mem cutpoint carrierHeight ∧
      Stacking_limit_activation_d Z stageIndex archive nextStage finalStage evidence
        macroIndex carrier passive carrierHeight critical missingGraph passiveCode activeCode
        topRow activeCarrier ∧
      (∀ laterHeight, M.IsOrdinal laterHeight → M.mem carrierHeight laterHeight →
        M.MemberSubset testedPredicate testedCarrier →
        ¬ Je_seq_passive_cut_d testedPredicate laterHeight activeCarrier) := by
  obtain_dep ⟨passive, trace, limit⟩ := stacking_certified_limit_from_schedule_l Z
    history.2.1 target heightSequence stageSequence retained nextAbsent
  have backgroundOrdinal := cert.2.1.isCardinal.1
  have cutpointOrdinal : M.IsOrdinal cutpoint := cert.1.elim
    (fun same => same.symm ▸ backgroundOrdinal)
    (fun below => backgroundOrdinal.mem below)
  have cutpointInCarrier : M.mem cutpoint carrier := by
    obtain ⟨shortFunction, _⟩ := shortMapFin
    exact shortFunction.output_mem_of_pairMember shortMove
  have cutpointBelowHeight : M.mem cutpoint carrierHeight :=
    (carrierRanks cutpoint).mpr ⟨cutpointInCarrier, cutpointOrdinal⟩
  have absentFromCarrier : ¬ M.mem missingGraph carrier :=
    fun missingInCarrier => absent (carrierInsideTested missingGraph missingInCarrier)
  have indexedPassive : Je_seq_indexed_d passive :=
    fun row rowPassive => indexed row (trace.1 row rowPassive).2
  have passiveInside : M.MemberSubset passive carrier :=
    fun element elementPassive => (trace.1 element elementPassive).1
  obtain_dep ⟨nextStage, finalStage, evidence, passiveCode, activeCode, topRow,
    activeCarrier, activation⟩ := stacking_limit_activation_from_readback_l Z
      (κ := critical) (H := missingGraph) history limit carrierOrdinal carrierRanks
      indexedPassive passiveInside
  obtain_dep ⟨fragmentDomain, fragmentBound, fragmentUnique⟩ :=
    fragment.domain_l (ZF.modelsKP Z) (fn0_of_function_l (ZF.modelsKP Z) fullFn)
  obtainₛ missingRange, missingPower := ⟪𝒫(cutpoint)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have missingFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) missingGraph graphDomain missingRange := by
    refine ⟨⟨fun pair pairMem => fragment.rows_l pairMem, fragmentUnique⟩,
      fragmentDomain, ?_⟩
    intro input inputMem
    obtain_dep ⟨output, inputOutput⟩ := (fragmentDomain input).mp inputMem
    exact ⟨output, (missingPower output).mpr (fragmentBound input output inputOutput), inputOutput⟩
  have trTested := ja_value_trans_l (ZF.models_kpi_l Z) testedLevel
  have noAbsorption laterHeight oLater below stored
      (later : Je_seq_passive_cut_d testedPredicate laterHeight activeCarrier) : False :=
    absent (activation.read_in_extension_l Z oLater below later trTested stored).2.2.1
  exact ⟨passive, missingRange, nextStage, finalStage, evidence, passiveCode, activeCode,
    topRow, activeCarrier, trace, testedLevel, missingPower, missingFn, fragment, cert,
    absent, absentFromCarrier, cut, above, earlier, cutpointBelowHeight, activation, noAbsorption⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
