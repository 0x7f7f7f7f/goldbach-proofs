import Conjectures.YesMetaSetTheory.JensenSteelInternalCollapsePowerBounds.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapValidatedArchiveRowSchema
import Conjectures.YesMetaSetTheory.JensenSteelInternalCollapsePowerBounds.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapSkolemWitness

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

structure Js_thick_gap_archive_row_hull_interpretation_at_d
    (interpretation : kpair_convention_l.Interpretation M)
    (omega Omega delta tau universeSet allowed labels operation predefined gapBound
      seedFamily hullFamily gapFamily rowFamily graphFamily row stage index
      seedGraph hullGraph gapGraph seed recordedHull gap chainSet entryGraph
      derivedHull : M.Domain) : Prop where
  code : Js_thick_gap_archive_row_code_d row stage seedGraph hullGraph gapGraph
  rowBound : M.mem row rowFamily
  seedGraphBound : M.mem seedGraph graphFamily
  hullGraphBound : M.mem hullGraph graphFamily
  gapGraphBound : M.mem gapGraph graphFamily
  successor : M.SuccessorOf stage index
  seeds : Fn0_d stage seedFamily seedGraph
  hulls : Fn0_d stage hullFamily hullGraph
  gaps : Fn0_d stage gapFamily gapGraph
  seedEntry : Rd_entry_d index seed seedGraph
  hullEntry : Rd_entry_d index recordedHull hullGraph
  gapEntry : Rd_entry_d index gap gapGraph
  seedFamilyBound : M.mem seed seedFamily
  hullFamilyBound : M.mem recordedHull hullFamily
  gapFamilyBound : M.mem gap gapFamily
  seedSubset : M.MemberSubset seed delta
  seedThick : Js_strong_thick_d interpretation delta tau allowed seed
  gapInOmega : M.mem gap Omega
  gapInHull : M.mem gap recordedHull
  gapOutside : ¬ M.mem gap predefined
  gapFirst : ∀ element, M.mem element Omega → M.mem element recordedHull →
    ¬ M.mem element predefined → (element = gap ∨ M.mem gap element)
  chainPower : M.IsPowerSetOf chainSet universeSet
  chainFunction : M.IsSetFunctionFromTo interpretation entryGraph omega chainSet
  chainBase : ∀ e, (∀ x, ¬ M.mem x e) → M.PairMember interpretation e seed entryGraph
  chainSuccessor : ∀ i j A B, M.SuccessorOf j i →
    M.PairMember interpretation i A entryGraph →
    M.PairMember interpretation j B entryGraph →
    Fc_step_d interpretation omega labels operation A B
  chainUnion : Cc_union_d interpretation entryGraph derivedHull
  hullDerivation : Fc_hull_d interpretation omega universeSet labels operation
    seed derivedHull
  recordedHullEq : derivedHull = recordedHull

def Js_thick_gap_archive_row_hull_interpreted_d
    (interpretation : kpair_convention_l.Interpretation M)
    (omega Omega delta tau universeSet allowed labels operation predefined gapBound
      seedFamily hullFamily gapFamily rowFamily graphFamily row stage index
      seedGraph hullGraph gapGraph : M.Domain) : Prop :=
  ∃ seed recordedHull gap chainSet entryGraph derivedHull,
    Js_thick_gap_archive_row_hull_interpretation_at_d interpretation omega Omega delta
      tau universeSet allowed labels operation predefined gapBound seedFamily hullFamily
      gapFamily rowFamily graphFamily row stage index seedGraph hullGraph gapGraph seed
      recordedHull gap chainSet entryGraph derivedHull

include V in
theoremₛ js_thick_gap_archive_latest_row_hull_interpretation_l
    {omega Omega delta tau universeSet allowed labels operationDomain operation
      predefined gapBound seedFamily hullFamily gapFamily rowFamily graphFamily zero
      baseRow initial nextRow length stage seedGraph hullGraph gapGraph : M.Domain}
    (hOmega : M.IsOmega omega)
    (operationGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) operation operationDomain universeSet)
    (hNext : Js_thick_gap_archive_recursive_next_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) omega Omega delta tau universeSet
      allowed labels operation predefined gapBound seedFamily hullFamily gapFamily
      rowFamily graphFamily zero baseRow initial nextRow length stage seedGraph hullGraph
      gapGraph) :
    Js_thick_gap_archive_row_hull_interpreted_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) omega Omega delta tau universeSet
      allowed labels operation predefined gapBound seedFamily hullFamily gapFamily
      rowFamily graphFamily nextRow stage length seedGraph hullGraph gapGraph := by
  have validated := js_thick_gap_archive_row_validated_of_full_l V hNext.row
    hNext.successor hNext.rowBound hNext.seedBound hNext.hullBound hNext.gapBound
  obtain ⟨bounded, _, seed, recordedHull, gap, hSeed, hHull, hGap,
      hSeedFamily, hHullFamily, hGapFamily, hSeedDelta, hGapOmega, hGapHull,
      hGapOutside, hGapFirst⟩ := validated
  have recordedHullProof :=
    hNext.row.archive.history.oldHulls length seed recordedHull hSeed hHull
  have seedUniverse : M.MemberSubset seed universeSet :=
    fun element hElement => recordedHullProof.2.1 element
      (recordedHullProof.1 element hElement)
  obtain_dep ⟨chainSet, entryGraph, derivedHull, hPower, hFunction, hBase, hStep, hUnion, derivedHullProof⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hOmega (T := labels) operationGraph
      seedUniverse
  have hullEq : derivedHull = recordedHull :=
    fc_hull_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 derivedHullProof recordedHullProof
  refine ⟨seed, recordedHull, gap, chainSet, entryGraph, derivedHull, {
    code := bounded.1
    rowBound := bounded.2.1
    seedGraphBound := bounded.2.2.1
    hullGraphBound := bounded.2.2.2.1
    gapGraphBound := bounded.2.2.2.2
    successor := hNext.successor
    seeds := hNext.row.archive.history.seeds
    hulls := hNext.row.archive.history.hulls
    gaps := hNext.row.archive.history.gaps
    seedEntry := hSeed
    hullEntry := hHull
    gapEntry := hGap
    seedFamilyBound := hSeedFamily
    hullFamilyBound := hHullFamily
    gapFamilyBound := hGapFamily
    seedSubset := hSeedDelta
    seedThick := hNext.row.archive.history.strong length seed hSeed
    gapInOmega := hGapOmega
    gapInHull := hGapHull
    gapOutside := hGapOutside
    gapFirst := hGapFirst
    chainPower := hPower
    chainFunction := hFunction
    chainBase := hBase
    chainSuccessor := hStep
    chainUnion := hUnion
    hullDerivation := derivedHullProof
    recordedHullEq := hullEq }⟩

include V in
theoremₛ js_thick_gap_archive_row_validated_of_hull_interpretation_l
    {omega Omega delta tau universeSet allowed labels operation predefined gapBound
      seedFamily hullFamily gapFamily rowFamily graphFamily row stage index
      seedGraph hullGraph gapGraph seed recordedHull gap chainSet entryGraph
      derivedHull : M.Domain}
    (hInterpretation : Js_thick_gap_archive_row_hull_interpretation_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) omega Omega
      delta tau universeSet allowed labels operation predefined gapBound seedFamily
      hullFamily gapFamily rowFamily graphFamily row stage index seedGraph hullGraph
      gapGraph seed recordedHull gap chainSet entryGraph derivedHull) :
    Js_thick_gap_archive_row_validated_d Omega delta predefined seedFamily hullFamily
      gapFamily rowFamily graphFamily row stage index seedGraph hullGraph gapGraph := by
  exact ⟨⟨hInterpretation.code, hInterpretation.rowBound,
      hInterpretation.seedGraphBound, hInterpretation.hullGraphBound,
      hInterpretation.gapGraphBound⟩, hInterpretation.successor,
    seed, recordedHull, gap, hInterpretation.seedEntry, hInterpretation.hullEntry,
    hInterpretation.gapEntry, hInterpretation.seedFamilyBound,
    hInterpretation.hullFamilyBound, hInterpretation.gapFamilyBound,
    hInterpretation.seedSubset, hInterpretation.gapInOmega, hInterpretation.gapInHull,
    hInterpretation.gapOutside, hInterpretation.gapFirst⟩

include V in
theoremₛ js_thick_gap_archive_row_hull_interpreted_least_gap_l
    {omega Omega delta tau universeSet allowed labels operation predefined gapBound
      seedFamily hullFamily gapFamily rowFamily graphFamily row stage index
      seedGraph hullGraph gapGraph : M.Domain}
    (hInterpreted : Js_thick_gap_archive_row_hull_interpreted_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) omega Omega delta tau
      universeSet allowed labels operation predefined gapBound seedFamily hullFamily
      gapFamily rowFamily graphFamily row stage index seedGraph hullGraph gapGraph) :
    ∃ seed recordedHull gap chainSet entryGraph derivedHull,
      Js_thick_gap_archive_row_hull_interpretation_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) omega Omega delta tau
        universeSet allowed labels operation predefined gapBound seedFamily hullFamily
        gapFamily rowFamily graphFamily row stage index seedGraph hullGraph gapGraph seed
        recordedHull gap chainSet entryGraph derivedHull ∧
      Js_thick_gap_archive_row_least_gap_d Omega predefined row stage index seedGraph
        hullGraph gapGraph ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) omega universeSet labels operation seed recordedHull ∧
      ∃ i A, M.mem i omega ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i A entryGraph ∧ M.mem gap A := by
  obtain ⟨seed, recordedHull, gap, chainSet, entryGraph, derivedHull,
      hInterpretation⟩ := hInterpreted
  have validated :=
    js_thick_gap_archive_row_validated_of_hull_interpretation_l V hInterpretation
  have leastGap := js_thick_gap_archive_row_least_gap_of_validated_l validated
  have recordedHullProof : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) omega universeSet labels operation seed
      recordedHull :=
    hInterpretation.recordedHullEq ▸ hInterpretation.hullDerivation
  have gapInDerived : M.mem gap derivedHull :=
    hInterpretation.recordedHullEq.symm ▸ hInterpretation.gapInHull
  obtain ⟨i, A, hEntry, hGap⟩ := (hInterpretation.chainUnion gap).mp gapInDerived
  exact ⟨seed, recordedHull, gap, chainSet, entryGraph, derivedHull,
    hInterpretation, leastGap, recordedHullProof,
    i, A, hInterpretation.chainFunction.input_mem_of_pairMember hEntry, hEntry, hGap⟩

include V in
theoremₛ js_thick_gap_archive_latest_row_skolem_hull_consumer_l
    {omega Omega delta tau universeSet allowed labels operationDomain operation
      predefined gapBound source membership skolemPredicate codes selection
      skolemLabels skolemDomain skolemOperation seedFamily hullFamily gapFamily
      rowFamily graphFamily zero baseRow initial nextRow length stage seedGraph hullGraph
      gapGraph : M.Domain}
    (hOmega : M.IsOmega omega)
    (sourceModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source universeSet membership)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) omega source universeSet skolemPredicate codes selection
      skolemLabels skolemDomain skolemOperation)
    (labelSubset : M.MemberSubset skolemLabels labels)
    (skolemRows : ∀ argument value, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) argument value skolemOperation →
      M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) argument value operation)
    (operationGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) operation operationDomain universeSet)
    (hNext : Js_thick_gap_archive_recursive_next_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) omega Omega delta tau universeSet
      allowed labels operation predefined gapBound seedFamily hullFamily gapFamily
      rowFamily graphFamily zero baseRow initial nextRow length stage seedGraph hullGraph
      gapGraph) :
    ∃ seed recordedHull gap chainSet entryGraph derivedHull,
      Js_thick_gap_archive_row_hull_interpretation_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) omega Omega delta tau
        universeSet allowed labels operation predefined gapBound seedFamily hullFamily
        gapFamily rowFamily graphFamily nextRow stage length seedGraph hullGraph gapGraph
        seed recordedHull gap chainSet entryGraph derivedHull ∧
      Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) omega source universeSet codes recordedHull := by
  obtain ⟨seed, recordedHull, gap, chainSet, entryGraph, derivedHull,
      hInterpretation⟩ :=
    js_thick_gap_archive_latest_row_hull_interpretation_l V hOmega operationGraph hNext
  have recordedHullProof : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) omega universeSet labels operation seed
      recordedHull :=
    hInterpretation.recordedHullEq ▸ hInterpretation.hullDerivation
  have tv := js_fc_hull_tv_of_skolem_l V hOmega sourceModel skolem labelSubset
    skolemRows recordedHullProof
  exact ⟨seed, recordedHull, gap, chainSet, entryGraph, derivedHull,
    hInterpretation, tv⟩

include V in
theoremₛ js_thick_gap_archive_latest_row_hull_interpretation_consumer_l
    {omega Omega delta tau universeSet allowed labels operationDomain operation
      predefined gapBound seedFamily hullFamily gapFamily rowFamily graphFamily zero
      baseRow initial nextRow length stage seedGraph hullGraph gapGraph : M.Domain}
    (hOmega : M.IsOmega omega)
    (operationGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) operation operationDomain universeSet)
    (hNext : Js_thick_gap_archive_recursive_next_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) omega Omega delta tau universeSet
      allowed labels operation predefined gapBound seedFamily hullFamily gapFamily
      rowFamily graphFamily zero baseRow initial nextRow length stage seedGraph hullGraph
      gapGraph) :
    ∃ seed recordedHull gap chainSet entryGraph derivedHull,
      Js_thick_gap_archive_row_hull_interpretation_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) omega Omega delta tau
        universeSet allowed labels operation predefined gapBound seedFamily hullFamily
        gapFamily rowFamily graphFamily nextRow stage length seedGraph hullGraph gapGraph
        seed recordedHull gap chainSet entryGraph derivedHull ∧
      Js_thick_gap_archive_row_least_gap_d Omega predefined nextRow stage length
        seedGraph hullGraph gapGraph ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) omega universeSet labels operation seed recordedHull ∧
      ∃ i A, M.mem i omega ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i A entryGraph ∧ M.mem gap A := by
  exact js_thick_gap_archive_row_hull_interpreted_least_gap_l V
    (js_thick_gap_archive_latest_row_hull_interpretation_l V hOmega operationGraph hNext)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
