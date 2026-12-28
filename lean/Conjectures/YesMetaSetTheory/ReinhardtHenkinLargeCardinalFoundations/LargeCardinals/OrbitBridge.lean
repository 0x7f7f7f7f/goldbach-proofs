import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.SetTheory.NBG.CriticalSequence
import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.LargeCardinals.ProtoOmegaHugeSupremum
import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.LargeCardinals.OrdinalTransport
import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.LargeCardinals.OmegaFix

namespace Reinhardt.LargeCardinals.OrbitBridge

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Reinhardt.SetTheory.NBG
open Reinhardt.LargeCardinals.ProtoOmegaHuge
open Reinhardt.LargeCardinals.ProtoOmegaHugeSupremum
open Reinhardt.LargeCardinals.OrdinalTransport

universe u

theorem relationStepAt_of_ambientImage
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    {current next : V.Domain}
    (hAmbient : AmbientImage embedding current next) :
    RelationStepAt V C hC embedding.relation current next := by
  rcases hAmbient with ⟨hNext, hMoved⟩
  exact ⟨⟨next, hNext⟩, hMoved, rfl⟩

theorem criticalSequenceGraph_exists_of_embedding
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF) {X : ClassPart V} (hReplacement : ClassReplacement X)
    (embedding : VToMEmbedding V C hC) (hjX : X.Relates (AmbientImage embedding))
    (critical : V.Domain) {omega : V.Domain}
    (hOmega : V.IsOmega omega) :
    ∃ graph, IsCriticalSequenceGraph hZF (AmbientImage embedding)
      critical omega graph := by
  exact criticalSequenceGraph_exists hZF hReplacement hjX
    (VToMEmbedding.projectAmbient embedding).isFunction critical hOmega

theorem criticalSequenceGraph_zero
    {V : Structure.{u}} (hZF : V.Models ZF)
    {R : ClassRelation V V} {critical omega graph : V.Domain}
    (hGraph : IsCriticalSequenceGraph hZF R critical omega graph) :
    ∃ zero,
      V.mem zero omega ∧
      (∀ value, ¬ V.mem value zero) ∧
      V.PairMember (criticalPairInterpretation hZF) zero critical graph := by
  let I := criticalPairInterpretation hZF
  have hOrbit : IsOmegaOrbitGraph I (CriticalStep hZF R critical) omega graph := hGraph
  obtain ⟨zero, hZeroEmpty, hZeroOmega⟩ := hOrbit.1.1.1
  refine ⟨zero, hZeroOmega, hZeroEmpty, ?_⟩
  have hEmptySequence : V.IsSequenceOfLength I zero zero :=
    Structure.IsSequenceOfLength.empty I hZeroEmpty
  have hEmptyRecursive :
      V.IsRecursiveSequence I (CriticalStep hZF R critical) zero zero :=
    ⟨hEmptySequence, fun index hIndex _ _ => (hZeroEmpty index hIndex).elim⟩
  have hStep : CriticalStep hZF R critical zero critical :=
    Or.inl ⟨⟨zero, hEmptySequence, hZeroEmpty⟩, rfl⟩
  have hValue :
      V.IsRecursionValue I (CriticalStep hZF R critical) zero critical :=
    ⟨zero, hEmptyRecursive, hStep⟩
  exact (hOrbit.2.2 zero critical).mpr ⟨hZeroOmega, hValue⟩

theorem criticalSequenceGraph_successor
    {V : Structure.{u}} (hZF : V.Models ZF)
    {R : ClassRelation V V} (hR : IsClassFunction R)
    {critical omega graph : V.Domain}
    (hGraph : IsCriticalSequenceGraph hZF R critical omega graph)
    {index successor current next : V.Domain}
    (hIndex : V.mem index omega)
    (_hSuccessorOmega : V.mem successor omega)
    (hSuccessor : V.SuccessorOf successor index)
    (hCurrent : V.PairMember (criticalPairInterpretation hZF) index current graph)
    (hNext : V.PairMember (criticalPairInterpretation hZF) successor next graph) :
    R current next := by
  let I := criticalPairInterpretation hZF
  have hOrbit : IsOmegaOrbitGraph I (CriticalStep hZF R critical) omega graph := hGraph
  have hOperator :
      V.IsClassFunctionOnTransfiniteSequences I (CriticalStep hZF R critical) :=
    criticalStep_isClassFunctionOnTransfiniteSequences hZF hR critical
  have hIndexOrdinal : V.IsOrdinal index :=
    hOrbit.1.members_areOrdinals (ZF.modelsKP hZF) index hIndex
  have hIndexSuccessor : V.mem index successor :=
    (hSuccessor index).mpr (Or.inr fun _ => Iff.rfl)
  have hNextValue :
      V.IsRecursionValue I (CriticalStep hZF R critical) successor next :=
    ((hOrbit.2.2 successor next).mp hNext).2
  obtain ⟨sequence, hSequence, hStep⟩ := hNextValue
  obtain ⟨previous, hPreviousPair⟩ :=
    (hSequence.1.2.2 index).mp hIndexSuccessor
  have hSuccessorLength :
      V.IsSuccessorLengthSequenceWithLast I sequence previous :=
    ⟨index, hIndexOrdinal, successor, hSuccessor, hSequence.1, hPreviousPair⟩
  have hPreviousValue :
      V.IsRecursionValue I (CriticalStep hZF R critical) index previous :=
    hSequence.recursionValue_of_pairMember hIndexSuccessor hPreviousPair
  have hCurrentValue :
      V.IsRecursionValue I (CriticalStep hZF R critical) index current :=
    ((hOrbit.2.2 index current).mp hCurrent).2
  have hPreviousEqCurrent : previous = current :=
    recursionValue_unique_of_classFunction hZF I hOperator
      hPreviousValue hCurrentValue
  unfold CriticalStep at hStep
  rcases hStep with hZero | ⟨otherPrevious, hOtherLength, hRelation⟩ | hLimit
  · exact (hZero.1.not_successorLength hZF.1 hSuccessorLength).elim
  · have hOtherEq : otherPrevious = previous :=
      hOtherLength.last_eq hZF.1 hSuccessorLength
    rw [hOtherEq, hPreviousEqCurrent] at hRelation
    exact hRelation
  · exact (hSuccessorLength.not_limitLength hZF.1 hLimit).elim

theorem criticalClassSequence_of_graph
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF) {X : ClassPart V} (hReplacement : ClassReplacement X)
    (embedding : VToMEmbedding V C hC) (hjX : X.Relates (AmbientImage embedding))
    {omega graph critical lambda : V.Domain}
    (hGraph : IsCriticalSequenceGraph hZF (AmbientImage embedding)
      critical omega graph)
    (hValues : ∀ index value,
      V.PairMember (criticalPairInterpretation hZF) index value graph →
        V.mem value lambda) :
    IsCriticalClassSequence V C hC (criticalPairInterpretation hZF)
      embedding.relation omega graph critical lambda := by
  let I := criticalPairInterpretation hZF
  have hR : IsClassFunction (AmbientImage embedding) :=
    (VToMEmbedding.projectAmbient embedding).isFunction
  have hOperator :
      V.IsClassFunctionOnTransfiniteSequences I
        (CriticalStep hZF (AmbientImage embedding) critical) :=
    criticalStep_isClassFunctionOnTransfiniteSequences hZF hR critical
  have hOrbit :
      IsOmegaOrbitGraph I
        (CriticalStep hZF (AmbientImage embedding) critical) omega graph := hGraph
  have hSequence : V.IsSequenceOfLength I graph omega :=
    omegaOrbitGraph_isSequenceOfLength hZF hReplacement I
      (X.criticalOperator I hZF.1 hjX critical) hOperator hOrbit
  have hFunction : V.IsSetFunctionFromTo I graph omega lambda := by
    refine ⟨hSequence.2.1, hSequence.2.2, ?_⟩
    intro index hIndex
    obtain ⟨value, hPair⟩ := (hSequence.2.2 index).mp hIndex
    exact ⟨value, hValues index value hPair, hPair⟩
  obtain ⟨zero, hZeroOmega, hZeroEmpty, hInitial⟩ :=
    criticalSequenceGraph_zero hZF hGraph
  refine ⟨hOrbit.1, hFunction, zero, hZeroOmega, hZeroEmpty, hInitial, ?_⟩
  intro index successor current next hIndex hSuccessorOmega hSuccessor hCurrent hNext
  have hAmbient : AmbientImage embedding current next :=
    criticalSequenceGraph_successor hZF hR hGraph
      hIndex hSuccessorOmega hSuccessor hCurrent hNext
  exact relationStepAt_of_ambientImage embedding hAmbient

theorem criticalClassSequence_exists_of_graph
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF) {X : ClassPart V} (hReplacement : ClassReplacement X)
    (embedding : VToMEmbedding V C hC) (hjX : X.Relates (AmbientImage embedding))
    {omega graph critical : V.Domain}
    (hGraph : IsCriticalSequenceGraph hZF (AmbientImage embedding)
      critical omega graph) :
    ∃ lambda, IsCriticalClassSequence V C hC (criticalPairInterpretation hZF)
      embedding.relation omega graph critical lambda := by
  let I := criticalPairInterpretation hZF
  have hR : IsClassFunction (AmbientImage embedding) :=
    (VToMEmbedding.projectAmbient embedding).isFunction
  have hOperator :
      V.IsClassFunctionOnTransfiniteSequences I
        (CriticalStep hZF (AmbientImage embedding) critical) :=
    criticalStep_isClassFunctionOnTransfiniteSequences hZF hR critical
  have hOrbit :
      IsOmegaOrbitGraph I
        (CriticalStep hZF (AmbientImage embedding) critical) omega graph := hGraph
  have hSequence : V.IsSequenceOfLength I graph omega :=
    omegaOrbitGraph_isSequenceOfLength hZF hReplacement I
      (X.criticalOperator I hZF.1 hjX critical) hOperator hOrbit
  obtain ⟨range, hRange⟩ :=
    ZF.exists_range_of_setFunction hZF I hSequence.2.1 hSequence.2.2
  refine ⟨range, criticalClassSequence_of_graph hZF hReplacement embedding hjX hGraph ?_⟩
  intro index value hPair
  exact (hRange value).mpr ⟨index, hPair⟩

theorem criticalSequenceGraph_value_isOrdinal
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF) {X : ClassPart V} (hReplacement : ClassReplacement X)
    (embedding : VToMEmbedding V C hC) (hjX : X.Relates (AmbientImage embedding))
    (hElementary : embedding.Elementary)
    (hTransitive : ClassTransitive V C)
    {omega graph critical : V.Domain}
    (hCritical : ProtoOmegaHuge.IsCriticalPoint V C hC embedding critical)
    (hGraph : IsCriticalSequenceGraph hZF (AmbientImage embedding)
      critical omega graph) :
    ∀ index value,
      V.mem index omega →
      V.PairMember (criticalPairInterpretation hZF) index value graph →
      V.IsOrdinal value := by
  let I := criticalPairInterpretation hZF
  have hR : IsClassFunction (AmbientImage embedding) :=
    (VToMEmbedding.projectAmbient embedding).isFunction
  have hOperator :
      V.IsClassFunctionOnTransfiniteSequences I
        (CriticalStep hZF (AmbientImage embedding) critical) :=
    criticalStep_isClassFunctionOnTransfiniteSequences hZF hR critical
  have hOrbit :
      IsOmegaOrbitGraph I
        (CriticalStep hZF (AmbientImage embedding) critical) omega graph := hGraph
  have hGraphFunction : V.IsSetFunction I graph :=
    omegaOrbitGraph_isSetFunction hZF I hOperator hOrbit
  have hDomain : V.IsDomainOf I omega graph :=
    omegaOrbitGraph_isDomainOf hZF hReplacement I
      (X.criticalOperator I hZF.1 hjX critical) hOperator hOrbit
  let property : V.Domain → Prop := fun index =>
    ∀ value, V.PairMember I index value graph → V.IsOrdinal value
  obtain ⟨propertySet, hPropertySet⟩ :=
    classSeparationOn hZF hReplacement omega property (by
      apply X.congr (X.all (n := 1) (X.imp (X.entry I graph 1 0) (X.ordinal 0)))
      intro t
      rfl)
  have hAll : ∀ index, V.mem index omega → property index := by
    refine hOrbit.1.induction property ⟨propertySet, hPropertySet⟩ ?_ ?_
    · intro empty hEmpty value hValue
      obtain ⟨zero, _, hZeroEmpty, hZeroPair⟩ :=
        criticalSequenceGraph_zero hZF hGraph
      have hEmptyEq : empty = zero := hZF.1.eq_of_empty_l hEmpty hZeroEmpty
      rw [hEmptyEq] at hValue
      have hValueEq : value = critical :=
        hGraphFunction.2 zero value critical hValue hZeroPair
      rw [hValueEq]
      exact hCritical.ordinal
    · intro predecessor hPredecessorOmega hPredecessorProperty successor hSuccessor
        value hValue
      have hSuccessorOmega : V.mem successor omega :=
        ((hOrbit.2.2 successor value).mp hValue).1
      obtain ⟨current, hCurrentPair⟩ := (hDomain predecessor).mp hPredecessorOmega
      have hCurrentOrdinal : V.IsOrdinal current :=
        hPredecessorProperty current hCurrentPair
      have hAmbient : AmbientImage embedding current value :=
        criticalSequenceGraph_successor hZF hR hGraph
          hPredecessorOmega hSuccessorOmega hSuccessor hCurrentPair hValue
      rcases hAmbient with ⟨_, hImage⟩
      exact classEmbedding_image_isOrdinal embedding hElementary hTransitive
        (ZF.modelsKP hZF) hCurrentOrdinal hImage
  intro index value hIndex hPair
  exact hAll index hIndex value hPair

theorem criticalSequenceGraph_strict
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF) {X : ClassPart V} (hReplacement : ClassReplacement X)
    (embedding : VToMEmbedding V C hC) (hjX : X.Relates (AmbientImage embedding))
    (hElementary : embedding.Elementary)
    (hTransitive : ClassTransitive V C)
    {omega graph critical : V.Domain}
    (hCritical : ProtoOmegaHuge.IsCriticalPoint V C hC embedding critical)
    (hGraph : IsCriticalSequenceGraph hZF (AmbientImage embedding)
      critical omega graph) :
    ∀ index successor current next,
      V.SuccessorOf successor index →
      V.PairMember (criticalPairInterpretation hZF) index current graph →
      V.PairMember (criticalPairInterpretation hZF) successor next graph →
      V.mem current next := by
  let I := criticalPairInterpretation hZF
  have hR : IsClassFunction (AmbientImage embedding) :=
    (VToMEmbedding.projectAmbient embedding).isFunction
  have hOperator :
      V.IsClassFunctionOnTransfiniteSequences I
        (CriticalStep hZF (AmbientImage embedding) critical) :=
    criticalStep_isClassFunctionOnTransfiniteSequences hZF hR critical
  have hOrbit :
      IsOmegaOrbitGraph I
        (CriticalStep hZF (AmbientImage embedding) critical) omega graph := hGraph
  have hGraphFunction : V.IsSetFunction I graph :=
    omegaOrbitGraph_isSetFunction hZF I hOperator hOrbit
  have hDomain : V.IsDomainOf I omega graph :=
    omegaOrbitGraph_isDomainOf hZF hReplacement I
      (X.criticalOperator I hZF.1 hjX critical) hOperator hOrbit
  let property : V.Domain → Prop := fun index =>
    ∀ current successor next,
      V.PairMember I index current graph →
      V.SuccessorOf successor index →
      V.PairMember I successor next graph →
      V.mem current next
  obtain ⟨propertySet, hPropertySet⟩ :=
    classSeparationOn hZF hReplacement omega property (by
      
      apply X.congr (X.all (n := 1) (X.all (X.all
        (X.imp (X.entry I graph 3 2) (X.imp (X.successor 1 3)
          (X.imp (X.entry I graph 1 0) (X.mem 2 0)))))))
      intro t
      rfl)
  have hAll : ∀ index, V.mem index omega → property index := by
    refine hOrbit.1.induction property ⟨propertySet, hPropertySet⟩ ?_ ?_
    · intro empty hEmpty current successor next hCurrent hSuccessor hNext
      have hEmptyOmega : V.mem empty omega :=
        hOrbit.1.empty_mem_l hZF.1 hEmpty
      obtain ⟨zero, _, hZeroEmpty, hZeroPair⟩ :=
        criticalSequenceGraph_zero hZF hGraph
      have hEmptyEq : empty = zero := hZF.1.eq_of_empty_l hEmpty hZeroEmpty
      have hZeroCurrent : V.PairMember I zero current graph := hEmptyEq ▸ hCurrent
      have hCurrentEq : current = critical :=
        hGraphFunction.2 zero current critical hZeroCurrent hZeroPair
      have hSuccessorOmega : V.mem successor omega :=
        ((hOrbit.2.2 successor next).mp hNext).1
      have hAmbient : AmbientImage embedding current next :=
        criticalSequenceGraph_successor hZF hR hGraph
          hEmptyOmega hSuccessorOmega hSuccessor hCurrent hNext
      subst current
      rcases hAmbient with ⟨_, hImage⟩
      exact criticalPoint_mem_image embedding hElementary hTransitive
        (ZF.modelsKP hZF) hCritical hImage
    · intro predecessor hPredecessorOmega hPredecessorProperty successor hSuccessor
        current following next hCurrent hFollowing hNext
      obtain ⟨previous, hPreviousPair⟩ := (hDomain predecessor).mp hPredecessorOmega
      have hPreviousBelowCurrent : V.mem previous current :=
        hPredecessorProperty previous successor current hPreviousPair hSuccessor hCurrent
      have hSuccessorOmega : V.mem successor omega :=
        ((hOrbit.2.2 successor current).mp hCurrent).1
      have hFollowingOmega : V.mem following omega :=
        ((hOrbit.2.2 following next).mp hNext).1
      have hAmbientPrevious : AmbientImage embedding previous current :=
        criticalSequenceGraph_successor hZF hR hGraph
          hPredecessorOmega hSuccessorOmega hSuccessor hPreviousPair hCurrent
      have hAmbientCurrent : AmbientImage embedding current next :=
        criticalSequenceGraph_successor hZF hR hGraph
          hSuccessorOmega hFollowingOmega hFollowing hCurrent hNext
      rcases hAmbientPrevious with ⟨hCurrentC, hCurrentImage⟩
      rcases hAmbientCurrent with ⟨hNextC, hNextImage⟩
      exact (embedding.preserves_mem hCurrentImage hNextImage).mp hPreviousBelowCurrent
  intro index successor current next hSuccessor hCurrent hNext
  have hIndex : V.mem index omega := ((hOrbit.2.2 index current).mp hCurrent).1
  exact hAll index hIndex current successor next hCurrent hSuccessor hNext

theorem criticalSequenceGraph_memberSubset
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF) {X : ClassPart V} (hReplacement : ClassReplacement X)
    (embedding : VToMEmbedding V C hC) (hjX : X.Relates (AmbientImage embedding))
    (hElementary : embedding.Elementary)
    (hTransitive : ClassTransitive V C)
    {omega graph critical : V.Domain}
    (hCritical : ProtoOmegaHuge.IsCriticalPoint V C hC embedding critical)
    (hGraph : IsCriticalSequenceGraph hZF (AmbientImage embedding)
      critical omega graph) :
    ∀ index successor current next,
      V.SuccessorOf successor index →
      V.PairMember (criticalPairInterpretation hZF) index current graph →
      V.PairMember (criticalPairInterpretation hZF) successor next graph →
      V.MemberSubset current next := by
  let I := criticalPairInterpretation hZF
  have hOrbit :
      IsOmegaOrbitGraph I
        (CriticalStep hZF (AmbientImage embedding) critical) omega graph := hGraph
  intro index successor current next hSuccessor hCurrent hNext
  have hSuccessorOmega : V.mem successor omega :=
    ((hOrbit.2.2 successor next).mp hNext).1
  have hNextOrdinal : V.IsOrdinal next :=
    criticalSequenceGraph_value_isOrdinal hZF hReplacement embedding hjX
      hElementary hTransitive hCritical hGraph successor next hSuccessorOmega hNext
  have hCurrentNext : V.mem current next :=
    criticalSequenceGraph_strict hZF hReplacement embedding hjX hElementary
      hTransitive hCritical hGraph index successor current next
      hSuccessor hCurrent hNext
  intro value hValue
  exact hNextOrdinal.transitive current hCurrentNext value hValue

theorem criticalSequenceGraph_supremum
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF) {X : ClassPart V} (hReplacement : ClassReplacement X)
    (embedding : VToMEmbedding V C hC) (hjX : X.Relates (AmbientImage embedding))
    (hElementary : embedding.Elementary)
    (hTransitive : ClassTransitive V C)
    {omega graph critical : V.Domain}
    (hCritical : ProtoOmegaHuge.IsCriticalPoint V C hC embedding critical)
    (hGraph : IsCriticalSequenceGraph hZF (AmbientImage embedding)
      critical omega graph) :
    ∃ sourceRange supremum,
      V.IsRangeOf (criticalPairInterpretation hZF) sourceRange graph ∧
      V.IsUnionOf supremum sourceRange ∧
      IsCriticalClassSequence V C hC (criticalPairInterpretation hZF)
        embedding.relation omega graph critical supremum := by
  let I := criticalPairInterpretation hZF
  have hR : IsClassFunction (AmbientImage embedding) :=
    (VToMEmbedding.projectAmbient embedding).isFunction
  have hOperator :
      V.IsClassFunctionOnTransfiniteSequences I
        (CriticalStep hZF (AmbientImage embedding) critical) :=
    criticalStep_isClassFunctionOnTransfiniteSequences hZF hR critical
  have hOrbit :
      IsOmegaOrbitGraph I
        (CriticalStep hZF (AmbientImage embedding) critical) omega graph := hGraph
  have hSequence : V.IsSequenceOfLength I graph omega :=
    omegaOrbitGraph_isSequenceOfLength hZF hReplacement I
      (X.criticalOperator I hZF.1 hjX critical) hOperator hOrbit
  obtain ⟨sourceRange, hRange⟩ :=
    ZF.exists_range_of_setFunction hZF I hSequence.2.1 hSequence.2.2
  obtain ⟨supremum, hUnion⟩ := KP.exists_union (ZF.modelsKP hZF) sourceRange
  have hValues : ∀ index value, V.PairMember I index value graph →
      V.mem value supremum := by
    intro index value hPair
    have hIndex : V.mem index omega := ((hOrbit.2.2 index value).mp hPair).1
    obtain ⟨successor, hSuccessor, hSuccessorOmega⟩ := hOrbit.1.1.2 index hIndex
    obtain ⟨next, hNextPair⟩ := (hSequence.2.2 successor).mp hSuccessorOmega
    have hValueNext : V.mem value next :=
      criticalSequenceGraph_strict hZF hReplacement embedding hjX hElementary
        hTransitive hCritical hGraph index successor value next
        hSuccessor hPair hNextPair
    exact (hUnion value).mpr
      ⟨next, (hRange next).mpr ⟨successor, hNextPair⟩, hValueNext⟩
  exact ⟨sourceRange, supremum, hRange, hUnion,
    criticalClassSequence_of_graph hZF hReplacement embedding hjX hGraph hValues⟩

theorem criticalSequenceGraph_sameUnionMembers
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF) {X : ClassPart V} (hReplacement : ClassReplacement X)
    (embedding : VToMEmbedding V C hC) (hjX : X.Relates (AmbientImage embedding))
    (hElementary : embedding.Elementary)
    (hTargetZF : (Target V C hC).Models ZF)
    (hTransitive : ClassTransitive V C)
    {omega graph critical : V.Domain}
    (hCritical : ProtoOmegaHuge.IsCriticalPoint V C hC embedding critical)
    (hGraph : IsCriticalSequenceGraph hZF (AmbientImage embedding)
      critical omega graph) :
    ∃ sourceRange supremum sequenceImage imageRange,
      V.IsRangeOf (criticalPairInterpretation hZF) sourceRange graph ∧
      V.IsUnionOf supremum sourceRange ∧
      IsCriticalClassSequence V C hC (criticalPairInterpretation hZF)
        embedding.relation omega graph critical supremum ∧
      embedding.relation graph sequenceImage ∧
      embedding.relation sourceRange imageRange ∧
      (Target V C hC).IsRangeOf
        (kp_pair_l (ZF.modelsKP hTargetZF)) imageRange sequenceImage ∧
      SameUnionMembers V sourceRange imageRange.val ∧
      RelationFixesAt V C hC embedding.relation supremum := by
  let I := criticalPairInterpretation hZF
  let J := kp_pair_l (ZF.modelsKP hTargetZF)
  have hOrbit :
      IsOmegaOrbitGraph I
        (CriticalStep hZF (AmbientImage embedding) critical) omega graph := hGraph
  obtain ⟨sourceRange, supremum, hRange, hUnion, hClass⟩ :=
    criticalSequenceGraph_supremum hZF hReplacement embedding hjX hElementary
      hTransitive hCritical hGraph
  have hGrowing : ∀ index successor current next,
      V.SuccessorOf successor index →
      V.PairMember I index current graph →
      V.PairMember I successor next graph →
      V.MemberSubset current next :=
    criticalSequenceGraph_memberSubset hZF hReplacement embedding hjX hElementary
      hTransitive hCritical hGraph
  obtain ⟨hOmegaFixed, hNaturalsFixed⟩ :=
    OmegaFix.omega_and_naturals_fixed embedding hElementary hTransitive hZF hTargetZF
      (classSeparation_of_classReplacement hZF hReplacement) hjX hOrbit.1
  obtain ⟨omegaImage, hOmegaImage⟩ := embedding.isFunction.total omega
  obtain ⟨sequenceImage, hSequenceImage⟩ := embedding.isFunction.total graph
  obtain ⟨imageRange, hRangeImage⟩ := embedding.isFunction.total sourceRange
  obtain ⟨lambdaImage, hLambdaImage⟩ := embedding.isFunction.total supremum
  have hTargetRange : (Target V C hC).IsRangeOf J imageRange sequenceImage :=
    (rangeOf_iff_of_relation embedding hElementary I J
      hRangeImage hSequenceImage).mp hRange
  have hSame : SameUnionMembers V sourceRange imageRange.val :=
    sameUnionMembers_of_criticalSequence embedding hElementary hZF.1
      hTargetZF hTransitive I J hClass hOmegaImage hLambdaImage hSequenceImage
      hOmegaFixed hNaturalsFixed hRange hTargetRange hGrowing
  have hFixed : RelationFixesAt V C hC embedding.relation supremum :=
    criticalSequenceSupremum_fixed embedding hElementary hZF.1 hTargetZF
      hTransitive I J hClass hOmegaFixed hNaturalsFixed hRange hUnion hGrowing
  exact ⟨sourceRange, supremum, sequenceImage, imageRange, hRange, hUnion,
    hClass, hSequenceImage, hRangeImage, hTargetRange, hSame, hFixed⟩

theorem criticalOrbit_sameUnionMembers_exists
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF) {X : ClassPart V} (hReplacement : ClassReplacement X)
    (embedding : VToMEmbedding V C hC) (hjX : X.Relates (AmbientImage embedding))
    (hElementary : embedding.Elementary)
    (hTargetZF : (Target V C hC).Models ZF)
    (hTransitive : ClassTransitive V C)
    {omega critical : V.Domain}
    (hCritical : ProtoOmegaHuge.IsCriticalPoint V C hC embedding critical)
    (hOmega : V.IsOmega omega) :
    ∃ graph sourceRange supremum sequenceImage imageRange,
      IsCriticalSequenceGraph hZF (AmbientImage embedding) critical omega graph ∧
      V.IsRangeOf (criticalPairInterpretation hZF) sourceRange graph ∧
      V.IsUnionOf supremum sourceRange ∧
      IsCriticalClassSequence V C hC (criticalPairInterpretation hZF)
        embedding.relation omega graph critical supremum ∧
      embedding.relation graph sequenceImage ∧
      embedding.relation sourceRange imageRange ∧
      (Target V C hC).IsRangeOf
        (kp_pair_l (ZF.modelsKP hTargetZF)) imageRange sequenceImage ∧
      SameUnionMembers V sourceRange imageRange.val ∧
      RelationFixesAt V C hC embedding.relation supremum := by
  obtain ⟨graph, hGraph⟩ :=
    criticalSequenceGraph_exists_of_embedding hZF hReplacement embedding hjX critical hOmega
  obtain ⟨sourceRange, supremum, sequenceImage, imageRange, hRange, hUnion,
    hClass, hSequenceImage, hRangeImage, hTargetRange, hSame, hFixed⟩ :=
    criticalSequenceGraph_sameUnionMembers hZF hReplacement embedding hjX hElementary
      hTargetZF hTransitive hCritical hGraph
  exact ⟨graph, sourceRange, supremum, sequenceImage, imageRange, hGraph,
    hRange, hUnion, hClass, hSequenceImage, hRangeImage, hTargetRange,
    hSame, hFixed⟩

end Reinhardt.LargeCardinals.OrbitBridge
