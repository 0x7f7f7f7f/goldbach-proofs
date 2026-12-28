import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.LargeCardinals.CriticalCardinal
import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.LargeCardinals.GraphPaddingShortClosure
import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.LargeCardinals.OmegaFix
import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.LargeCardinals.OrbitBridge

namespace Reinhardt.LargeCardinals.ProtoOmegaHugeEquivalence

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Reinhardt.SetTheory.NBG
open Reinhardt.LargeCardinals.ProtoOmegaHuge
open Reinhardt.LargeCardinals.ProtoOmegaHugeSupremum
open Reinhardt.LargeCardinals.OrbitBridge
open Reinhardt.LargeCardinals.CriticalCardinal
open Reinhardt.LargeCardinals.OrdinalTransport
open Reinhardt.LargeCardinals.OmegaFix
open Reinhardt.LargeCardinals.ClosureCardinals.ShortClosure

universe u

theorem relationFixesAt_mem_class
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    {value : V.Domain}
    (hFixed : RelationFixesAt V C hC embedding.relation value) :
    C value := by
  obtain ⟨image, hImage⟩ := embedding.isFunction.total value
  have hImageVal : image.val = value := hFixed image hImage
  rw [← hImageVal]
  exact image.property

theorem criticalSequenceGraph_range_isOrdinal
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF) {X : ClassPart V} (hReplacement : ClassReplacement X)
    (embedding : VToMEmbedding V C hC) (hjX : X.Relates (AmbientImage embedding))
    (hElementary : embedding.Elementary)
    (hTransitive : ClassTransitive V C)
    {omega graph critical sourceRange : V.Domain}
    (hCritical : ProtoOmegaHuge.IsCriticalPoint V C hC embedding critical)
    (hGraph : IsCriticalSequenceGraph hZF (AmbientImage embedding)
      critical omega graph)
    (hRange : V.IsRangeOf (criticalPairInterpretation hZF) sourceRange graph) :
    ∀ value, V.mem value sourceRange → V.IsOrdinal value := by
  let I := criticalPairInterpretation hZF
  have hOrbit :
      IsOmegaOrbitGraph I (CriticalStep hZF (AmbientImage embedding) critical)
        omega graph := hGraph
  intro value hValue
  obtain ⟨index, hPair⟩ := (hRange value).mp hValue
  have hIndex : V.mem index omega := ((hOrbit.2.2 index value).mp hPair).1
  exact criticalSequenceGraph_value_isOrdinal hZF hReplacement embedding hjX
    hElementary hTransitive hCritical hGraph index value hIndex hPair

theorem criticalSequenceGraph_value_mem_supremum
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF) {X : ClassPart V} (hReplacement : ClassReplacement X)
    (embedding : VToMEmbedding V C hC) (hjX : X.Relates (AmbientImage embedding))
    (hElementary : embedding.Elementary)
    (hTransitive : ClassTransitive V C)
    {omega graph critical sourceRange supremum : V.Domain}
    (hCritical : ProtoOmegaHuge.IsCriticalPoint V C hC embedding critical)
    (hGraph : IsCriticalSequenceGraph hZF (AmbientImage embedding)
      critical omega graph)
    (hRange : V.IsRangeOf (criticalPairInterpretation hZF) sourceRange graph)
    (hUnion : V.IsUnionOf supremum sourceRange) :
    ∀ index value,
      V.mem index omega →
      V.PairMember (criticalPairInterpretation hZF) index value graph →
      V.mem value supremum := by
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
  have hDomain : V.IsDomainOf I omega graph :=
    omegaOrbitGraph_isDomainOf hZF hReplacement I
      (X.criticalOperator I hZF.1 hjX critical) hOperator hOrbit
  intro index value hIndex hPair
  obtain ⟨successor, hSuccessor, hSuccessorOmega⟩ := hOrbit.1.1.2 index hIndex
  obtain ⟨next, hNextPair⟩ := (hDomain successor).mp hSuccessorOmega
  have hValueNext : V.mem value next :=
    criticalSequenceGraph_strict hZF hReplacement embedding hjX hElementary
      hTransitive hCritical hGraph index successor value next
      hSuccessor hPair hNextPair
  exact (hUnion value).mpr
    ⟨next, (hRange next).mpr ⟨successor, hNextPair⟩, hValueNext⟩

theorem criticalSequenceGraph_value_isCardinal_of_below
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF) {X : ClassPart V} (hReplacement : ClassReplacement X)
    (embedding : VToMEmbedding V C hC) (hjX : X.Relates (AmbientImage embedding))
    (hElementary : embedding.Elementary)
    (hTargetZF : (Target V C hC).Models ZF)
    (hTransitive : ClassTransitive V C)
    {omega graph critical theta : V.Domain}
    (hCritical : ProtoOmegaHuge.IsCriticalPoint V C hC embedding critical)
    (hGraph : IsCriticalSequenceGraph hZF (AmbientImage embedding)
      critical omega graph)
    (hThetaOrdinal : V.IsOrdinal theta)
    (hThetaC : C theta)
    (hClosure : ExternalFunctionClosure V C
      (criticalPairInterpretation hZF) theta)
    (hBelow : ∀ index value,
      V.mem index omega →
      V.PairMember (criticalPairInterpretation hZF) index value graph →
      V.mem value theta) :
    ∀ index value,
      V.mem index omega →
      V.PairMember (criticalPairInterpretation hZF) index value graph →
      V.IsCardinal (criticalPairInterpretation hZF) value := by
  let I := criticalPairInterpretation hZF
  let J := kp_pair_l (ZF.modelsKP hTargetZF)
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
    ∀ value, V.PairMember I index value graph → V.IsCardinal I value
  obtain ⟨propertySet, hPropertySet⟩ :=
    classSeparationOn hZF hReplacement omega property (by
      apply X.congr (X.all (n := 1) (X.imp (X.entry I graph 1 0) (X.cardinal I hZF.1 0)))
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
      exact critical_isCardinal I J (ZF.modelsKP hZF) hTargetZF hTransitive
        hElementary hCritical
    · intro predecessor hPredecessorOmega hPredecessorProperty successor hSuccessor
        value hValue
      have hSuccessorOmega : V.mem successor omega :=
        ((hOrbit.2.2 successor value).mp hValue).1
      obtain ⟨current, hCurrentPair⟩ := (hDomain predecessor).mp hPredecessorOmega
      have hCurrentCardinal : V.IsCardinal I current :=
        hPredecessorProperty current hCurrentPair
      have hAmbient : AmbientImage embedding current value :=
        criticalSequenceGraph_successor hZF hR hGraph hPredecessorOmega
          hSuccessorOmega hSuccessor hCurrentPair hValue
      rcases hAmbient with ⟨hValueC, hImage⟩
      have hValueTheta : V.mem value theta :=
        hBelow successor value hSuccessorOmega hValue
      have hTargetCardinal :
          (Target V C hC).IsCardinal J ⟨value, hValueC⟩ :=
        (isCardinal_iff_of_relation embedding hElementary hZF.1 hTargetZF.1
          I J hImage).mp hCurrentCardinal
      refine ⟨hThetaOrdinal.mem hValueTheta, ?_⟩
      intro beta hBeta hBetaEquinumerous
      have hBetaTheta : V.mem beta theta :=
        hThetaOrdinal.transitive value hValueTheta beta hBeta
      have hBetaC : C beta := hTransitive beta theta hThetaC hBetaTheta
      have hBetaTarget :
          (Target V C hC).mem ⟨beta, hBetaC⟩ ⟨value, hValueC⟩ := hBeta
      have hTargetEquinumerous :
          (Target V C hC).Equinumerous J ⟨beta, hBetaC⟩ ⟨value, hValueC⟩ :=
        (equinumerous_classStructure_iff_of_below hZF hTargetZF hTransitive
          hThetaOrdinal hThetaC hClosure hBetaTheta hValueTheta).mpr
          hBetaEquinumerous
      exact hTargetCardinal.2 ⟨beta, hBetaC⟩ hBetaTarget hTargetEquinumerous
  intro index value hIndex hPair
  exact hAll index hIndex value hPair

theorem criticalSequenceGraph_range_isCardinal_of_below
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF) {X : ClassPart V} (hReplacement : ClassReplacement X)
    (embedding : VToMEmbedding V C hC) (hjX : X.Relates (AmbientImage embedding))
    (hElementary : embedding.Elementary)
    (hTargetZF : (Target V C hC).Models ZF)
    (hTransitive : ClassTransitive V C)
    {omega graph critical theta sourceRange : V.Domain}
    (hCritical : ProtoOmegaHuge.IsCriticalPoint V C hC embedding critical)
    (hGraph : IsCriticalSequenceGraph hZF (AmbientImage embedding)
      critical omega graph)
    (hThetaOrdinal : V.IsOrdinal theta)
    (hThetaC : C theta)
    (hClosure : ExternalFunctionClosure V C
      (criticalPairInterpretation hZF) theta)
    (hRange : V.IsRangeOf (criticalPairInterpretation hZF) sourceRange graph)
    (hBelow : ∀ index value,
      V.mem index omega →
      V.PairMember (criticalPairInterpretation hZF) index value graph →
      V.mem value theta) :
    ∀ value, V.mem value sourceRange →
      V.IsCardinal (criticalPairInterpretation hZF) value := by
  let I := criticalPairInterpretation hZF
  have hOrbit :
      IsOmegaOrbitGraph I (CriticalStep hZF (AmbientImage embedding) critical)
        omega graph := hGraph
  intro value hValue
  obtain ⟨index, hPair⟩ := (hRange value).mp hValue
  have hIndex : V.mem index omega := ((hOrbit.2.2 index value).mp hPair).1
  exact criticalSequenceGraph_value_isCardinal_of_below hZF hReplacement embedding hjX
    hElementary hTargetZF hTransitive hCritical hGraph hThetaOrdinal hThetaC
    hClosure hBelow index value hIndex hPair

def CriticalSequenceSupremumClosureWitness
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF)
    (embedding : VToMEmbedding V C hC)
    (critical supremum : V.Domain) : Prop :=
  ClassTransitive V C ∧
    (ClassStructure V C hC).Models ZF ∧
    embedding.Elementary ∧
    ProtoOmegaHuge.IsCriticalPoint V C hC embedding critical ∧
    (∃ omega graph sourceRange,
      IsCriticalSequenceGraph hZF (AmbientImage embedding)
        critical omega graph ∧
      V.IsRangeOf (criticalPairInterpretation hZF) sourceRange graph ∧
      V.IsUnionOf supremum sourceRange) ∧
    ExternalFunctionClosure V C (criticalPairInterpretation hZF) supremum

def CriticalSequenceSupremumClosureAt
    {V : Structure.{u}} (X : ClassPart V) (hZF : V.Models ZF) (critical : V.Domain) : Prop :=
  ∃ (C : Class V) (hC : ∃ value, C value)
      (embedding : VToMEmbedding V C hC) (supremum : V.Domain),
    X.Contains C ∧ X.Relates (AmbientImage embedding) ∧
      CriticalSequenceSupremumClosureWitness hZF embedding critical supremum

theorem criticalSequenceGraph_exists_of_protoOmegaHugeWitness
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF) {X : ClassPart V} (hReplacement : ClassReplacement X)
    (embedding : VToMEmbedding V C hC) (hjX : X.Relates (AmbientImage embedding))
    {critical fixed : V.Domain}
    (hProto : ProtoOmegaHugeWitness V C hC (criticalPairInterpretation hZF)
      embedding critical fixed) :
    ∃ omega graph sourceRange,
      IsCriticalSequenceGraph hZF (AmbientImage embedding)
        critical omega graph ∧
      V.IsRangeOf (criticalPairInterpretation hZF) sourceRange graph ∧
      V.IsUnionOf fixed sourceRange := by
  let I := criticalPairInterpretation hZF
  have hTransitive : ClassTransitive V C := hProto.1
  have hTargetZF : (Target V C hC).Models ZF := hProto.2.1
  have hElementary : embedding.Elementary := hProto.2.2.1
  have hCritical : ProtoOmegaHuge.IsCriticalPoint V C hC embedding critical :=
    hProto.2.2.2.1
  have hLeast : IsLeastFixedCardinalAbove V C hC I embedding.relation
      critical fixed := hProto.2.2.2.2.1
  have hClosure : ExternalFunctionClosure V C I fixed := hProto.2.2.2.2.2
  have hSeparation : ClassSeparation X :=
    classSeparation_of_classReplacement hZF hReplacement
  obtain ⟨omega, hOmega⟩ := ZF.exists_omega hZF
  obtain ⟨graph, sourceRange, supremum, _, _, hGraph, hRange, hUnion,
      hClass, _, _, _, _, hSupFixed⟩ :=
    criticalOrbit_sameUnionMembers_exists hZF hReplacement embedding hjX hElementary
      hTargetZF hTransitive hCritical hOmega
  have hBelow : ∀ index value,
      V.mem index omega → V.PairMember I index value graph → V.mem value fixed :=
    criticalSequence_mem_fixed embedding I hSeparation hZF.1 hClass
      hLeast.2.1 hLeast.2.2.1
  have hFixedC : C fixed := relationFixesAt_mem_class embedding hLeast.2.2.1
  have hRangeCardinal : ∀ value, V.mem value sourceRange → V.IsCardinal I value :=
    criticalSequenceGraph_range_isCardinal_of_below hZF hReplacement embedding hjX
      hElementary hTargetZF hTransitive hCritical hGraph hLeast.1.1 hFixedC
      hClosure hRange hBelow
  obtain ⟨zero, hZeroOmega, _, hInitial⟩ := criticalSequenceGraph_zero hZF hGraph
  have hCriticalSupremum : V.mem critical supremum :=
    criticalSequenceGraph_value_mem_supremum hZF hReplacement embedding hjX
      hElementary hTransitive hCritical hGraph hRange hUnion
      zero critical hZeroOmega hInitial
  have hLeastSupremum :
      IsLeastFixedCardinalAbove V C hC I embedding.relation critical supremum :=
    criticalSequenceSupremum_isLeastFixedCardinal embedding I hZF hSeparation
      hClass hRange hUnion hRangeCardinal hCriticalSupremum hSupFixed
  have hSubset : V.MemberSubset supremum fixed :=
    supremum_subset_fixed embedding I hSeparation hZF.1 hClass hLeast.2.1
      hLeast.2.2.1 hLeast.1.1 hRange hUnion
  have hSupremumEq : supremum = fixed :=
    supremum_eq_leastFixedCardinal_of_fixed I embedding.relation
      (ZF.modelsKP hZF) hLeastSupremum.1 hCriticalSupremum hSupFixed
      hSubset hLeast
  refine ⟨omega, graph, sourceRange, hGraph, hRange, ?_⟩
  rw [← hSupremumEq]
  exact hUnion

theorem criticalSequenceSupremumClosureWitness_of_protoOmegaHugeWitness
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF) {X : ClassPart V} (hReplacement : ClassReplacement X)
    (embedding : VToMEmbedding V C hC) (hjX : X.Relates (AmbientImage embedding))
    {critical fixed : V.Domain}
    (hProto : ProtoOmegaHugeWitness V C hC (criticalPairInterpretation hZF)
      embedding critical fixed) :
    CriticalSequenceSupremumClosureWitness hZF embedding critical fixed := by
  obtain ⟨omega, graph, sourceRange, hGraph, hRange, hUnion⟩ :=
    criticalSequenceGraph_exists_of_protoOmegaHugeWitness hZF hReplacement
      embedding hjX hProto
  exact ⟨hProto.1, hProto.2.1, hProto.2.2.1, hProto.2.2.2.1,
    ⟨omega, graph, sourceRange, hGraph, hRange, hUnion⟩,
    hProto.2.2.2.2.2⟩

theorem protoOmegaHugeWitness_of_criticalSequenceSupremumClosureWitness
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hZF : V.Models ZF) {X : ClassPart V} (hReplacement : ClassReplacement X)
    (embedding : VToMEmbedding V C hC) (hjX : X.Relates (AmbientImage embedding))
    {critical supremum : V.Domain}
    (hClosureWitness :
      CriticalSequenceSupremumClosureWitness hZF embedding critical supremum) :
    ProtoOmegaHugeWitness V C hC (criticalPairInterpretation hZF)
      embedding critical supremum := by
  let I := criticalPairInterpretation hZF
  let J := kp_pair_l (ZF.modelsKP hClosureWitness.2.1)
  rcases hClosureWitness with
    ⟨hTransitive, hTargetZF, hElementary, hCritical,
      ⟨omega, graph, sourceRange, hGraph, hRange, hUnion⟩, hClosure⟩
  have hSeparation : ClassSeparation X :=
    classSeparation_of_classReplacement hZF hReplacement
  have hR : IsClassFunction (AmbientImage embedding) :=
    (VToMEmbedding.projectAmbient embedding).isFunction
  have hOperator :
      V.IsClassFunctionOnTransfiniteSequences I
        (CriticalStep hZF (AmbientImage embedding) critical) :=
    criticalStep_isClassFunctionOnTransfiniteSequences hZF hR critical
  have hOrbit :
      IsOmegaOrbitGraph I
        (CriticalStep hZF (AmbientImage embedding) critical) omega graph := hGraph
  have hValuesBelow : ∀ index value,
      V.mem index omega → V.PairMember I index value graph →
      V.mem value supremum :=
    criticalSequenceGraph_value_mem_supremum hZF hReplacement embedding hjX
      hElementary hTransitive hCritical hGraph hRange hUnion
  have hClass :
      IsCriticalClassSequence V C hC I embedding.relation
        omega graph critical supremum :=
    criticalClassSequence_of_graph hZF hReplacement embedding hjX hGraph fun index value hPair =>
      hValuesBelow index value ((hOrbit.2.2 index value).mp hPair).1 hPair
  obtain ⟨hOmegaFixed, hNaturalsFixed⟩ :=
    omega_and_naturals_fixed embedding hElementary hTransitive hZF hTargetZF
      hSeparation hjX hOrbit.1
  have hGrowing : ∀ index successor current next,
      V.SuccessorOf successor index →
      V.PairMember I index current graph →
      V.PairMember I successor next graph →
      V.MemberSubset current next :=
    criticalSequenceGraph_memberSubset hZF hReplacement embedding hjX hElementary
      hTransitive hCritical hGraph
  have hSupremumFixed :
      RelationFixesAt V C hC embedding.relation supremum :=
    criticalSequenceSupremum_fixed embedding hElementary hZF.1 hTargetZF
      hTransitive I J hClass hOmegaFixed hNaturalsFixed hRange hUnion hGrowing
  have hRangeOrdinal : ∀ value, V.mem value sourceRange → V.IsOrdinal value :=
    criticalSequenceGraph_range_isOrdinal hZF hReplacement embedding hjX hElementary
      hTransitive hCritical hGraph hRange
  have hSupremumOrdinal : V.IsOrdinal supremum :=
    Structure.IsOrdinal.of_union (ZF.modelsKP hZF) hUnion hRangeOrdinal
  have hSupremumC : C supremum :=
    relationFixesAt_mem_class embedding hSupremumFixed
  have hRangeCardinal : ∀ value, V.mem value sourceRange → V.IsCardinal I value :=
    criticalSequenceGraph_range_isCardinal_of_below hZF hReplacement embedding hjX
      hElementary hTargetZF hTransitive hCritical hGraph hSupremumOrdinal
      hSupremumC hClosure hRange hValuesBelow
  obtain ⟨zero, hZeroOmega, _, hInitial⟩ := criticalSequenceGraph_zero hZF hGraph
  have hCriticalSupremum : V.mem critical supremum :=
    hValuesBelow zero critical hZeroOmega hInitial
  have hLeast :
      IsLeastFixedCardinalAbove V C hC I embedding.relation critical supremum :=
    criticalSequenceSupremum_isLeastFixedCardinal embedding I hZF hSeparation
      hClass hRange hUnion hRangeCardinal hCriticalSupremum hSupremumFixed
  exact ⟨hTransitive, hTargetZF, hElementary, hCritical, hLeast, hClosure⟩

theorem protoOmegaHugeAt_iff_criticalSequenceSupremumClosureAt
    {V : Structure.{u}} (hZF : V.Models ZF)
    {X : ClassPart V} (hReplacement : ClassReplacement X) (critical : V.Domain) :
    ProtoOmegaHugeAt X (criticalPairInterpretation hZF) critical ↔
      CriticalSequenceSupremumClosureAt X hZF critical := by
  constructor
  · rintro ⟨C, hC, embedding, fixed, hcX, hjX, hProto⟩
    exact ⟨C, hC, embedding, fixed, hcX, hjX,
      criticalSequenceSupremumClosureWitness_of_protoOmegaHugeWitness
        hZF hReplacement embedding hjX hProto⟩
  · rintro ⟨C, hC, embedding, supremum, hcX, hjX, hClosureWitness⟩
    exact ⟨C, hC, embedding, supremum, hcX, hjX,
      protoOmegaHugeWitness_of_criticalSequenceSupremumClosureWitness
        hZF hReplacement embedding hjX hClosureWitness⟩

end Reinhardt.LargeCardinals.ProtoOmegaHugeEquivalence
