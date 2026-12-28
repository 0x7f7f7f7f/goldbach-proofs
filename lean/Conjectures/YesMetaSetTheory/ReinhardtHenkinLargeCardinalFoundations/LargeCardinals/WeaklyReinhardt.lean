import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.SetTheory.RankRestriction
import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.SetTheory.EvenOrdinal

namespace Reinhardt.LargeCardinals

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
open Reinhardt.SetTheory

universe u

private noncomputable abbrev rankPairInterpretation {M : Structure.{u}} (hZF : M.Models ZF) :=
  kp_pair_l (ZF.modelsKP hZF)

def IsObjectOrdinalThree {M : Structure.{u}} (three two : M.Domain) : Prop :=
  M.IsOrdinalTwo two ∧ M.SuccessorOf three two

def IsObjectRangeOf {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M) (range sequence source : M.Domain) : Prop :=
  ∀ value, M.mem value range ↔
    ∃ index, M.mem index source ∧ M.PairMember I index value sequence

def IsSupremumOfFunctionRange {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M) (supremum sequence source : M.Domain) : Prop :=
  M.IsOrdinal supremum ∧
    ∃ range, IsObjectRangeOf I range sequence source ∧ M.IsUnionOf supremum range

def IsCriticalSequenceOn {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M)
    (omega sequence graph critical lambda : M.Domain) : Prop :=
  M.IsOmega omega ∧
    M.IsSetFunctionFromTo I sequence omega lambda ∧
    ∃ zero,
      M.mem zero omega ∧
      (∀ value, ¬ M.mem value zero) ∧
      M.PairMember I zero critical sequence ∧
      ∀ index successor current next,
        M.mem index omega →
        M.mem successor omega →
        M.SuccessorOf successor index →
        M.PairMember I index current sequence →
        M.PairMember I successor next sequence →
        Rd_entry_d current next graph

def H2 {M : Structure.{u}} (hZF : M.Models ZF) (lambda : M.Domain) : Prop :=
  ∃ (two height : M.Domain) (embedding : RankSelfEmbedding hZF height),
    M.IsOrdinalTwo two ∧
    M.IsLimitOrdinal lambda ∧
    M.MemberSubset embedding.omega lambda ∧
    M.IsOrdinalAddition (rankPairInterpretation hZF) height lambda two ∧
    IsNontrivialOn embedding.graph embedding.model.segment.carrier

def H3 {M : Structure.{u}} (hZF : M.Models ZF) (lambda : M.Domain) : Prop :=
  ∃ (two three height : M.Domain) (embedding : RankSelfEmbedding hZF height),
    M.IsOrdinalTwo two ∧
    IsObjectOrdinalThree three two ∧
    M.IsLimitOrdinal lambda ∧
    M.MemberSubset embedding.omega lambda ∧
    M.IsOrdinalAddition (rankPairInterpretation hZF) height lambda three ∧
    IsNontrivialOn embedding.graph embedding.model.segment.carrier

def W2 {M : Structure.{u}} (hZF : M.Models ZF) (lambda : M.Domain) : Prop :=
  ∃ (two height : M.Domain) (embedding : RankSelfEmbedding hZF height)
      (critical sequence : M.Domain),
    M.IsOrdinalTwo two ∧
    M.IsLimitOrdinal lambda ∧
    M.MemberSubset embedding.omega lambda ∧
    M.IsOrdinalAddition (rankPairInterpretation hZF) height lambda two ∧
    IsNontrivialOn embedding.graph embedding.model.segment.carrier ∧
    IsCriticalPointOn embedding.graph embedding.model.segment.carrier critical ∧
    IsCriticalSequenceOn (rankPairInterpretation hZF) embedding.omega sequence
      embedding.graph critical lambda ∧
    IsSupremumOfFunctionRange (rankPairInterpretation hZF) lambda sequence
      embedding.omega

def W3 {M : Structure.{u}} (hZF : M.Models ZF) (lambda : M.Domain) : Prop :=
  ∃ (two three height : M.Domain) (embedding : RankSelfEmbedding hZF height)
      (critical sequence : M.Domain),
    M.IsOrdinalTwo two ∧
    IsObjectOrdinalThree three two ∧
    M.IsLimitOrdinal lambda ∧
    M.MemberSubset embedding.omega lambda ∧
    M.IsOrdinalAddition (rankPairInterpretation hZF) height lambda three ∧
    IsNontrivialOn embedding.graph embedding.model.segment.carrier ∧
    IsCriticalPointOn embedding.graph embedding.model.segment.carrier critical ∧
    IsCriticalSequenceOn (rankPairInterpretation hZF) embedding.omega sequence
      embedding.graph critical lambda ∧
    IsSupremumOfFunctionRange (rankPairInterpretation hZF) lambda sequence
      embedding.omega

def W2At {M : Structure.{u}} (hZF : M.Models ZF)
    (critical lambda : M.Domain) : Prop :=
  ∃ (two height : M.Domain) (embedding : RankSelfEmbedding hZF height)
      (sequence : M.Domain),
    M.IsOrdinalTwo two ∧
    M.IsLimitOrdinal lambda ∧
    M.MemberSubset embedding.omega lambda ∧
    M.IsOrdinalAddition (rankPairInterpretation hZF) height lambda two ∧
    IsNontrivialOn embedding.graph embedding.model.segment.carrier ∧
    IsCriticalPointOn embedding.graph embedding.model.segment.carrier critical ∧
    IsCriticalSequenceOn (rankPairInterpretation hZF) embedding.omega sequence
      embedding.graph critical lambda ∧
    IsSupremumOfFunctionRange (rankPairInterpretation hZF) lambda sequence
      embedding.omega

def W3At {M : Structure.{u}} (hZF : M.Models ZF)
    (critical lambda : M.Domain) : Prop :=
  ∃ (two three height : M.Domain) (embedding : RankSelfEmbedding hZF height)
      (sequence : M.Domain),
    M.IsOrdinalTwo two ∧
    IsObjectOrdinalThree three two ∧
    M.IsLimitOrdinal lambda ∧
    M.MemberSubset embedding.omega lambda ∧
    M.IsOrdinalAddition (rankPairInterpretation hZF) height lambda three ∧
    IsNontrivialOn embedding.graph embedding.model.segment.carrier ∧
    IsCriticalPointOn embedding.graph embedding.model.segment.carrier critical ∧
    IsCriticalSequenceOn (rankPairInterpretation hZF) embedding.omega sequence
      embedding.graph critical lambda ∧
    IsSupremumOfFunctionRange (rankPairInterpretation hZF) lambda sequence
      embedding.omega

theorem W2.toH2 {M : Structure.{u}} (hZF : M.Models ZF)
    {lambda : M.Domain} (hW : W2 hZF lambda) : H2 hZF lambda := by
  rcases hW with
    ⟨two, height, embedding, critical, sequence, hTwo, hLimit, hOmega, hHeight,
      hNontrivial, hCritical, hSequence, hSupremum⟩
  exact ⟨two, height, embedding, hTwo, hLimit, hOmega, hHeight, hNontrivial⟩

theorem W3.toH3 {M : Structure.{u}} (hZF : M.Models ZF)
    {lambda : M.Domain} (hW : W3 hZF lambda) : H3 hZF lambda := by
  rcases hW with
    ⟨two, three, height, embedding, critical, sequence, hTwo, hThree, hLimit,
      hOmega, hHeight, hNontrivial, hCritical, hSequence, hSupremum⟩
  exact ⟨two, three, height, embedding, hTwo, hThree, hLimit, hOmega, hHeight,
    hNontrivial⟩

theorem W2At.toW2 {M : Structure.{u}} (hZF : M.Models ZF)
    {critical lambda : M.Domain} (hW : W2At hZF critical lambda) :
    W2 hZF lambda := by
  rcases hW with
    ⟨two, height, embedding, sequence, hTwo, hLimit, hOmega, hHeight,
      hNontrivial, hCritical, hSequence, hSupremum⟩
  exact ⟨two, height, embedding, critical, sequence, hTwo, hLimit, hOmega,
    hHeight, hNontrivial, hCritical, hSequence, hSupremum⟩

theorem W3At.toW3 {M : Structure.{u}} (hZF : M.Models ZF)
    {critical lambda : M.Domain} (hW : W3At hZF critical lambda) :
    W3 hZF lambda := by
  rcases hW with
    ⟨two, three, height, embedding, sequence, hTwo, hThree, hLimit, hOmega,
      hHeight, hNontrivial, hCritical, hSequence, hSupremum⟩
  exact ⟨two, three, height, embedding, critical, sequence, hTwo, hThree, hLimit,
    hOmega, hHeight, hNontrivial, hCritical, hSequence, hSupremum⟩

theorem W2At.toH2 {M : Structure.{u}} (hZF : M.Models ZF)
    {critical lambda : M.Domain} (hW : W2At hZF critical lambda) :
    H2 hZF lambda :=
  W2.toH2 hZF (W2At.toW2 hZF hW)

theorem W3At.toH3 {M : Structure.{u}} (hZF : M.Models ZF)
    {critical lambda : M.Domain} (hW : W3At hZF critical lambda) :
    H3 hZF lambda :=
  W3.toH3 hZF (W3At.toW3 hZF hW)

private theorem restrict_w3_data {M : Structure.{u}} (hZF : M.Models ZF)
    {lambda two three height3 critical sequence : M.Domain}
    (embedding : RankSelfEmbedding hZF height3)
    (hTwo : M.IsOrdinalTwo two)
    (hThree : IsObjectOrdinalThree three two)
    (hOmega : M.MemberSubset embedding.omega lambda)
    (hHeight3 :
      M.IsOrdinalAddition (rankPairInterpretation hZF) height3 lambda three)
    (hCritical : IsCriticalPointOn embedding.graph
      embedding.model.segment.carrier critical)
    (hSequence : IsCriticalSequenceOn (rankPairInterpretation hZF)
      embedding.omega sequence embedding.graph critical lambda)
    (hSupremum : IsSupremumOfFunctionRange (rankPairInterpretation hZF)
      lambda sequence embedding.omega) :
    ∃ (height2 : M.Domain) (restricted : RankSelfEmbedding hZF height2),
      M.IsOrdinalAddition (rankPairInterpretation hZF) height2 lambda two ∧
      M.MemberSubset restricted.omega lambda ∧
      IsNontrivialOn restricted.graph restricted.model.segment.carrier ∧
      IsCriticalPointOn restricted.graph restricted.model.segment.carrier critical ∧
      IsCriticalSequenceOn (rankPairInterpretation hZF) restricted.omega sequence
        restricted.graph critical lambda ∧
      IsSupremumOfFunctionRange (rankPairInterpretation hZF) lambda sequence
        restricted.omega := by
  let I := rankPairInterpretation hZF
  let K := ZF.modelsKP hZF
  obtain ⟨height2, hHeight2, hStep32⟩ :=
    (ZF.ordinalAddition_successor_iff hZF I (hTwo.isOrdinal K) hThree.2).mp hHeight3
  obtain ⟨one, hOne, hStep21Tail⟩ := hTwo
  obtain ⟨zeroTail, hZeroTail, hStep10Tail⟩ := hOne
  have hZeroOrdinal := Structure.IsOrdinal.of_no_members hZeroTail
  have hOneOrdinal := KP.successor_isOrdinal K hZeroOrdinal hStep10Tail
  obtain ⟨height1, hHeight1, hStep21⟩ :=
    (ZF.ordinalAddition_successor_iff hZF I hOneOrdinal hStep21Tail).mp hHeight2
  obtain ⟨height0, hHeight0, hStep10⟩ :=
    (ZF.ordinalAddition_successor_iff hZF I
      (Structure.IsOrdinal.of_no_members hZeroTail) hStep10Tail).mp hHeight1
  have hHeight0Eq := (ZF.ordinalAddition_zero_iff hZF I hZeroTail).mp hHeight0
  subst height0
  have hHeight2Ordinal := (RankSegment.ordinal hZF embedding.model.segment).mem
    hStep32.predecessor_mem
  have hLambdaMem := hHeight2Ordinal.transitive height1 hStep21.predecessor_mem
    lambda hStep10.predecessor_mem
  obtain ⟨carrier, hCarrier⟩ := ZF.v_exists_l I hZF hHeight2Ordinal
  let segment : RankSegment hZF height2 := ⟨carrier, hCarrier⟩
  obtain ⟨code, relation, hModel⟩ := RankSegment.membershipModel_exists hZF segment
    ⟨lambda, RankSegment.ordinal_mem hZF segment hLambdaMem⟩
  let lower : RankModel hZF height2 := ⟨segment, code, relation, hModel⟩
  obtain ⟨restricted, hRestrictedModel, hOmegaEq, hGraph⟩ :=
    RankSelfEmbedding.restrict_to_predecessor hZF embedding lower hStep32
  rw [← hRestrictedModel] at hGraph
  have hAgreement x y (hx : M.mem x restricted.model.segment.carrier) :
      Rd_entry_d x y restricted.graph ↔ Rd_entry_d x y embedding.graph :=
    (hGraph x y).trans (and_iff_right hx)
  rcases hSequence with
    ⟨hSequenceOmega, hFunction, zero, hZeroMem, hZeroEmpty, hInitial, hStep⟩
  have hLambdaCarrier : M.mem lambda restricted.model.segment.carrier :=
    RankSegment.ordinal_mem hZF restricted.model.segment hLambdaMem
  have hCriticalLambda : M.mem critical lambda :=
    hFunction.output_mem_of_pairMember hInitial
  have hCriticalCarrier :
      M.mem critical restricted.model.segment.carrier :=
    (RankSegment.transitive hZF restricted.model.segment) lambda hLambdaCarrier critical hCriticalLambda
  have hCriticalFixed : ∀ beta, M.mem beta critical →
      Rd_entry_d beta beta embedding.graph :=
    hCritical.2.2.1
  have hCriticalMoved :
      ¬ Rd_entry_d critical critical embedding.graph :=
    hCritical.2.2.2
  have hCriticalRestricted : IsCriticalPointOn restricted.graph
      restricted.model.segment.carrier critical := by
    refine ⟨hCriticalCarrier, hCritical.2.1, ?_, ?_⟩
    · intro beta hBeta
      have hBetaCarrier :
          M.mem beta restricted.model.segment.carrier :=
        (RankSegment.transitive hZF restricted.model.segment) critical hCriticalCarrier beta hBeta
      exact (hAgreement beta beta hBetaCarrier).mpr (hCriticalFixed beta hBeta)
    · intro hFixed
      exact hCriticalMoved ((hAgreement critical critical hCriticalCarrier).mp hFixed)
  have hNontrivialRestricted :
      IsNontrivialOn restricted.graph restricted.model.segment.carrier :=
    criticalPointOn_nontrivialFromTo hZF hCriticalRestricted
      restricted.graph_isSetInjection
  have hOmegaRestricted : M.MemberSubset restricted.omega lambda := by
    rw [hOmegaEq]
    exact hOmega
  have hSequenceRestricted : IsCriticalSequenceOn (rankPairInterpretation hZF)
      restricted.omega sequence restricted.graph critical lambda := by
    rw [hOmegaEq]
    refine ⟨hSequenceOmega, hFunction, zero, hZeroMem, hZeroEmpty, hInitial, ?_⟩
    intro index successor current next hIndex hSuccessor hStepRelation hCurrent hNext
    have hCurrentLambda : M.mem current lambda :=
      hFunction.output_mem_of_pairMember hCurrent
    have hCurrentCarrier :
        M.mem current restricted.model.segment.carrier :=
      (RankSegment.transitive hZF restricted.model.segment) lambda hLambdaCarrier current hCurrentLambda
    exact (hAgreement current next hCurrentCarrier).mpr
      (hStep index successor current next hIndex hSuccessor hStepRelation hCurrent hNext)
  have hSupremumRestricted : IsSupremumOfFunctionRange (rankPairInterpretation hZF)
      lambda sequence restricted.omega := by
    rw [hOmegaEq]
    exact hSupremum
  exact ⟨height2, restricted, hHeight2, hOmegaRestricted, hNontrivialRestricted,
    hCriticalRestricted, hSequenceRestricted, hSupremumRestricted⟩

theorem W3.toW2 {M : Structure.{u}} (hZF : M.Models ZF)
    {lambda : M.Domain} (hW : W3 hZF lambda) : W2 hZF lambda := by
  rcases hW with
    ⟨two, three, height3, embedding, critical, sequence, hTwo, hThree, hLimit,
      hOmega, hHeight3, hNontrivial, hCritical, hSequence, hSupremum⟩
  obtain ⟨height2, restricted, hHeight2, hOmegaRestricted, hNontrivialRestricted,
    hCriticalRestricted, hSequenceRestricted, hSupremumRestricted⟩ :=
    restrict_w3_data hZF embedding hTwo hThree hOmega hHeight3 hCritical
      hSequence hSupremum
  exact ⟨two, height2, restricted, critical, sequence, hTwo, hLimit,
    hOmegaRestricted, hHeight2, hNontrivialRestricted, hCriticalRestricted,
    hSequenceRestricted, hSupremumRestricted⟩

theorem W3At.toW2At {M : Structure.{u}} (hZF : M.Models ZF)
    {critical lambda : M.Domain} (hW : W3At hZF critical lambda) : W2At hZF critical lambda := by
  rcases hW with
    ⟨two, three, height3, embedding, sequence, hTwo, hThree, hLimit, hOmega,
      hHeight3, hNontrivial, hCritical, hSequence, hSupremum⟩
  obtain ⟨height2, restricted, hHeight2, hOmegaRestricted, hNontrivialRestricted,
    hCriticalRestricted, hSequenceRestricted, hSupremumRestricted⟩ :=
    restrict_w3_data hZF embedding hTwo hThree hOmega hHeight3 hCritical
      hSequence hSupremum
  exact ⟨two, height2, restricted, sequence, hTwo, hLimit, hOmegaRestricted,
    hHeight2, hNontrivialRestricted, hCriticalRestricted, hSequenceRestricted,
    hSupremumRestricted⟩

theorem W3At.toW2 {M : Structure.{u}} (hZF : M.Models ZF)
    {critical lambda : M.Domain} (hW : W3At hZF critical lambda) : W2 hZF lambda :=
  W2At.toW2 hZF
    (W3At.toW2At hZF hW)

end Reinhardt.LargeCardinals
