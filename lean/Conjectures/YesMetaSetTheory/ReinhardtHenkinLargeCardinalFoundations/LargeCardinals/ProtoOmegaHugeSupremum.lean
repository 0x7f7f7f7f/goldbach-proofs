import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.LargeCardinals.ProtoOmegaHuge
import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.SetTheory.NBG.ClassRecursion

namespace Reinhardt.LargeCardinals.ProtoOmegaHugeSupremum

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open Reinhardt.SetTheory.NBG
open Reinhardt.LargeCardinals.ProtoOmegaHuge

universe u

abbrev Target
    (V : Structure.{u}) (C : Class V) (hC : ∃ value, C value) : Structure.{u} :=
  ClassStructure V C hC

private def anchoredEnv {S : Structure.{u}} (anchor : S.Domain) : Env S 0 where
  bound := Fin.elim0
  free := fun _ => anchor

private theorem anchoredEnvRel {S : Structure.{u}} {T : Structure.{u}}
    (embedding : ClassEmbedding S T) {source : S.Domain} {target : T.Domain}
    (hSource : embedding.relation source target) :
    EnvRel embedding (anchoredEnv source) (anchoredEnv target) :=
  ⟨fun index => Fin.elim0 index, fun _ => hSource⟩

def RelationStepAt
    (V : Structure.{u}) (C : Class V) (hC : ∃ value, C value)
    (relation : ClassRelation V (Target V C hC))
    (current next : V.Domain) : Prop :=
  ∃ moved : (Target V C hC).Domain,
    relation current moved ∧ moved.val = next

def IsCriticalClassSequence
    (V : Structure.{u}) (C : Class V) (hC : ∃ value, C value)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    (relation : ClassRelation V (Target V C hC))
    (omega sequence critical lambda : V.Domain) : Prop :=
  V.IsOmega omega ∧
    V.IsSetFunctionFromTo I sequence omega lambda ∧
    ∃ zero,
      V.mem zero omega ∧
      (∀ value, ¬ V.mem value zero) ∧
      V.PairMember I zero critical sequence ∧
      ∀ index successor current next,
        V.mem index omega →
        V.mem successor omega →
        V.SuccessorOf successor index →
        V.PairMember I index current sequence →
        V.PairMember I successor next sequence →
        RelationStepAt V C hC relation current next

def FixesAllNaturals
    (V : Structure.{u}) (C : Class V) (hC : ∃ value, C value)
    (relation : ClassRelation V (Target V C hC)) (omega : V.Domain) : Prop :=
  ∀ natural, V.mem natural omega →
    RelationFixesAt V C hC relation natural

def SameUnionMembers (V : Structure.{u}) (left right : V.Domain) : Prop :=
  ∀ value,
    (∃ member, V.mem member left ∧ V.mem value member) ↔
      (∃ member, V.mem member right ∧ V.mem value member)

def IsTailEntry
    (V : Structure.{u}) (C : Class V) (hC : ∃ value, C value)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    (omega sequence : V.Domain)
    (index output : (Target V C hC).Domain) : Prop :=
  ∃ sourceIndex successor current next,
    sourceIndex = index.val ∧
    V.mem sourceIndex omega ∧
    V.SuccessorOf successor sourceIndex ∧
    V.PairMember I sourceIndex current sequence ∧
    V.PairMember I successor next sequence ∧
    output.val = next

def IsLeastFixedOrdinalAbove
    (V : Structure.{u}) (C : Class V) (hC : ∃ value, C value)
    (relation : ClassRelation V (Target V C hC))
    (critical fixed : V.Domain) : Prop :=
  V.IsOrdinal fixed ∧
    V.mem critical fixed ∧
    RelationFixesAt V C hC relation fixed ∧
    ∀ candidate,
      V.IsOrdinal candidate →
      V.mem critical candidate →
      RelationFixesAt V C hC relation candidate →
      candidate = fixed ∨ V.mem fixed candidate

theorem pairMember_iff_of_relation
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hElementary : embedding.Elementary)
    {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation V)
    (J : 𝒞.Interpretation (Target V C hC))
    {left right relation : V.Domain}
    {leftImage rightImage relationImage : (Target V C hC).Domain}
    (hLeft : embedding.relation left leftImage)
    (hRight : embedding.relation right rightImage)
    (hRelation : embedding.relation relation relationImage) :
    V.PairMember I left right relation ↔
      (Target V C hC).PairMember J leftImage rightImage relationImage := by
  let sourceEnv := anchoredEnv left
  let targetEnv := anchoredEnv leftImage
  have hEnv : EnvRel embedding
      (((sourceEnv.push left).push right).push relation)
      (((targetEnv.push leftImage).push rightImage).push relationImage) :=
    (((anchoredEnvRel embedding hLeft).push hLeft).push hRight).push hRelation
  have hFormula :=
    hElementary
      (Formula.orderedPairMem 𝒞 (.bound 2) (.bound 1) (.bound 0))
      (((sourceEnv.push left).push right).push relation)
      (((targetEnv.push leftImage).push rightImage).push relationImage)
      hEnv
  simpa only [Formula.satisfies_orderedPairMem_iff I,
    Formula.satisfies_orderedPairMem_iff J,
    Term.eval_bound_zero_push, Term.eval_bound_one_push,
    Term.eval_bound_two_push] using hFormula

theorem rangeOf_iff_of_relation
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hElementary : embedding.Elementary)
    {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation V)
    (J : 𝒞.Interpretation (Target V C hC))
    {range relation : V.Domain}
    {rangeImage relationImage : (Target V C hC).Domain}
    (hRange : embedding.relation range rangeImage)
    (hRelation : embedding.relation relation relationImage) :
    V.IsRangeOf I range relation ↔
      (Target V C hC).IsRangeOf J rangeImage relationImage := by
  let sourceEnv := anchoredEnv range
  let targetEnv := anchoredEnv rangeImage
  have hEnv : EnvRel embedding
      ((sourceEnv.push range).push relation)
      ((targetEnv.push rangeImage).push relationImage) :=
    ((anchoredEnvRel embedding hRange).push hRange).push hRelation
  have hFormula :=
    hElementary
      (Formula.isRange 𝒞 (.bound 1) (.bound 0))
      ((sourceEnv.push range).push relation)
      ((targetEnv.push rangeImage).push relationImage)
      hEnv
  simpa only [Formula.satisfies_isRange_iff I,
    Formula.satisfies_isRange_iff J,
    Term.eval_bound_zero_push, Term.eval_bound_one_push] using hFormula

theorem unionOf_iff_of_relation
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hElementary : embedding.Elementary)
    {union family : V.Domain}
    {unionImage familyImage : (Target V C hC).Domain}
    (hUnion : embedding.relation union unionImage)
    (hFamily : embedding.relation family familyImage) :
    V.IsUnionOf union family ↔
      (Target V C hC).IsUnionOf unionImage familyImage := by
  let sourceEnv := anchoredEnv union
  let targetEnv := anchoredEnv unionImage
  have hEnv : EnvRel embedding
      ((sourceEnv.push union).push family)
      ((targetEnv.push unionImage).push familyImage) :=
    ((anchoredEnvRel embedding hUnion).push hUnion).push hFamily
  have hFormula :=
    hElementary
      (Formula.isUnion (.bound 1) (.bound 0))
      ((sourceEnv.push union).push family)
      ((targetEnv.push unionImage).push familyImage)
      hEnv
  simpa only [Formula.satisfies_isUnion_iff,
    Term.eval_bound_zero_push, Term.eval_bound_one_push] using hFormula

theorem setFunctionFromTo_iff_of_relation
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hElementary : embedding.Elementary)
    (hExtV : Extensional V)
    (hTargetZF : (Target V C hC).Models ZF)
    {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation V)
    (J : 𝒞.Interpretation (Target V C hC))
    {function source target : V.Domain}
    {functionImage sourceImage targetImage : (Target V C hC).Domain}
    (hFunction : embedding.relation function functionImage)
    (hSource : embedding.relation source sourceImage)
    (hTarget : embedding.relation target targetImage) :
    V.IsSetFunctionFromTo I function source target ↔
      (Target V C hC).IsSetFunctionFromTo J functionImage sourceImage targetImage := by
  let sourceEnv := anchoredEnv function
  let targetEnv := anchoredEnv functionImage
  have hEnv : EnvRel embedding
      (((sourceEnv.push function).push source).push target)
      (((targetEnv.push functionImage).push sourceImage).push targetImage) :=
    (((anchoredEnvRel embedding hFunction).push hFunction).push hSource).push hTarget
  have hFormula :=
    hElementary
      (Formula.isFunctionFromTo 𝒞 (.bound 2) (.bound 1) (.bound 0))
      (((sourceEnv.push function).push source).push target)
      (((targetEnv.push functionImage).push sourceImage).push targetImage)
      hEnv
  simpa only [Formula.satisfies_isFunctionFromTo_iff I hExtV,
    Formula.satisfies_isFunctionFromTo_iff J hTargetZF.1,
    Term.eval_bound_zero_push, Term.eval_bound_one_push,
    Term.eval_bound_two_push] using hFormula

theorem omega_iff_of_relation
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hElementary : embedding.Elementary)
    {omega : V.Domain}
    {omegaImage : (Target V C hC).Domain}
    (hOmega : embedding.relation omega omegaImage) :
    V.IsOmega omega ↔ (Target V C hC).IsOmega omegaImage := by
  let sourceEnv := anchoredEnv omega
  let targetEnv := anchoredEnv omegaImage
  have hEnv : EnvRel embedding (sourceEnv.push omega) (targetEnv.push omegaImage) :=
    (anchoredEnvRel embedding hOmega).push hOmega
  have hFormula :=
    hElementary (Formula.isOmega (.bound 0))
      (sourceEnv.push omega) (targetEnv.push omegaImage) hEnv
  simpa only [Formula.satisfies_isOmega_iff,
    Term.eval_bound_zero_push] using hFormula

theorem target_union_iff_ambient
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hTransitive : ClassTransitive V C)
    {union family : (Target V C hC).Domain}
    (hUnion : (Target V C hC).IsUnionOf union family) :
    ∀ value : V.Domain,
      V.mem value union.val ↔
        ∃ member : V.Domain, V.mem member family.val ∧ V.mem value member := by
  intro value
  constructor
  · intro hValue
    have hValueC : C value := hTransitive value union.val union.property hValue
    obtain ⟨member, hMember, hValueMember⟩ := (hUnion ⟨value, hValueC⟩).mp hValue
    exact ⟨member.val, hMember, hValueMember⟩
  · rintro ⟨member, hMember, hValueMember⟩
    have hMemberC : C member := hTransitive member family.val family.property hMember
    have hValueC : C value := hTransitive value member hMemberC hValueMember
    exact (hUnion ⟨value, hValueC⟩).mpr ⟨⟨member, hMemberC⟩, hMember, hValueMember⟩

theorem target_range_iff_ambient
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hTransitive : ClassTransitive V C)
    {𝒞 : OrderedPairConvention}
    (J : 𝒞.Interpretation (Target V C hC))
    {range graph : (Target V C hC).Domain}
    (hRange : (Target V C hC).IsRangeOf J range graph) :
    ∀ value : V.Domain,
      V.mem value range.val ↔
        ∃ index output : (Target V C hC).Domain,
          (Target V C hC).PairMember J index output graph ∧ value = output.val := by
  intro value
  constructor
  · intro hValue
    have hValueC : C value := hTransitive value range.val range.property hValue
    obtain ⟨index, hPair⟩ := (hRange ⟨value, hValueC⟩).mp hValue
    exact ⟨index, ⟨value, hValueC⟩, hPair, rfl⟩
  · rintro ⟨index, output, hPair, rfl⟩
    exact (hRange output).mpr ⟨index, hPair⟩

theorem image_pair_of_source_pair
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hElementary : embedding.Elementary)
    {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation V)
    (J : 𝒞.Interpretation (Target V C hC))
    {index output sequence : V.Domain}
    {indexImage outputImage sequenceImage : (Target V C hC).Domain}
    (hIndex : embedding.relation index indexImage)
    (hOutput : embedding.relation output outputImage)
    (hSequence : embedding.relation sequence sequenceImage)
    (hPair : V.PairMember I index output sequence) :
    (Target V C hC).PairMember J indexImage outputImage sequenceImage :=
  (pairMember_iff_of_relation embedding hElementary I J
    hIndex hOutput hSequence).mp hPair

theorem image_entry_of_fixed_naturals
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hElementary : embedding.Elementary)
    (hExtV : Extensional V)
    (hTargetZF : (Target V C hC).Models ZF)
    {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation V)
    (J : 𝒞.Interpretation (Target V C hC))
    {omega sequence lambda : V.Domain}
    {omegaImage sequenceImage lambdaImage : (Target V C hC).Domain}
    (hSequence : V.IsSetFunctionFromTo I sequence omega lambda)
    (hOmegaImage : embedding.relation omega omegaImage)
    (hLambdaImage : embedding.relation lambda lambdaImage)
    (hSequenceImage : embedding.relation sequence sequenceImage)
    (hOmegaFixed : RelationFixesAt V C hC embedding.relation omega)
    (hNaturalsFixed : FixesAllNaturals V C hC embedding.relation omega)
    {index output : (Target V C hC).Domain}
    (hPair : (Target V C hC).PairMember J index output sequenceImage) :
    ∃ sourceIndex sourceOutput : V.Domain,
      sourceIndex = index.val ∧
      V.PairMember I sourceIndex sourceOutput sequence ∧
      embedding.relation sourceIndex index ∧
      embedding.relation sourceOutput output := by
  have hImageFunction :
      (Target V C hC).IsSetFunctionFromTo J sequenceImage omegaImage lambdaImage :=
    (setFunctionFromTo_iff_of_relation embedding hElementary hExtV hTargetZF I J
      hSequenceImage hOmegaImage hLambdaImage).mp hSequence
  have hIndexOmega : V.mem index.val omega := by
    have hTargetIndex : (Target V C hC).mem index omegaImage :=
      hImageFunction.input_mem_of_pairMember hPair
    change V.mem index.val omegaImage.val at hTargetIndex
    rw [hOmegaFixed omegaImage hOmegaImage] at hTargetIndex
    exact hTargetIndex
  let sourceIndex := index.val
  have hSourceIndexOmega : V.mem sourceIndex omega := hIndexOmega
  obtain ⟨selectedIndex, hSelectedIndex⟩ :=
    embedding.isFunction.total sourceIndex
  have hSelectedIndexVal : selectedIndex.val = sourceIndex :=
    hNaturalsFixed sourceIndex hSourceIndexOmega selectedIndex hSelectedIndex
  have hSelectedIndexEq : selectedIndex = index := Subtype.ext hSelectedIndexVal
  have hSourceIndexImage : embedding.relation sourceIndex index := by
    rw [← hSelectedIndexEq]
    exact hSelectedIndex
  obtain ⟨sourceOutput, _, hSourcePair⟩ :=
    hSequence.2.2 sourceIndex hSourceIndexOmega
  obtain ⟨selectedOutput, hSelectedOutput⟩ :=
    embedding.isFunction.total sourceOutput
  have hTargetSelectedPair :
      (Target V C hC).PairMember J index selectedOutput sequenceImage :=
    (pairMember_iff_of_relation embedding hElementary I J
      hSourceIndexImage hSelectedOutput hSequenceImage).mp hSourcePair
  have hOutputEq : output = selectedOutput :=
    hImageFunction.1.2 index output selectedOutput hPair hTargetSelectedPair
  have hSelectedOutputEq : selectedOutput = output := hOutputEq.symm
  have hSourceOutputImage : embedding.relation sourceOutput output := by
    rw [hSelectedOutputEq] at hSelectedOutput
    exact hSelectedOutput
  exact ⟨sourceIndex, sourceOutput, rfl, hSourcePair,
    hSourceIndexImage, hSourceOutputImage⟩

theorem image_is_tail
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hElementary : embedding.Elementary)
    (hExtV : Extensional V)
    (hTargetZF : (Target V C hC).Models ZF)
    {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation V)
    (J : 𝒞.Interpretation (Target V C hC))
    {omega sequence critical lambda : V.Domain}
    {omegaImage sequenceImage lambdaImage : (Target V C hC).Domain}
    (hCritical : IsCriticalClassSequence V C hC I embedding.relation
      omega sequence critical lambda)
    (hOmegaImage : embedding.relation omega omegaImage)
    (hLambdaImage : embedding.relation lambda lambdaImage)
    (hSequenceImage : embedding.relation sequence sequenceImage)
    (hOmegaFixed : RelationFixesAt V C hC embedding.relation omega)
    (hNaturalsFixed : FixesAllNaturals V C hC embedding.relation omega)
    {index output : (Target V C hC).Domain}
    (hPair : (Target V C hC).PairMember J index output sequenceImage) :
    IsTailEntry V C hC I omega sequence index output := by
  rcases hCritical with
    ⟨hOmega, hFunction, zero, hZeroOmega, hZeroEmpty, hInitial, hStep⟩
  have hImageFunction :
      (Target V C hC).IsSetFunctionFromTo J sequenceImage omegaImage lambdaImage :=
    (setFunctionFromTo_iff_of_relation embedding hElementary hExtV hTargetZF I J
      hSequenceImage hOmegaImage hLambdaImage).mp hFunction
  obtain ⟨sourceIndex, current, hSourceIndexEq, hCurrentPair,
    hSourceIndexImage, hCurrentImage⟩ :=
    image_entry_of_fixed_naturals embedding hElementary hExtV hTargetZF I J
      hFunction hOmegaImage hLambdaImage hSequenceImage hOmegaFixed hNaturalsFixed hPair
  have hSourceIndexOmega : V.mem sourceIndex omega :=
    hFunction.input_mem_of_pairMember hCurrentPair
  obtain ⟨successor, hSuccessorOf, hSuccessorOmega⟩ :=
    hOmega.1.2 sourceIndex hSourceIndexOmega
  obtain ⟨next, _, hNextPair⟩ := hFunction.2.2 successor hSuccessorOmega
  obtain ⟨moved, hMoved, hMovedVal⟩ :=
    hStep sourceIndex successor current next hSourceIndexOmega hSuccessorOmega
      hSuccessorOf hCurrentPair hNextPair
  have hMovedEq : moved = output :=
    embedding.isFunction.functional hMoved hCurrentImage
  have hOutputVal : output.val = next := by
    have hValues : moved.val = output.val := congrArg Subtype.val hMovedEq
    exact hValues.symm.trans hMovedVal
  exact ⟨sourceIndex, successor, current, next, hSourceIndexEq,
    hSourceIndexOmega, hSuccessorOf, hCurrentPair, hNextPair, hOutputVal⟩

theorem image_supremum_of_elementary
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hElementary : embedding.Elementary)
    {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation V)
    (J : 𝒞.Interpretation (Target V C hC))
    {sequence sourceRange lambda : V.Domain}
    {sequenceImage imageRange lambdaImage : (Target V C hC).Domain}
    (hRange : V.IsRangeOf I sourceRange sequence)
    (hUnion : V.IsUnionOf lambda sourceRange)
    (hSequenceImage : embedding.relation sequence sequenceImage)
    (hRangeImage : embedding.relation sourceRange imageRange)
    (hLambdaImage : embedding.relation lambda lambdaImage) :
    (Target V C hC).IsRangeOf J imageRange sequenceImage ∧
      (Target V C hC).IsUnionOf lambdaImage imageRange := by
  refine ⟨(rangeOf_iff_of_relation embedding hElementary I J
      hRangeImage hSequenceImage).mp hRange,
    (unionOf_iff_of_relation embedding hElementary
      hLambdaImage hRangeImage).mp hUnion⟩

theorem supremum_fixed_of_same_upper_bound
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hExtV : Extensional V)
    (hTransitive : ClassTransitive V C)
    {sourceRange lambda : V.Domain}
    {imageRange lambdaImage : (Target V C hC).Domain}
    (hSourceUnion : V.IsUnionOf lambda sourceRange)
    (hImageUnion : (Target V C hC).IsUnionOf lambdaImage imageRange)
    (hSameUpperBound : SameUnionMembers V sourceRange imageRange.val)
    (hLambdaImage : embedding.relation lambda lambdaImage) :
    RelationFixesAt V C hC embedding.relation lambda := by
  have hMembers : ∀ value, V.mem value lambda ↔ V.mem value lambdaImage.val := by
    intro value
    exact (hSourceUnion value).trans
      ((hSameUpperBound value).trans
        ((target_union_iff_ambient hTransitive hImageUnion value).symm))
  have hLambdaEq : lambdaImage.val = lambda :=
    hExtV.eq_of_same_members lambdaImage.val lambda fun value => (hMembers value).symm
  intro target hTarget
  have hImageEq : lambdaImage = target :=
    embedding.isFunction.functional hLambdaImage hTarget
  have hValueEq : lambdaImage.val = target.val := congrArg Subtype.val hImageEq
  exact hValueEq.symm.trans hLambdaEq

theorem supremum_fixed_of_elementary
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hElementary : embedding.Elementary)
    (hExtV : Extensional V)
    (hTargetZF : (Target V C hC).Models ZF)
    (hTransitive : ClassTransitive V C)
    {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation V)
    (J : 𝒞.Interpretation (Target V C hC))
    {omega sequence sourceRange lambda : V.Domain}
    {omegaImage sequenceImage imageRange lambdaImage : (Target V C hC).Domain}
    (hOmega : V.IsOmega omega)
    (hSequence : V.IsSetFunctionFromTo I sequence omega lambda)
    (hRange : V.IsRangeOf I sourceRange sequence)
    (hUnion : V.IsUnionOf lambda sourceRange)
    (hOmegaImage : embedding.relation omega omegaImage)
    (hSequenceImage : embedding.relation sequence sequenceImage)
    (hRangeImage : embedding.relation sourceRange imageRange)
    (hLambdaImage : embedding.relation lambda lambdaImage)
    (hSameUpperBound : SameUnionMembers V sourceRange imageRange.val) :
    (Target V C hC).IsOmega omegaImage ∧
      (Target V C hC).IsSetFunctionFromTo J sequenceImage omegaImage lambdaImage ∧
      RelationFixesAt V C hC embedding.relation lambda := by
  have hOmegaTarget : (Target V C hC).IsOmega omegaImage :=
    (omega_iff_of_relation embedding hElementary hOmegaImage).mp hOmega
  have hFunctionTarget :
      (Target V C hC).IsSetFunctionFromTo J sequenceImage omegaImage lambdaImage :=
    (setFunctionFromTo_iff_of_relation embedding hElementary hExtV hTargetZF I J
      hSequenceImage hOmegaImage hLambdaImage).mp hSequence
  obtain ⟨hRangeTarget, hUnionTarget⟩ :=
    image_supremum_of_elementary embedding hElementary I J
      hRange hUnion hSequenceImage hRangeImage hLambdaImage
  have hFixed : RelationFixesAt V C hC embedding.relation lambda :=
    supremum_fixed_of_same_upper_bound embedding hExtV hTransitive
      hUnion hUnionTarget hSameUpperBound hLambdaImage
  exact ⟨hOmegaTarget, hFunctionTarget, hFixed⟩

theorem isLeastFixedOrdinalAbove_of_noFixedBelow
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (relation : ClassRelation V (Target V C hC))
    (hKP : V.Models KP)
    {critical fixed : V.Domain}
    (hOrdinal : V.IsOrdinal fixed)
    (hCritical : V.mem critical fixed)
    (hFixed : RelationFixesAt V C hC relation fixed)
    (hNoFixedBelow : ∀ candidate,
      V.IsOrdinal candidate →
      V.mem critical candidate →
      V.mem candidate fixed →
      ¬ RelationFixesAt V C hC relation candidate) :
    IsLeastFixedOrdinalAbove V C hC relation critical fixed := by
  refine ⟨hOrdinal, hCritical, hFixed, ?_⟩
  intro candidate hCandidateOrdinal hCandidateCritical hCandidateFixed
  rcases KP.ordinal_trichotomy_l hKP hCandidateOrdinal hOrdinal with
    hEqual | hCandidateBelow | hFixedBelow
  · exact Or.inl hEqual
  · exact False.elim
      (hNoFixedBelow candidate hCandidateOrdinal hCandidateCritical
        hCandidateBelow hCandidateFixed)
  · exact Or.inr hFixedBelow

theorem isLeastFixedCardinalAbove_of_noFixedBelow
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    (relation : ClassRelation V (Target V C hC))
    (hKP : V.Models KP)
    {critical fixed : V.Domain}
    (hCardinal : V.IsCardinal I fixed)
    (hCritical : V.mem critical fixed)
    (hFixed : RelationFixesAt V C hC relation fixed)
    (hNoFixedBelow : ∀ candidate,
      V.IsCardinal I candidate →
      V.mem critical candidate →
      V.mem candidate fixed →
      ¬ RelationFixesAt V C hC relation candidate) :
    IsLeastFixedCardinalAbove V C hC I relation critical fixed := by
  refine ⟨hCardinal, hCritical, hFixed, ?_⟩
  intro candidate hCandidateCardinal hCandidateCritical hCandidateFixed
  rcases KP.ordinal_trichotomy_l hKP hCandidateCardinal.1 hCardinal.1 with
    hEqual | hCandidateBelow | hFixedBelow
  · exact Or.inl hEqual
  · exact False.elim
      (hNoFixedBelow candidate hCandidateCardinal hCandidateCritical
        hCandidateBelow hCandidateFixed)
  · exact Or.inr hFixedBelow

theorem criticalSequence_mem_fixed
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    {X : ClassPart V} (hSeparation : ClassSeparation X)
    (hExtV : Extensional V)
    {omega sequence critical lambda fixed : V.Domain}
    (hCritical : IsCriticalClassSequence V C hC I embedding.relation
      omega sequence critical lambda)
    (hCriticalFixed : V.mem critical fixed)
    (hFixed : RelationFixesAt V C hC embedding.relation fixed) :
    ∀ index current,
      V.mem index omega →
      V.PairMember I index current sequence →
      V.mem current fixed := by
  rcases hCritical with
    ⟨hOmega, hFunction, zero, hZeroOmega, hZeroEmpty, hInitial, hStep⟩
  let property : V.Domain → Prop := fun index =>
    ∃ current, V.PairMember I index current sequence ∧ V.mem current fixed
  have hPropertySet : ∃ propertySet, ∀ value,
      V.mem value propertySet ↔ V.mem value omega ∧ property value := by
    have hp : X.Contains property := by
      apply X.congr (X.ex (n := 1) (X.conj (X.entry I sequence 1 0)
        (X.unaryAt (X.set fixed) 0)))
      intro t
      rfl
    exact hSeparation hp omega
  have hAll : ∀ index, V.mem index omega → property index := by
    apply hOmega.induction property hPropertySet
    · intro empty hEmpty
      have hEmptyEq : empty = zero := hExtV.eq_of_empty_l hEmpty hZeroEmpty
      subst empty
      exact ⟨critical, hInitial, hCriticalFixed⟩
    · intro predecessor hPredecessorOmega hPredecessorProperty successor hSuccessor
      rcases hPredecessorProperty with ⟨current, hCurrentPair, hCurrentFixed⟩
      obtain ⟨selected, hSelectedSuccessor, hSelectedOmega⟩ :=
        hOmega.1.2 predecessor hPredecessorOmega
      have hSuccessorEq : selected = successor :=
        Structure.SuccessorOf.eq hExtV hSelectedSuccessor hSuccessor
      have hSuccessorOmega : V.mem successor omega := by
        rw [hSuccessorEq] at hSelectedOmega
        exact hSelectedOmega
      obtain ⟨next, _, hNextPair⟩ := hFunction.2.2 successor hSuccessorOmega
      obtain ⟨moved, hMoved, hMovedVal⟩ :=
        hStep predecessor successor current next hPredecessorOmega hSuccessorOmega
          hSuccessor hCurrentPair hNextPair
      obtain ⟨fixedImage, hFixedImage⟩ := embedding.isFunction.total fixed
      have hFixedImageVal : fixedImage.val = fixed := hFixed fixedImage hFixedImage
      have hMovedFixed : (Target V C hC).mem moved fixedImage :=
        (embedding.preserves_mem hMoved hFixedImage).mp hCurrentFixed
      have hNextFixed : V.mem next fixed := by
        change V.mem moved.val fixedImage.val at hMovedFixed
        rw [hMovedVal, hFixedImageVal] at hMovedFixed
        exact hMovedFixed
      exact ⟨next, hNextPair, hNextFixed⟩
  intro index current hIndex hPair
  rcases hAll index hIndex with ⟨selected, hSelectedPair, hSelectedFixed⟩
  have hSelectedEq : selected = current :=
    hFunction.1.2 index selected current hSelectedPair hPair
  simpa [hSelectedEq] using hSelectedFixed

theorem supremum_subset_fixed
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    {X : ClassPart V} (hSeparation : ClassSeparation X)
    (hExtV : Extensional V)
    {omega sequence critical lambda fixed sourceRange : V.Domain}
    (hCritical : IsCriticalClassSequence V C hC I embedding.relation
      omega sequence critical lambda)
    (hCriticalFixed : V.mem critical fixed)
    (hFixed : RelationFixesAt V C hC embedding.relation fixed)
    (hFixedOrdinal : V.IsOrdinal fixed)
    (hRange : V.IsRangeOf I sourceRange sequence)
    (hUnion : V.IsUnionOf lambda sourceRange) :
    V.MemberSubset lambda fixed := by
  intro value hValue
  obtain ⟨member, hMember, hValueMember⟩ := (hUnion value).mp hValue
  obtain ⟨index, hPair⟩ := (hRange member).mp hMember
  have hIndexOmega : V.mem index omega :=
    hCritical.2.1.input_mem_of_pairMember hPair
  have hMemberFixed : V.mem member fixed :=
    criticalSequence_mem_fixed embedding I hSeparation hExtV hCritical
      hCriticalFixed hFixed index member hIndexOmega hPair
  exact hFixedOrdinal.transitive member hMemberFixed value hValueMember

theorem supremum_eq_leastFixedOrdinal_of_fixed
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (relation : ClassRelation V (Target V C hC))
    (hKP : V.Models KP)
    {critical lambda fixed : V.Domain}
    (hLambdaOrdinal : V.IsOrdinal lambda)
    (hLambdaCritical : V.mem critical lambda)
    (hLambdaFixed : RelationFixesAt V C hC relation lambda)
    (hSubset : V.MemberSubset lambda fixed)
    (hLeast : IsLeastFixedOrdinalAbove V C hC relation critical fixed) :
    lambda = fixed := by
  rcases KP.ordinal_trichotomy_l hKP hLambdaOrdinal hLeast.1 with
    hEqual | hLambdaBelow | hFixedBelow
  · exact hEqual
  · rcases hLeast.2.2.2 lambda hLambdaOrdinal hLambdaCritical hLambdaFixed with
      hEqual | hFixedBelowLambda
    · exact hEqual
    · have hFixedSelf : V.mem fixed fixed :=
        hLeast.1.transitive lambda hLambdaBelow fixed hFixedBelowLambda
      exact False.elim
        (hLeast.1.wellOrder.linear.irrefl fixed hFixedSelf hFixedSelf)
  · have hFixedSelf : V.mem fixed fixed := hSubset fixed hFixedBelow
    exact False.elim
      (hLeast.1.wellOrder.linear.irrefl fixed hFixedSelf hFixedSelf)

theorem supremum_eq_leastFixedCardinal_of_fixed
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    (relation : ClassRelation V (Target V C hC))
    (hKP : V.Models KP)
    {critical lambda fixed : V.Domain}
    (hLambdaCardinal : V.IsCardinal I lambda)
    (hLambdaCritical : V.mem critical lambda)
    (hLambdaFixed : RelationFixesAt V C hC relation lambda)
    (hSubset : V.MemberSubset lambda fixed)
    (hLeast : IsLeastFixedCardinalAbove V C hC I relation critical fixed) :
    lambda = fixed := by
  rcases KP.ordinal_trichotomy_l hKP hLambdaCardinal.1 hLeast.1.1 with
    hEqual | hLambdaBelow | hFixedBelow
  · exact hEqual
  · rcases hLeast.2.2.2 lambda hLambdaCardinal hLambdaCritical hLambdaFixed with
      hEqual | hFixedBelowLambda
    · exact hEqual
    · have hFixedSelf : V.mem fixed fixed :=
        hLeast.1.1.transitive lambda hLambdaBelow fixed hFixedBelowLambda
      exact False.elim
        (hLeast.1.1.wellOrder.linear.irrefl fixed hFixedSelf hFixedSelf)
  · have hFixedSelf : V.mem fixed fixed := hSubset fixed hFixedBelow
    exact False.elim
      (hLeast.1.1.wellOrder.linear.irrefl fixed hFixedSelf hFixedSelf)

theorem sameUnionMembers_of_criticalSequence
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hElementary : embedding.Elementary)
    (hExtV : Extensional V)
    (hTargetZF : (Target V C hC).Models ZF)
    (hTransitive : ClassTransitive V C)
    {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation V)
    (J : 𝒞.Interpretation (Target V C hC))
    {omega sequence critical lambda sourceRange : V.Domain}
    {omegaImage sequenceImage lambdaImage imageRange : (Target V C hC).Domain}
    (hCritical : IsCriticalClassSequence V C hC I embedding.relation
      omega sequence critical lambda)
    (hOmegaImage : embedding.relation omega omegaImage)
    (hLambdaImage : embedding.relation lambda lambdaImage)
    (hSequenceImage : embedding.relation sequence sequenceImage)
    (hOmegaFixed : RelationFixesAt V C hC embedding.relation omega)
    (hNaturalsFixed : FixesAllNaturals V C hC embedding.relation omega)
    (hRange : V.IsRangeOf I sourceRange sequence)
    (hTargetRange : (Target V C hC).IsRangeOf J imageRange sequenceImage)
    (hGrowing : ∀ index successor current next,
      V.SuccessorOf successor index →
      V.PairMember I index current sequence →
      V.PairMember I successor next sequence →
      V.MemberSubset current next) :
    SameUnionMembers V sourceRange imageRange.val := by
  intro value
  constructor
  · rintro ⟨current, hCurrent, hValue⟩
    obtain ⟨index, hPair⟩ := (hRange current).mp hCurrent
    have hIndex := hCritical.2.1.input_mem_of_pairMember hPair
    obtain ⟨successor, hSuccessor, hSuccessorOmega⟩ := hCritical.1.1.2 index hIndex
    obtain ⟨next, _, hNextPair⟩ := hCritical.2.1.2.2 successor hSuccessorOmega
    obtain ⟨_, _, _, _, hStep⟩ := hCritical.2.2
    obtain ⟨currentImage, hCurrentImage, hNext⟩ :=
      hStep index successor current next
        hIndex hSuccessorOmega hSuccessor hPair hNextPair
    obtain ⟨indexImage, hIndexImage⟩ := embedding.isFunction.total index
    have hImagePair := image_pair_of_source_pair embedding hElementary I J
      hIndexImage hCurrentImage hSequenceImage hPair
    refine ⟨currentImage.val, ?_, ?_⟩
    · exact (target_range_iff_ambient hTransitive J hTargetRange _).mpr
        ⟨indexImage, currentImage, hImagePair, rfl⟩
    · rw [hNext]
      exact hGrowing index successor current next hSuccessor hPair hNextPair value hValue
  · rintro ⟨imageValue, hImageValue, hValue⟩
    obtain ⟨index, output, hPair, hOutput⟩ :=
      (target_range_iff_ambient hTransitive J hTargetRange imageValue).mp hImageValue
    obtain ⟨_, successor, _, next, _, _, _, _, hNextPair, hNext⟩ :=
      image_is_tail embedding hElementary hExtV hTargetZF I J
        hCritical hOmegaImage hLambdaImage hSequenceImage hOmegaFixed hNaturalsFixed hPair
    have hImageNext : imageValue = next := hOutput.trans hNext
    exact ⟨next, (hRange next).mpr ⟨successor, hNextPair⟩, hImageNext ▸ hValue⟩

theorem criticalSequenceSupremum_fixed
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hElementary : embedding.Elementary)
    (hExtV : Extensional V)
    (hTargetZF : (Target V C hC).Models ZF)
    (hTransitive : ClassTransitive V C)
    {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation V)
    (J : 𝒞.Interpretation (Target V C hC))
    {omega sequence critical lambda sourceRange : V.Domain}
    (hCritical : IsCriticalClassSequence V C hC I embedding.relation
      omega sequence critical lambda)
    (hOmegaFixed : RelationFixesAt V C hC embedding.relation omega)
    (hNaturalsFixed : FixesAllNaturals V C hC embedding.relation omega)
    (hRange : V.IsRangeOf I sourceRange sequence)
    (hUnion : V.IsUnionOf lambda sourceRange)
    (hGrowing : ∀ index successor current next,
      V.SuccessorOf successor index →
      V.PairMember I index current sequence →
      V.PairMember I successor next sequence →
      V.MemberSubset current next) :
    RelationFixesAt V C hC embedding.relation lambda := by
  obtain ⟨omegaImage, hOmegaImage⟩ := embedding.isFunction.total omega
  obtain ⟨sequenceImage, hSequenceImage⟩ := embedding.isFunction.total sequence
  obtain ⟨rangeImage, hRangeImage⟩ := embedding.isFunction.total sourceRange
  obtain ⟨lambdaImage, hLambdaImage⟩ := embedding.isFunction.total lambda
  obtain ⟨hTargetRange, hTargetUnion⟩ :=
    image_supremum_of_elementary embedding hElementary I J
      hRange hUnion hSequenceImage hRangeImage hLambdaImage
  have hSame := sameUnionMembers_of_criticalSequence embedding hElementary
    hExtV hTargetZF hTransitive I J hCritical hOmegaImage hLambdaImage
    hSequenceImage hOmegaFixed hNaturalsFixed hRange hTargetRange hGrowing
  exact supremum_fixed_of_same_upper_bound embedding hExtV hTransitive hUnion
    hTargetUnion hSame hLambdaImage

theorem criticalSequenceSupremum_isLeastFixedOrdinal
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    (hKP : V.Models KP)
    {X : ClassPart V} (hSeparation : ClassSeparation X)
    {omega sequence critical lambda sourceRange : V.Domain}
    (hCritical : IsCriticalClassSequence V C hC I embedding.relation
      omega sequence critical lambda)
    (hRange : V.IsRangeOf I sourceRange sequence)
    (hUnion : V.IsUnionOf lambda sourceRange)
    (hLambdaOrdinal : V.IsOrdinal lambda)
    (hCriticalLambda : V.mem critical lambda)
    (hLambdaFixed : RelationFixesAt V C hC embedding.relation lambda) :
    IsLeastFixedOrdinalAbove V C hC embedding.relation critical lambda := by
  refine isLeastFixedOrdinalAbove_of_noFixedBelow embedding.relation hKP
    hLambdaOrdinal hCriticalLambda hLambdaFixed ?_
  intro candidate hCandidateOrdinal hCriticalCandidate hCandidateLambda hCandidateFixed
  have hSubset := supremum_subset_fixed embedding I hSeparation hKP.1 hCritical
    hCriticalCandidate hCandidateFixed hCandidateOrdinal hRange hUnion
  exact KP.mem_irrefl_d hKP candidate (hSubset candidate hCandidateLambda)

theorem criticalSequenceSupremum_isLeastFixedCardinal
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    (hZF : V.Models ZF)
    {X : ClassPart V} (hSeparation : ClassSeparation X)
    {omega sequence critical lambda sourceRange : V.Domain}
    (hCritical : IsCriticalClassSequence V C hC I embedding.relation
      omega sequence critical lambda)
    (hRange : V.IsRangeOf I sourceRange sequence)
    (hUnion : V.IsUnionOf lambda sourceRange)
    (hRangeCardinal : ∀ value, V.mem value sourceRange → V.IsCardinal I value)
    (hCriticalLambda : V.mem critical lambda)
    (hLambdaFixed : RelationFixesAt V C hC embedding.relation lambda) :
    IsLeastFixedCardinalAbove V C hC I embedding.relation critical lambda := by
  have hCardinal :=
    Structure.IsUnionOf.isCardinal_of_members hZF I hUnion hRangeCardinal
  have hLeast := criticalSequenceSupremum_isLeastFixedOrdinal embedding I
    (ZF.modelsKP hZF) hSeparation hCritical hRange hUnion hCardinal.1
    hCriticalLambda hLambdaFixed
  exact ⟨hCardinal, hCriticalLambda, hLambdaFixed,
    fun candidate hCandidate hBelow hFixed =>
      hLeast.2.2.2 candidate hCandidate.1 hBelow hFixed⟩

end Reinhardt.LargeCardinals.ProtoOmegaHugeSupremum
