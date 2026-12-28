import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.SetTheory.NBG.ClassRecursion
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.Tactic.Witness.Standard
import YesMetaZFC.SetTheory.Ord.Natural

namespace Reinhardt
namespace SetTheory
namespace NBG

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel

universe u

noncomputable abbrev criticalPairInterpretation {V : Structure.{u}} (hZF : V.Models ZF) :=
  kp_pair_l (ZF.modelsKP hZF)

noncomputable def CriticalStep {V : Structure.{u}} (hZF : V.Models ZF)
    (R : ClassRelation V V) (critical sequence output : V.Domain) : Prop :=
  V.IsZeroSuccessorLimitStep (criticalPairInterpretation hZF)
    (fun value => value = critical) R sequence output

theorem criticalStep_isClassFunctionOnTransfiniteSequences
    {V : Structure.{u}} (hZF : V.Models ZF)
    {R : ClassRelation V V} (hR : IsClassFunction R) (critical : V.Domain) :
    V.IsClassFunctionOnTransfiniteSequences (criticalPairInterpretation hZF)
      (CriticalStep hZF R critical) := by
  unfold CriticalStep
  exact ZF.zeroSuccessorLimitStep_isClassFunctionOnTransfiniteSequences hZF
    (criticalPairInterpretation hZF) (fun value => value = critical) R
    ⟨critical, rfl, fun _ hOther => hOther⟩
    (fun previous => by
      obtain ⟨value, hValue⟩ := hR.total previous
      exact ⟨value, hValue, fun other hOther => hR.functional hOther hValue⟩)

def ClassIndicator {V : Structure.{u}} (domain : V.Domain)
    (property : V.Domain → Prop) : ClassRelation V V :=
  fun argument value =>
    (property argument ∧ value = argument) ∨ (¬ property argument ∧ value = domain)

theorem classIndicator_isClassFunction {V : Structure.{u}}
    (domain : V.Domain) (property : V.Domain → Prop) :
    IsClassFunction (ClassIndicator domain property) := by
  classical
  constructor
  · intro argument
    by_cases hProperty : property argument
    · exact ⟨argument, Or.inl ⟨hProperty, rfl⟩⟩
    · exact ⟨domain, Or.inr ⟨hProperty, rfl⟩⟩
  · intro argument value value' hValue hValue'
    rcases hValue with ⟨hProperty, rfl⟩ | ⟨hNotProperty, rfl⟩ <;>
      rcases hValue' with ⟨hProperty', rfl⟩ | ⟨hNotProperty', rfl⟩
    · rfl
    · exact (hNotProperty' hProperty).elim
    · exact (hNotProperty hProperty').elim
    · rfl

theorem classSeparationOn {V : Structure.{u}}
    (hZF : V.Models ZF) {X : ClassPart V} (hReplacement : ClassReplacement X)
    (domain : V.Domain) (property : V.Domain → Prop) (hp : X.Contains property) :
    ∃ separated, ∀ value,
      V.mem value separated ↔ V.mem value domain ∧ property value := by
  have test := X.unaryAt hp (0 : Fin 2)
  have hr : X.Relates (ClassIndicator domain property) :=
    X.disj (X.conj test (X.equal hZF.1 1 0))
      (X.conj (X.neg test) (X.ofDef (Henkin.Definable.eqParam hZF.1 1 domain)))
  obtain ⟨image, hImage⟩ := hReplacement.image
    (ClassIndicator domain property) hr (classIndicator_isClassFunction domain property) domain
  obtainₛ separated, hSeparated := ⟪value ∈ image | value ∈ domain⟫
  refine ⟨separated, fun value => ?_⟩
  constructor
  · intro hValue
    obtain ⟨hValueImage, hValueDomain⟩ := (hSeparated value).mp hValue
    obtain ⟨argument, hArgument, hIndicator⟩ := (hImage value).mp hValueImage
    rcases hIndicator with ⟨hProperty, rfl⟩ | ⟨_, rfl⟩
    · exact ⟨hArgument, hProperty⟩
    · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) _ hValueDomain).elim
  · rintro ⟨hValue, hProperty⟩
    exact (hSeparated value).mpr
      ⟨(hImage value).mpr ⟨value, hValue, Or.inl ⟨hProperty, rfl⟩⟩, hValue⟩

theorem classSeparation_of_classReplacement
    {V : Structure.{u}} (hZF : V.Models ZF)
    {X : ClassPart V} (hReplacement : ClassReplacement X) :
    ClassSeparation X := by
  intro predicate hp source
  exact classSeparationOn hZF hReplacement source predicate hp

theorem recursiveSequence_unique_of_classFunction
    {V : Structure.{u}} (hZF : V.Models ZF)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    {operator : V.Domain → V.Domain → Prop}
    (hOperator : V.IsClassFunctionOnTransfiniteSequences I operator)
    {length left right : V.Domain}
    (hLeft : V.IsRecursiveSequence I operator left length)
    (hRight : V.IsRecursiveSequence I operator right length) :
    left = right := by
  classical
  apply Classical.byContradiction
  intro hGraphNe
  obtainₛ differences, hDifferences := ⟪index ∈ length |
    ∃ leftValue rightValue,
      ⟨index, leftValue⟩[_] ∈ left ∧
      ⟨index, rightValue⟩[_] ∈ right ∧
      leftValue ≠ rightValue⟫ using I
  have hDifferencesNonempty : ∃ index, V.mem index differences := by
    apply Classical.byContradiction
    intro hNoDifference
    apply hGraphNe
    apply Structure.IsSetRelation.eq_of_pairMember_iff hZF.1 hLeft.1.2.1.1 hRight.1.2.1.1
    intro input output
    constructor
    · intro hLeftPair
      have hInput : V.mem input length :=
        (hLeft.1.2.2 input).mpr ⟨output, hLeftPair⟩
      obtain ⟨rightOutput, hRightPair⟩ := (hRight.1.2.2 input).mp hInput
      have hOutputEq : output = rightOutput := by
        apply Classical.byContradiction
        intro hOutputNe
        exact hNoDifference ⟨input, (hDifferences input).mpr
          ⟨hInput, output, rightOutput, hLeftPair, hRightPair, hOutputNe⟩⟩
      cases hOutputEq
      exact hRightPair
    · intro hRightPair
      have hInput : V.mem input length :=
        (hRight.1.2.2 input).mpr ⟨output, hRightPair⟩
      obtain ⟨leftOutput, hLeftPair⟩ := (hLeft.1.2.2 input).mp hInput
      have hOutputEq : output = leftOutput := by
        apply Classical.byContradiction
        intro hOutputNe
        exact hNoDifference ⟨input, (hDifferences input).mpr
          ⟨hInput, leftOutput, output, hLeftPair, hRightPair, (fun hEq => hOutputNe hEq.symm)⟩⟩
      cases hOutputEq
      exact hLeftPair
  obtain ⟨minimal, hMinimalDifference, hMinimal⟩ :=
    KP.mem_minimal_exists_d (ZF.modelsKP hZF) hDifferencesNonempty
  rcases (hDifferences minimal).mp hMinimalDifference with
    ⟨hMinimalLength, leftValue, rightValue, hLeftPair, hRightPair, hValuesNe⟩
  obtain ⟨leftRestriction, hLeftRestriction, hLeftOperator⟩ :=
    hLeft.2 minimal hMinimalLength leftValue hLeftPair
  obtain ⟨rightRestriction, hRightRestriction, hRightOperator⟩ :=
    hRight.2 minimal hMinimalLength rightValue hRightPair
  have hRestrictionsEq : leftRestriction = rightRestriction := by
    apply Structure.IsSetRelation.eq_of_pairMember_iff hZF.1
      hLeftRestriction.1 hRightRestriction.1
    intro input value
    constructor
    · intro hRestrictedLeft
      obtain ⟨hInputMinimal, hPairLeft⟩ :=
        (hLeftRestriction.2 input value).mp hRestrictedLeft
      have hInputLength : V.mem input length :=
        hLeft.1.1.transitive minimal hMinimalLength input hInputMinimal
      obtain ⟨otherRight, hPairRight⟩ := (hRight.1.2.2 input).mp hInputLength
      have hValueEq : value = otherRight := by
        apply Classical.byContradiction
        intro hValueNe
        have hInputDifference : V.mem input differences :=
          (hDifferences input).mpr
            ⟨hInputLength, value, otherRight, hPairLeft, hPairRight, hValueNe⟩
        exact hMinimal input hInputDifference hInputMinimal
      cases hValueEq
      exact (hRightRestriction.2 input value).mpr ⟨hInputMinimal, hPairRight⟩
    · intro hRestrictedRight
      obtain ⟨hInputMinimal, hPairRight⟩ :=
        (hRightRestriction.2 input value).mp hRestrictedRight
      have hInputLength : V.mem input length :=
        hRight.1.1.transitive minimal hMinimalLength input hInputMinimal
      obtain ⟨otherLeft, hPairLeft⟩ := (hLeft.1.2.2 input).mp hInputLength
      have hValueEq : value = otherLeft := by
        apply Classical.byContradiction
        intro hValueNe
        have hInputDifference : V.mem input differences :=
          (hDifferences input).mpr
            ⟨hInputLength, otherLeft, value, hPairLeft, hPairRight, (fun hEq => hValueNe hEq.symm)⟩
        exact hMinimal input hInputDifference hInputMinimal
      cases hValueEq
      exact (hLeftRestriction.2 input value).mpr ⟨hInputMinimal, hPairLeft⟩
  have hLeftRestricted : V.IsRecursiveSequence I operator leftRestriction minimal :=
    hLeft.restriction hMinimalLength hLeftRestriction
  cases hRestrictionsEq
  obtain ⟨selected, _, hSelectedUnique⟩ :=
    hOperator leftRestriction ⟨minimal, hLeftRestricted.1⟩
  have hLeftEq : leftValue = selected := hSelectedUnique leftValue hLeftOperator
  have hRightEq : rightValue = selected := hSelectedUnique rightValue hRightOperator
  exact hValuesNe (hLeftEq.trans hRightEq.symm)

theorem recursionValue_unique_of_classFunction
    {V : Structure.{u}} (hZF : V.Models ZF)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    {operator : V.Domain → V.Domain → Prop}
    (hOperator : V.IsClassFunctionOnTransfiniteSequences I operator)
    {index first second : V.Domain}
    (hFirst : V.IsRecursionValue I operator index first)
    (hSecond : V.IsRecursionValue I operator index second) :
    first = second := by
  obtain ⟨left, hLeft, hLeftOperator⟩ := hFirst
  obtain ⟨right, hRight, hRightOperator⟩ := hSecond
  have hGraphEq : left = right :=
    recursiveSequence_unique_of_classFunction hZF I hOperator hLeft hRight
  cases hGraphEq
  obtain ⟨_, _, hUnique⟩ := hOperator left ⟨index, hLeft.1⟩
  exact (hUnique first hLeftOperator).trans (hUnique second hRightOperator).symm

theorem recursiveSequence_append
    {V : Structure.{u}} (hZF : V.Models ZF)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    {operator : V.Domain → V.Domain → Prop}
    {sequence length successor last : V.Domain}
    (hSequence : V.IsRecursiveSequence I operator sequence length)
    (hSuccessor : V.SuccessorOf successor length)
    (hLast : operator sequence last) :
    ∃ appended,
      V.IsRecursiveSequence I operator appended successor ∧
        ∀ input output,
          V.PairMember I input output appended ↔
            V.PairMember I input output sequence ∨
              (input = length ∧ output = last) := by
  have hKP := ZF.modelsKP hZF
  have hSuccessorOrdinal : V.IsOrdinal successor :=
    KP.successor_isOrdinal hKP hSequence.1.1 hSuccessor
  obtain ⟨appended, hAppendedSequence, hAppendedPair⟩ :=
    Structure.IsSequenceOfLength.exists_append hKP I (value := last) hSequence.1
      hSuccessorOrdinal hSuccessor
  have hSequenceRestriction : V.IsRestrictionOf I sequence appended length := by
    refine ⟨hSequence.1.2.1.1, fun input output => ?_⟩
    constructor
    · intro hOldPair
      have hInput : V.mem input length :=
        (hSequence.1.2.2 input).mpr ⟨output, hOldPair⟩
      exact ⟨hInput, (hAppendedPair input output).mpr (Or.inl hOldPair)⟩
    · rintro ⟨hInput, hAppendedInput⟩
      rcases (hAppendedPair input output).mp hAppendedInput with hOldPair | ⟨rfl, _⟩
      · exact hOldPair
      · exact False.elim <| hSequence.1.1.wellOrder.linear.irrefl _ hInput hInput
  refine ⟨appended, ⟨hAppendedSequence, ?_⟩, hAppendedPair⟩
  intro index hIndex value hPair
  rcases (hSuccessor index).mp hIndex with hIndexLength | hSame
  · have hOldPair : V.PairMember I index value sequence := by
      rcases (hAppendedPair index value).mp hPair with hOldPair | ⟨rfl, _⟩
      · exact hOldPair
      · exact False.elim <| hSequence.1.1.wellOrder.linear.irrefl _ hIndexLength hIndexLength
    obtain ⟨restriction, hRestriction, hOperator⟩ :=
      hSequence.2 index hIndexLength value hOldPair
    exact ⟨restriction,
      Structure.IsRestrictionOf.comp_l hRestriction hSequenceRestriction
        (hSequence.1.1.transitive index hIndexLength),
      hOperator⟩
  · have hIndexEq : index = length := hZF.1.eq_of_same_members index length hSame
    subst index
    have hValueEq : value = last := by
      rcases (hAppendedPair length value).mp hPair with hOldPair | ⟨_, hValueEq⟩
      · have hLengthLength : V.mem length length :=
          (hSequence.1.2.2 length).mpr ⟨value, hOldPair⟩
        exact False.elim <| hSequence.1.1.wellOrder.linear.irrefl length hLengthLength hLengthLength
      · exact hValueEq
    cases hValueEq
    exact ⟨sequence, hSequenceRestriction, hLast⟩

theorem omegaRecursionValue_exists
    {V : Structure.{u}} (hZF : V.Models ZF)
    {X : ClassPart V} (hReplacement : ClassReplacement X)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    {operator : V.Domain → V.Domain → Prop}
    (ho : X.Relates operator)
    (hOperator : V.IsClassFunctionOnTransfiniteSequences I operator)
    {omega : V.Domain} (hOmega : V.IsOmega omega) :
    ∀ index, V.mem index omega →
      ∃ value, V.IsRecursionValue I operator index value := by
  refine hOmega.induction
    (fun index => ∃ value, V.IsRecursionValue I operator index value)
    (classSeparationOn hZF hReplacement omega _ (by
      apply X.congr (X.ex (n := 1) (X.binaryAt (X.recursionValue I hZF.1 ho) 1 0))
      intro t
      rfl)) ?_ ?_
  · intro empty hEmpty
    have hEmptySequence : V.IsSequenceOfLength I empty empty :=
      Structure.IsSequenceOfLength.empty I hEmpty
    have hEmptyRecursive : V.IsRecursiveSequence I operator empty empty :=
      ⟨hEmptySequence, fun index hIndex _ _ => (hEmpty index hIndex).elim⟩
    obtain ⟨value, hValue, _⟩ := hOperator empty ⟨empty, hEmptySequence⟩
    exact ⟨value, empty, hEmptyRecursive, hValue⟩
  · intro predecessor _ hPrevious successor hSuccessor
    obtain ⟨last, sequence, hSequence, hLast⟩ := hPrevious
    obtain ⟨appended, hAppended, _⟩ :=
      recursiveSequence_append hZF I hSequence hSuccessor hLast
    obtain ⟨value, hValue, _⟩ := hOperator appended ⟨successor, hAppended.1⟩
    exact ⟨value, appended, hAppended, hValue⟩

def RecursionValueRelation {V : Structure.{u}}
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    (operator : V.Domain → V.Domain → Prop) (index value : V.Domain) : Prop :=
  V.IsRecursionValue I operator index value

def OmegaRecursionValueRelation {V : Structure.{u}}
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    (operator : V.Domain → V.Domain → Prop)
    (omega marker : V.Domain) : ClassRelation V V :=
  fun index value =>
    (V.mem index omega ∧ RecursionValueRelation I operator index value) ∨
      (¬ V.mem index omega ∧ value = marker)

theorem omegaRecursionValueRelation_isClassFunction
    {V : Structure.{u}} (hZF : V.Models ZF)
    {X : ClassPart V} (hReplacement : ClassReplacement X)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    {operator : V.Domain → V.Domain → Prop}
    (ho : X.Relates operator)
    (hOperator : V.IsClassFunctionOnTransfiniteSequences I operator)
    {omega : V.Domain} (hOmega : V.IsOmega omega) :
    IsClassFunction (OmegaRecursionValueRelation I operator omega omega) := by
  classical
  constructor
  · intro index
    by_cases hIndex : V.mem index omega
    · obtain ⟨value, hValue⟩ :=
        omegaRecursionValue_exists hZF hReplacement I ho hOperator hOmega index hIndex
      exact ⟨value, Or.inl ⟨hIndex, hValue⟩⟩
    · exact ⟨omega, Or.inr ⟨hIndex, rfl⟩⟩
  · intro index value value' hValue hValue'
    rcases hValue with ⟨hIndex, hRecursion⟩ | ⟨hNotIndex, rfl⟩ <;>
      rcases hValue' with ⟨hIndex', hRecursion'⟩ | ⟨hNotIndex', rfl⟩
    · exact recursionValue_unique_of_classFunction hZF I hOperator hRecursion hRecursion'
    · exact (hNotIndex' hIndex).elim
    · exact (hNotIndex hIndex').elim
    · rfl

def IsOmegaOrbitGraph {V : Structure.{u}}
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    (operator : V.Domain → V.Domain → Prop)
    (omega graph : V.Domain) : Prop :=
  V.IsOmega omega ∧
    V.IsSetRelation I graph ∧
    ∀ index value,
      V.PairMember I index value graph ↔
        V.mem index omega ∧ V.IsRecursionValue I operator index value

theorem omegaRecursionGraph_exists
    {V : Structure.{u}} (hZF : V.Models ZF)
    {X : ClassPart V} (hReplacement : ClassReplacement X)
    {operator : V.Domain → V.Domain → Prop}
    (ho : X.Relates operator)
    (hOperator : V.IsClassFunctionOnTransfiniteSequences
      (criticalPairInterpretation hZF) operator)
    {omega : V.Domain} (hOmega : V.IsOmega omega) :
    ∃ graph, IsOmegaOrbitGraph (criticalPairInterpretation hZF)
      operator omega graph := by
  let I := criticalPairInterpretation hZF
  have hRelation : IsClassFunction (OmegaRecursionValueRelation I operator omega omega) :=
    omegaRecursionValueRelation_isClassFunction hZF hReplacement I ho hOperator hOmega
  have hPair : ∀ left right : V.Domain, ∃ pair : V.Domain, KPair_d V pair left right := by
    intro left right
    exact I.total left right
  have inside := X.unaryAt (X.set omega) (0 : Fin 2)
  have eligible : X.Relates (OmegaRecursionValueRelation I operator omega omega) :=
    X.disj (X.conj inside (X.binaryAt (X.recursionValue I hZF.1 ho) 0 1))
      (X.conj (X.neg inside) (X.ofDef (Henkin.Definable.eqParam hZF.1 1 omega)))
  obtain ⟨graph, hGraph⟩ := restrictedGraph_set hZF.1 hPair hReplacement eligible hRelation omega
  have hSetRelation : V.IsSetRelation I graph := by
    intro pair hMember
    obtain ⟨argument, value, _, _, hCode⟩ := (hGraph pair).mp hMember
    exact ⟨argument, value, hCode⟩
  refine ⟨graph, hOmega, hSetRelation, fun index value => ?_⟩
  constructor
  · rintro ⟨pair, hCode, hMember⟩
    obtain ⟨argument, output, hArgument, hRelation, hCode'⟩ := (hGraph pair).mp hMember
    rcases I.injective hCode hCode' with ⟨rfl, rfl⟩
    rcases hRelation with ⟨_, hRecursion⟩ | ⟨hNotArgument, _⟩
    · exact ⟨hArgument, hRecursion⟩
    · exact (hNotArgument hArgument).elim
  · rintro ⟨hIndex, hRecursion⟩
    obtain ⟨pair, hCode⟩ := I.total index value
    refine ⟨pair, hCode, (hGraph pair).mpr ?_⟩
    exact ⟨index, value, hIndex, Or.inl ⟨hIndex, hRecursion⟩, hCode⟩

theorem omegaOrbitGraph_unique
    {V : Structure.{u}} (hExt : Extensional V)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    {operator : V.Domain → V.Domain → Prop}
    {omega left right : V.Domain}
    (hLeft : IsOmegaOrbitGraph I operator omega left)
    (hRight : IsOmegaOrbitGraph I operator omega right) :
    left = right := by
  apply Structure.IsSetRelation.eq_of_pairMember_iff hExt hLeft.2.1 hRight.2.1
  intro index value
  exact (hLeft.2.2 index value).trans (hRight.2.2 index value).symm

theorem omegaOrbitGraph_isSetFunction
    {V : Structure.{u}} (hZF : V.Models ZF)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    {operator : V.Domain → V.Domain → Prop}
    (hOperator : V.IsClassFunctionOnTransfiniteSequences I operator)
    {omega graph : V.Domain}
    (hGraph : IsOmegaOrbitGraph I operator omega graph) :
    V.IsSetFunction I graph := by
  refine ⟨hGraph.2.1, fun index first second hFirst hSecond => ?_⟩
  exact recursionValue_unique_of_classFunction hZF I hOperator
    ((hGraph.2.2 index first).mp hFirst).2
    ((hGraph.2.2 index second).mp hSecond).2

theorem omegaOrbitGraph_isDomainOf
    {V : Structure.{u}} (hZF : V.Models ZF)
    {X : ClassPart V} (hReplacement : ClassReplacement X)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    {operator : V.Domain → V.Domain → Prop}
    (ho : X.Relates operator)
    (hOperator : V.IsClassFunctionOnTransfiniteSequences I operator)
    {omega graph : V.Domain}
    (hGraph : IsOmegaOrbitGraph I operator omega graph) :
    V.IsDomainOf I omega graph := by
  intro index
  constructor
  · intro hIndex
    obtain ⟨value, hValue⟩ :=
      omegaRecursionValue_exists hZF hReplacement I ho hOperator hGraph.1 index hIndex
    exact ⟨value, (hGraph.2.2 index value).mpr ⟨hIndex, hValue⟩⟩
  · rintro ⟨value, hPair⟩
    exact ((hGraph.2.2 index value).mp hPair).1

theorem omegaOrbitGraph_isSequenceOfLength
    {V : Structure.{u}} (hZF : V.Models ZF)
    {X : ClassPart V} (hReplacement : ClassReplacement X)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    {operator : V.Domain → V.Domain → Prop}
    (ho : X.Relates operator)
    (hOperator : V.IsClassFunctionOnTransfiniteSequences I operator)
    {omega graph : V.Domain}
    (hGraph : IsOmegaOrbitGraph I operator omega graph) :
    V.IsSequenceOfLength I graph omega :=
  ⟨hGraph.1.isOrdinal (ZF.modelsKP hZF),
    omegaOrbitGraph_isSetFunction hZF I hOperator hGraph,
    omegaOrbitGraph_isDomainOf hZF hReplacement I ho hOperator hGraph⟩

def IsCriticalSequenceGraph {V : Structure.{u}} (hZF : V.Models ZF)
    (R : ClassRelation V V) (critical omega graph : V.Domain) : Prop :=
  IsOmegaOrbitGraph (criticalPairInterpretation hZF)
    (CriticalStep hZF R critical) omega graph

theorem criticalSequenceGraph_exists
    {V : Structure.{u}} (hZF : V.Models ZF)
    {X : ClassPart V} (hReplacement : ClassReplacement X)
    {R : ClassRelation V V} (hr : X.Relates R) (hR : IsClassFunction R)
    (critical : V.Domain) {omega : V.Domain} (hOmega : V.IsOmega omega) :
    ∃ graph, IsCriticalSequenceGraph hZF R critical omega graph :=
  omegaRecursionGraph_exists hZF hReplacement
    (X.criticalOperator (criticalPairInterpretation hZF) hZF.1 hr critical)
    (criticalStep_isClassFunctionOnTransfiniteSequences hZF hR critical) hOmega

def IsCriticalSequenceSupremum {V : Structure.{u}}
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    (sequence supremum : V.Domain) : Prop :=
  ∃ range, V.IsRangeOf I range sequence ∧ V.IsUnionOf supremum range

theorem criticalSequenceSupremum_exists
    {V : Structure.{u}} (hZF : V.Models ZF)
    {X : ClassPart V} (hReplacement : ClassReplacement X)
    {R : ClassRelation V V} (hr : X.Relates R) (hR : IsClassFunction R)
    (critical : V.Domain) {omega graph : V.Domain}
    (hGraph : IsCriticalSequenceGraph hZF R critical omega graph) :
    ∃ supremum, IsCriticalSequenceSupremum
      (criticalPairInterpretation hZF) graph supremum := by
  let I := criticalPairInterpretation hZF
  have hOperator := criticalStep_isClassFunctionOnTransfiniteSequences hZF hR critical
  have hSequence : V.IsSequenceOfLength I graph omega :=
    omegaOrbitGraph_isSequenceOfLength hZF hReplacement I (X.criticalOperator I hZF.1 hr critical)
      hOperator hGraph
  obtain ⟨range, hRange⟩ :=
    ZF.exists_range_of_setFunction hZF I hSequence.2.1 hSequence.2.2
  obtain ⟨supremum, hUnion⟩ := KP.exists_union (ZF.modelsKP hZF) range
  exact ⟨supremum, range, hRange, hUnion⟩

def IsCriticalPoint {V : Structure.{u}}
    (j : ClassEmbedding V V) (critical : V.Domain) : Prop :=
  V.IsOrdinal critical ∧
    (∀ ordinal, V.mem ordinal critical → j.relation ordinal ordinal) ∧
    ¬ j.relation critical critical

def IsFixedOrdinal {V : Structure.{u}}
    (j : ClassEmbedding V V) (ordinal : V.Domain) : Prop :=
  V.IsOrdinal ordinal ∧ j.relation ordinal ordinal

def IsLeastFixedOrdinalAbove {V : Structure.{u}}
    (j : ClassEmbedding V V) (critical least : V.Domain) : Prop :=
  V.IsOrdinal critical ∧
    V.mem critical least ∧
    IsFixedOrdinal j least ∧
    ∀ ordinal, V.IsOrdinal ordinal → V.mem critical ordinal → IsFixedOrdinal j ordinal →
      V.mem least ordinal ∨ least = ordinal

theorem leastFixedOrdinalAbove_exists
    {V : Structure.{u}} (hZF : V.Models ZF)
    {X : ClassPart V} (hReplacement : ClassReplacement X)
    (j : ClassEmbedding V V) (hj : X.Relates j.relation) {critical upper : V.Domain}
    (hCritical : IsCriticalPoint j critical)
    (hCriticalUpper : V.mem critical upper)
    (hUpper : IsFixedOrdinal j upper) :
    ∃ least, IsLeastFixedOrdinalAbove j critical least := by
  have hKP := ZF.modelsKP hZF
  obtain ⟨bound, hBound⟩ := KP.exists_successor hKP upper
  have hBoundOrdinal : V.IsOrdinal bound :=
    KP.successor_isOrdinal hKP hUpper.1 hBound
  obtain ⟨fixedSet, hFixedSet⟩ := classSeparationOn hZF hReplacement bound
    (fun ordinal => V.mem critical ordinal ∧ IsFixedOrdinal j ordinal)
    (X.conj (X.memLeft critical (0 : Fin 1)) (X.conj (X.ordinal 0) (X.binaryAt hj 0 0)))
  have hUpperBound : V.mem upper bound :=
    (hBound upper).mpr (Or.inr fun _ => Iff.rfl)
  have hUpperSet : V.mem upper fixedSet :=
    (hFixedSet upper).mpr ⟨hUpperBound, hCriticalUpper, hUpper⟩
  obtain ⟨least, hLeastSet, hMinimal⟩ :=
    KP.mem_minimal_exists_d hKP ⟨upper, hUpperSet⟩
  obtain ⟨hLeastBound, hCriticalLeast, hLeastFixed⟩ :=
    (hFixedSet least).mp hLeastSet
  refine ⟨least, hCritical.1, hCriticalLeast, hLeastFixed, ?_⟩
  intro ordinal hOrdinal hCriticalOrdinal hFixed
  rcases KP.ordinal_trichotomy_l hKP hLeastFixed.1 hOrdinal with
    hEqual | hLeastOrdinal | hOrdinalLeast
  · exact Or.inr hEqual
  · exact Or.inl hLeastOrdinal
  · have hOrdinalBound : V.mem ordinal bound :=
      hBoundOrdinal.transitive least hLeastBound ordinal hOrdinalLeast
    have hOrdinalSet : V.mem ordinal fixedSet :=
      (hFixedSet ordinal).mpr ⟨hOrdinalBound, hCriticalOrdinal, hFixed⟩
    exact False.elim <| hMinimal ordinal hOrdinalSet hOrdinalLeast

end NBG
end SetTheory
end Reinhardt
