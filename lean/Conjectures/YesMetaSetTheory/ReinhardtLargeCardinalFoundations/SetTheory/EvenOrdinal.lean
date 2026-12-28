import YesMetaZFC.SetTheory.Ord.NaturalPrime

namespace Reinhardt.SetTheory

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project

universe u

def DoubleSuccessorOf (M : Structure.{u}) (later earlier : M.Domain) : Prop :=
  ∃ middle, M.SuccessorOf middle earlier ∧ M.SuccessorOf later middle

theorem doubleSuccessorOf_eq_l {M : Structure.{u}} (hE : Extensional M)
    {later₁ later₂ earlier : M.Domain}
    (h₁ : DoubleSuccessorOf M later₁ earlier)
    (h₂ : DoubleSuccessorOf M later₂ earlier) : later₁ = later₂ := by
  rcases h₁ with ⟨middle₁, hMiddle₁, hLater₁⟩
  rcases h₂ with ⟨middle₂, hMiddle₂, hLater₂⟩
  have hMiddle : middle₁ = middle₂ := Structure.SuccessorOf.eq hE hMiddle₁ hMiddle₂
  cases hMiddle
  exact Structure.SuccessorOf.eq hE hLater₁ hLater₂

theorem doubleSuccessorOf_exists_l {M : Structure.{u}} (hKP : M.Models KP)
    (earlier : M.Domain) : ∃ later, DoubleSuccessorOf M later earlier := by
  obtain ⟨middle, hMiddle⟩ := KP.exists_successor hKP earlier
  obtain ⟨later, hLater⟩ := KP.exists_successor hKP middle
  exact ⟨later, middle, hMiddle, hLater⟩

theorem doubleSuccessorOf_isOrdinal_l {M : Structure.{u}} (hKP : M.Models KP)
    {later earlier : M.Domain} (hEarlier : M.IsOrdinal earlier)
    (hLater : DoubleSuccessorOf M later earlier) : M.IsOrdinal later := by
  rcases hLater with ⟨middle, hMiddle, hLater⟩
  exact KP.successor_isOrdinal hKP
    (KP.successor_isOrdinal hKP hEarlier hMiddle) hLater

def IsEvenTail {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M) (two n tail : M.Domain) : Prop :=
  M.IsOrdinalMultiplication I tail two n

def IsEvenOrdinalAt {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M) (two epsilon lambda n : M.Domain) : Prop :=
  ∃ tail, IsEvenTail I two n tail ∧ M.IsOrdinalAddition I epsilon lambda tail

def IsEvenOrdinal {M : Structure.{u}} {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation M) (epsilon : M.Domain) : Prop :=
  ∃ omega two lambda n,
    M.IsOmega omega ∧ M.IsOrdinalTwo two ∧ M.IsLimitOrdinal lambda ∧
      M.mem n omega ∧ IsEvenOrdinalAt I two epsilon lambda n

private theorem ordinalAddition_eq_l {M : Structure.{u}} (hZF : M.Models ZF)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {left right first second : M.Domain} (hRight : M.IsOrdinal right)
    (hFirst : M.IsOrdinalAddition I first left right)
    (hSecond : M.IsOrdinalAddition I second left right) : first = second := by
  obtain ⟨_, _, hUnique⟩ := ZF.ordinalAddition_existsUnique hZF I left hRight
  exact (hUnique first hFirst).trans (hUnique second hSecond).symm

private theorem ordinalMultiplication_eq_l {M : Structure.{u}} (hZF : M.Models ZF)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {left right first second : M.Domain} (hRight : M.IsOrdinal right)
    (hFirst : M.IsOrdinalMultiplication I first left right)
    (hSecond : M.IsOrdinalMultiplication I second left right) : first = second := by
  obtain ⟨_, _, hUnique⟩ := ZF.ordinalMultiplication_existsUnique hZF I left hRight
  exact (hUnique first hFirst).trans (hUnique second hSecond).symm

theorem ordinalTwo_mem_omega_l {M : Structure.{u}} (hZF : M.Models ZF)
    {omega two : M.Domain} (hOmega : M.IsOmega omega)
    (hTwo : M.IsOrdinalTwo two) : M.mem two omega := by
  obtain ⟨zero, hZero, hZeroMem⟩ := hOmega.1.1
  obtain ⟨one, hOneStep, hOneMem⟩ := hOmega.1.2 zero hZeroMem
  obtain ⟨selectedTwo, hSelectedTwoStep, hSelectedTwoMem⟩ := hOmega.1.2 one hOneMem
  have hOne : M.IsOrdinalOne one := ⟨zero, hZero, hOneStep⟩
  obtain ⟨givenOne, hGivenOne, hGivenTwoStep⟩ := hTwo
  have hOneEq : givenOne = one := Structure.IsOrdinalOne.eq hZF.1 hGivenOne hOne
  have hTwoEq : two = selectedTwo := by
    rw [hOneEq] at hGivenTwoStep
    exact Structure.SuccessorOf.eq hZF.1 hGivenTwoStep hSelectedTwoStep
  rw [hTwoEq]
  exact hSelectedTwoMem

theorem successor_mem_omega_l {M : Structure.{u}} (hE : Extensional M)
    {omega predecessor successor : M.Domain} (hOmega : M.IsOmega omega)
    (hPredecessor : M.mem predecessor omega)
    (hSuccessor : M.SuccessorOf successor predecessor) : M.mem successor omega := by
  obtain ⟨selected, hSelectedStep, hSelectedMem⟩ := hOmega.1.2 predecessor hPredecessor
  have hEq : successor = selected := Structure.SuccessorOf.eq hE hSuccessor hSelectedStep
  rw [hEq]
  exact hSelectedMem

theorem evenTail_zero_l {M : Structure.{u}} (hZF : M.Models ZF)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {two zero tail : M.Domain} (hTwo : M.IsOrdinalTwo two)
    (hZero : ∀ value, ¬ M.mem value zero) :
    IsEvenTail I two zero tail ↔ ∀ value, ¬ M.mem value tail := by
  change M.IsOrdinalMultiplication I tail two zero ↔ ∀ value, ¬ M.mem value tail
  exact ZF.ordinalMultiplication_zero_iff hZF I
    (hTwo.isOrdinal (ZF.modelsKP hZF)) hZero

theorem evenTail_iff_add_self_l {M : Structure.{u}} (hZF : M.Models ZF)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {omega two n tail : M.Domain} (hOmega : M.IsOmega omega)
    (hTwo : M.IsOrdinalTwo two) (hn : M.mem n omega) :
    IsEvenTail I two n tail ↔ M.IsOrdinalAddition I tail n n := by
  have hKP := ZF.modelsKP hZF
  have hTwoMem := ordinalTwo_mem_omega_l hZF hOmega hTwo
  have hTwoOrdinal := hTwo.isOrdinal hKP
  have hnOrdinal := hOmega.members_areOrdinals hKP n hn
  obtain ⟨one, hOne, hTwoStep⟩ := hTwo
  have hOneOrdinal := KP.ordinalOne_isOrdinal hKP hOne
  have read {value : M.Domain} (hMul : M.IsOrdinalMultiplication I value two n) :
      M.IsOrdinalAddition I value n n := by
    obtain ⟨reversed, hReversed, _⟩ :=
      ZF.ordinalMultiplication_existsUnique hZF I n hTwoOrdinal
    have hEq := Structure.natural_mul_comm hZF I hOmega hTwoMem hn hMul hReversed
    subst reversed
    obtain ⟨previous, hPrevious, hAdd⟩ :=
      (ZF.ordinalMultiplication_successor_iff hZF I hnOrdinal hOneOrdinal hTwoStep).mp hReversed
    have hPreviousEq := ZF.ordinalMultiplication_one_right hZF I hnOrdinal hOne hPrevious
    exact hPreviousEq ▸ hAdd
  constructor
  · exact read
  · intro hAdd
    obtain ⟨product, hProduct, _⟩ :=
      ZF.ordinalMultiplication_existsUnique hZF I two hnOrdinal
    obtain ⟨_, _, hUnique⟩ := ZF.ordinalAddition_existsUnique hZF I n hnOrdinal
    have hEq := (hUnique product (read hProduct)).trans (hUnique tail hAdd).symm
    change M.IsOrdinalMultiplication I tail two n
    exact hEq ▸ hProduct

theorem evenOrdinalAt_zero_l {M : Structure.{u}} (hZF : M.Models ZF)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {two epsilon lambda zero : M.Domain} (hTwo : M.IsOrdinalTwo two)
    (hZero : ∀ value, ¬ M.mem value zero) :
    IsEvenOrdinalAt I two epsilon lambda zero ↔ epsilon = lambda := by
  constructor
  · rintro ⟨tail, hTail, hEpsilon⟩
    have hTailEmpty := (evenTail_zero_l hZF I hTwo hZero).mp hTail
    exact (ZF.ordinalAddition_zero_iff hZF I hTailEmpty).mp hEpsilon
  · intro hEpsilonEq
    refine ⟨zero, (evenTail_zero_l hZF I hTwo hZero).mpr hZero, ?_⟩
    rw [hEpsilonEq]
    exact (ZF.ordinalAddition_zero_iff hZF I hZero).mpr rfl

theorem evenOrdinalAt_exists_l {M : Structure.{u}} (hZF : M.Models ZF)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {omega two lambda n : M.Domain} (hOmega : M.IsOmega omega)
    (hTwo : M.IsOrdinalTwo two) (hn : M.mem n omega) :
    ∃ epsilon, IsEvenOrdinalAt I two epsilon lambda n := by
  have hKP := ZF.modelsKP hZF
  have hnOrdinal := hOmega.members_areOrdinals hKP n hn
  obtain ⟨tail, hTail, _⟩ := ZF.ordinalMultiplication_existsUnique hZF I two hnOrdinal
  have hTailOrdinal := ZF.ordinalMultiplication_isOrdinal hZF I
    (hTwo.isOrdinal hKP) hnOrdinal hTail
  obtain ⟨epsilon, hEpsilon, _⟩ :=
    ZF.ordinalAddition_existsUnique hZF I lambda hTailOrdinal
  exact ⟨epsilon, tail, hTail, hEpsilon⟩

theorem evenOrdinalAt_unique_l {M : Structure.{u}} (hZF : M.Models ZF)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {omega two lambda n epsilon₁ epsilon₂ : M.Domain}
    (hOmega : M.IsOmega omega) (hTwo : M.IsOrdinalTwo two) (hn : M.mem n omega)
    (h₁ : IsEvenOrdinalAt I two epsilon₁ lambda n)
    (h₂ : IsEvenOrdinalAt I two epsilon₂ lambda n) : epsilon₁ = epsilon₂ := by
  rcases h₁ with ⟨tail₁, hTail₁, hEpsilon₁⟩
  rcases h₂ with ⟨tail₂, hTail₂, hEpsilon₂⟩
  have hKP := ZF.modelsKP hZF
  have hnOrdinal := hOmega.members_areOrdinals hKP n hn
  have hTailEq := ordinalMultiplication_eq_l hZF I hnOrdinal hTail₁ hTail₂
  subst tail₂
  have hTailOrdinal := ZF.ordinalMultiplication_isOrdinal hZF I
    (hTwo.isOrdinal hKP) hnOrdinal hTail₁
  exact ordinalAddition_eq_l hZF I hTailOrdinal hEpsilon₁ hEpsilon₂

theorem evenTail_succ_l {M : Structure.{u}} (hZF : M.Models ZF)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {omega two n nSucc tail tailSucc : M.Domain}
    (hOmega : M.IsOmega omega) (hTwo : M.IsOrdinalTwo two) (hn : M.mem n omega)
    (hSucc : M.SuccessorOf nSucc n)
    (hTail : IsEvenTail I two n tail)
    (hTailSucc : IsEvenTail I two nSucc tailSucc) :
    DoubleSuccessorOf M tailSucc tail := by
  have hnSucc := successor_mem_omega_l hZF.1 hOmega hn hSucc
  have hnOrdinal := hOmega.members_areOrdinals (ZF.modelsKP hZF) n hn
  have hTailAdd := (evenTail_iff_add_self_l hZF I hOmega hTwo hn).mp hTail
  have hTailSuccAdd :=
    (evenTail_iff_add_self_l hZF I hOmega hTwo hnSucc).mp hTailSucc
  obtain ⟨middle, hMiddle, hTailSuccStep⟩ :=
    (ZF.ordinalAddition_successor_iff hZF I hnOrdinal hSucc).mp hTailSuccAdd
  have hMiddleStep := Structure.natural_add_left_successor hZF I
    hOmega hn hSucc hn hTailAdd hMiddle
  exact ⟨middle, hMiddleStep, hTailSuccStep⟩

theorem evenOrdinalAt_succ_l {M : Structure.{u}} (hZF : M.Models ZF)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {omega two lambda n nSucc epsilon epsilonSucc : M.Domain}
    (hOmega : M.IsOmega omega) (hTwo : M.IsOrdinalTwo two) (hn : M.mem n omega)
    (hSucc : M.SuccessorOf nSucc n)
    (hAt : IsEvenOrdinalAt I two epsilon lambda n)
    (hAtSucc : IsEvenOrdinalAt I two epsilonSucc lambda nSucc) :
    DoubleSuccessorOf M epsilonSucc epsilon := by
  rcases hAt with ⟨tail, hTail, hEpsilon⟩
  rcases hAtSucc with ⟨tailSucc, hTailSucc, hEpsilonSucc⟩
  have hKP := ZF.modelsKP hZF
  have hnOrdinal := hOmega.members_areOrdinals hKP n hn
  have hTailOrdinal := ZF.ordinalMultiplication_isOrdinal hZF I
    (hTwo.isOrdinal hKP) hnOrdinal hTail
  obtain ⟨tailMiddle, hTailMiddle, hTailSuccStep⟩ :=
    evenTail_succ_l hZF I hOmega hTwo hn hSucc hTail hTailSucc
  have hTailMiddleOrdinal := KP.successor_isOrdinal hKP hTailOrdinal hTailMiddle
  obtain ⟨epsilonMiddle, hEpsilonMiddle, _⟩ :=
    ZF.ordinalAddition_existsUnique hZF I lambda hTailMiddleOrdinal
  obtain ⟨epsilonPrevious, hEpsilonPrevious, hEpsilonMiddleStep⟩ :=
    (ZF.ordinalAddition_successor_iff hZF I hTailOrdinal hTailMiddle).mp hEpsilonMiddle
  have hPreviousEq := ordinalAddition_eq_l hZF I hTailOrdinal hEpsilonPrevious hEpsilon
  rw [hPreviousEq] at hEpsilonMiddleStep
  obtain ⟨selectedMiddle, hSelectedMiddle, hEpsilonSuccStep⟩ :=
    (ZF.ordinalAddition_successor_iff hZF I hTailMiddleOrdinal hTailSuccStep).mp hEpsilonSucc
  have hMiddleEq := ordinalAddition_eq_l hZF I hTailMiddleOrdinal hSelectedMiddle hEpsilonMiddle
  rw [hMiddleEq] at hEpsilonSuccStep
  exact ⟨epsilonMiddle, hEpsilonMiddleStep, hEpsilonSuccStep⟩

theorem evenOrdinalAt_succ_iff_l {M : Structure.{u}} (hZF : M.Models ZF)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {omega two lambda n nSucc epsilonSucc : M.Domain}
    (hOmega : M.IsOmega omega) (hTwo : M.IsOrdinalTwo two) (hn : M.mem n omega)
    (hSucc : M.SuccessorOf nSucc n) :
    IsEvenOrdinalAt I two epsilonSucc lambda nSucc ↔
      ∃ epsilon, IsEvenOrdinalAt I two epsilon lambda n ∧
        DoubleSuccessorOf M epsilonSucc epsilon := by
  constructor
  · intro hAtSucc
    obtain ⟨epsilon, hAt⟩ := evenOrdinalAt_exists_l hZF I hOmega hTwo hn
    exact ⟨epsilon, hAt,
      evenOrdinalAt_succ_l hZF I hOmega hTwo hn hSucc hAt hAtSucc⟩
  · rintro ⟨epsilon, hAt, hDouble⟩
    have hnSucc := successor_mem_omega_l hZF.1 hOmega hn hSucc
    obtain ⟨selectedEpsilonSucc, hSelectedAtSucc⟩ :=
      evenOrdinalAt_exists_l hZF I hOmega hTwo hnSucc
    have hSelectedDouble := evenOrdinalAt_succ_l hZF I
      hOmega hTwo hn hSucc hAt hSelectedAtSucc
    have hEq := doubleSuccessorOf_eq_l hZF.1 hDouble hSelectedDouble
    rw [hEq]
    exact hSelectedAtSucc

theorem evenOrdinal_exists_l {M : Structure.{u}} (hZF : M.Models ZF)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {omega lambda n : M.Domain} (hOmega : M.IsOmega omega)
    (hLambda : M.IsLimitOrdinal lambda) (hn : M.mem n omega) :
    ∃ epsilon, IsEvenOrdinal I epsilon := by
  obtain ⟨zero, hZero, hZeroMem⟩ := hOmega.1.1
  obtain ⟨one, hOneStep, hOneMem⟩ := hOmega.1.2 zero hZeroMem
  obtain ⟨two, hTwoStep, _⟩ := hOmega.1.2 one hOneMem
  have hOne : M.IsOrdinalOne one := ⟨zero, hZero, hOneStep⟩
  have hTwo : M.IsOrdinalTwo two := ⟨one, hOne, hTwoStep⟩
  obtain ⟨epsilon, hAt⟩ := evenOrdinalAt_exists_l hZF I hOmega hTwo hn
  exact ⟨epsilon, omega, two, lambda, n, hOmega, hTwo, hLambda, hn, hAt⟩

theorem evenOrdinal_isOrdinal_l {M : Structure.{u}} (hZF : M.Models ZF)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {epsilon : M.Domain} (hEven : IsEvenOrdinal I epsilon) : M.IsOrdinal epsilon := by
  rcases hEven with ⟨omega, two, lambda, n, hOmega, hTwo, hLambda, hn, hAt⟩
  rcases hAt with ⟨tail, hTail, hEpsilon⟩
  have hKP := ZF.modelsKP hZF
  have hnOrdinal := hOmega.members_areOrdinals hKP n hn
  have hTailOrdinal := ZF.ordinalMultiplication_isOrdinal hZF I
    (hTwo.isOrdinal hKP) hnOrdinal hTail
  exact ZF.ordinalAddition_isOrdinal hZF I hLambda.1 hTailOrdinal hEpsilon

end Reinhardt.SetTheory
