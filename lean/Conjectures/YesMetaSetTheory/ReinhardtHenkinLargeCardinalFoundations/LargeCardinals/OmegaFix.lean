import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.LargeCardinals.OrdinalTransport
import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.LargeCardinals.ProtoOmegaHugeSupremum
import YesMetaZFC.SetTheory.Extension
import YesMetaZFC.SetTheory.Foundation
import YesMetaZFC.SetTheory.Ord

namespace Reinhardt.LargeCardinals.OmegaFix

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open Reinhardt.SetTheory.NBG
open Reinhardt.LargeCardinals.ProtoOmegaHuge
open Reinhardt.LargeCardinals.OrdinalTransport
open Reinhardt.LargeCardinals.ProtoOmegaHugeSupremum

universe u

private def anchoredEnv {S : Structure.{u}} (anchor : S.Domain) : Env S 0 where
  bound := Fin.elim0
  free := fun _ => anchor

private theorem anchoredEnvRel {S : Structure.{u}} {T : Structure.{u}}
    (embedding : ClassEmbedding S T) {source : S.Domain} {target : T.Domain}
    (hSource : embedding.relation source target) :
    EnvRel embedding (anchoredEnv source) (anchoredEnv target) :=
  ⟨fun index => Fin.elim0 index, fun _ => hSource⟩

theorem target_empty_iff
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hTransitive : ClassTransitive V C)
    {empty : (Target V C hC).Domain} :
    (∀ value : (Target V C hC).Domain,
      ¬ (Target V C hC).mem value empty) ↔
      ∀ value : V.Domain, ¬ V.mem value empty.val := by
  constructor
  · intro hEmpty value hValue
    have hValueC : C value := hTransitive value empty.val empty.property hValue
    exact hEmpty ⟨value, hValueC⟩ hValue
  · intro hEmpty value hValue
    exact hEmpty value.val hValue

theorem target_sameMembers_iff
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hTransitive : ClassTransitive V C)
    {left right : (Target V C hC).Domain} :
    (Target V C hC).SameMembers left right ↔
      V.SameMembers left.val right.val :=
  classStructure_sameMembers_iff hTransitive left.property right.property

theorem target_successorOf_iff
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hExtV : Extensional V) (hTransitive : ClassTransitive V C)
    {successor predecessor : (Target V C hC).Domain} :
    (Target V C hC).SuccessorOf successor predecessor ↔
      V.SuccessorOf successor.val predecessor.val := by
  constructor
  · intro hSuccessor value
    constructor
    · intro hValue
      have hValueC : C value :=
        hTransitive value successor.val successor.property hValue
      rcases (hSuccessor ⟨value, hValueC⟩).mp hValue with hPredecessor | hSame
      · exact Or.inl hPredecessor
      · exact Or.inr
          ((target_sameMembers_iff hTransitive
            (left := ⟨value, hValueC⟩) (right := predecessor)).mp hSame)
    · intro hValue
      rcases hValue with hPredecessor | hSame
      · have hValueC : C value :=
          hTransitive value predecessor.val predecessor.property hPredecessor
        exact (hSuccessor ⟨value, hValueC⟩).mpr (Or.inl hPredecessor)
      · have hValueEq : value = predecessor.val :=
          hExtV.eq_of_same_members value predecessor.val hSame
        have hValueC : C value := by
          rw [hValueEq]
          exact predecessor.property
        exact (hSuccessor ⟨value, hValueC⟩).mpr
          (Or.inr ((target_sameMembers_iff hTransitive
            (left := ⟨value, hValueC⟩) (right := predecessor)).mpr hSame))
  · intro hSuccessor value
    have hValue := hSuccessor value.val
    constructor
    · intro hValueMem
      rcases hValue.mp hValueMem with hPredecessor | hSame
      · exact Or.inl hPredecessor
      · exact Or.inr
          ((target_sameMembers_iff hTransitive (left := value) (right := predecessor)).mpr hSame)
    · intro hValueMem
      rcases hValueMem with hPredecessor | hSame
      · exact hValue.mpr (Or.inl hPredecessor)
      · exact hValue.mpr
          (Or.inr ((target_sameMembers_iff hTransitive (left := value) (right := predecessor)).mp hSame))

theorem target_isInductive_iff
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (hExtV : Extensional V) (hTransitive : ClassTransitive V C)
    {set : (Target V C hC).Domain} :
    (Target V C hC).IsInductive set ↔ V.IsInductive set.val := by
  constructor
  · rintro ⟨⟨empty, hEmpty, hEmptySet⟩, hSuccessor⟩
    refine ⟨⟨empty.val, ?_, hEmptySet⟩, ?_⟩
    · intro value hValue
      have hValueC : C value := hTransitive value empty.val empty.property hValue
      exact hEmpty ⟨value, hValueC⟩ hValue
    · intro predecessor hPredecessor
      have hPredecessorC : C predecessor :=
        hTransitive predecessor set.val set.property hPredecessor
      obtain ⟨successor, hSuccessorOf, hSuccessorSet⟩ :=
        hSuccessor ⟨predecessor, hPredecessorC⟩ hPredecessor
      exact ⟨successor.val,
        (target_successorOf_iff hExtV hTransitive).mp hSuccessorOf,
        hSuccessorSet⟩
  · rintro ⟨⟨empty, hEmpty, hEmptySet⟩, hSuccessor⟩
    have hEmptyC : C empty := hTransitive empty set.val set.property hEmptySet
    refine ⟨⟨⟨empty, hEmptyC⟩, ?_, hEmptySet⟩, ?_⟩
    · intro value hValue
      exact hEmpty value.val hValue
    · intro predecessor hPredecessor
      obtain ⟨successor, hSuccessorOf, hSuccessorSet⟩ :=
        hSuccessor predecessor.val hPredecessor
      have hSuccessorC : C successor :=
        hTransitive successor set.val set.property hSuccessorSet
      exact ⟨⟨successor, hSuccessorC⟩,
        (target_successorOf_iff hExtV hTransitive).mpr hSuccessorOf,
        hSuccessorSet⟩

theorem empty_iff_of_relation
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hElementary : embedding.Elementary)
    {empty : V.Domain} {emptyImage : (Target V C hC).Domain}
    (hEmpty : embedding.relation empty emptyImage) :
    (∀ value, ¬ V.mem value empty) ↔
      ∀ value : (Target V C hC).Domain,
        ¬ (Target V C hC).mem value emptyImage := by
  let sourceEnv := (anchoredEnv empty).push empty
  let targetEnv := (anchoredEnv emptyImage).push emptyImage
  have hEnv : EnvRel embedding sourceEnv targetEnv :=
    (anchoredEnvRel embedding hEmpty).push hEmpty
  have hFormula :=
    hElementary (Formula.isEmpty (.bound 0)) sourceEnv targetEnv hEnv
  rw [Formula.satisfies_isEmpty_iff, Formula.satisfies_isEmpty_iff] at hFormula
  exact hFormula

theorem successorOf_iff_of_relation
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hElementary : embedding.Elementary)
    {successor predecessor : V.Domain}
    {successorImage predecessorImage : (Target V C hC).Domain}
    (hSuccessor : embedding.relation successor successorImage)
    (hPredecessor : embedding.relation predecessor predecessorImage) :
    V.SuccessorOf successor predecessor ↔
      (Target V C hC).SuccessorOf successorImage predecessorImage := by
  let sourceEnv := ((anchoredEnv predecessor).push predecessor).push successor
  let targetEnv :=
    ((anchoredEnv predecessorImage).push predecessorImage).push successorImage
  have hEnv : EnvRel embedding sourceEnv targetEnv :=
    ((anchoredEnvRel embedding hPredecessor).push hPredecessor).push hSuccessor
  have hFormula :=
    hElementary (Formula.isSuccessor (.bound 0) (.bound 1))
      sourceEnv targetEnv hEnv
  rw [Formula.satisfies_isSuccessor_iff, Formula.satisfies_isSuccessor_iff] at hFormula
  exact hFormula

theorem image_eq_omega
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hElementary : embedding.Elementary)
    (hTransitive : ClassTransitive V C)
    (hV : V.Models ZF)
    (hTargetZF : (Target V C hC).Models ZF)
    {omega : V.Domain} {omegaImage : (Target V C hC).Domain}
    (hOmega : V.IsOmega omega)
    (hOmegaImage : embedding.relation omega omegaImage) :
    omegaImage.val = omega := by
  have hKP : V.Models KP := ZF.modelsKP hV
  have hTargetKP : (Target V C hC).Models KP := ZF.modelsKP hTargetZF
  have hOmegaOrdinal : V.IsOrdinal omega := hOmega.isOrdinal hKP
  have hOmegaTarget : (Target V C hC).IsOmega omegaImage :=
    (omega_iff_of_relation embedding hElementary hOmegaImage).mp hOmega
  have hImageInductive : V.IsInductive omegaImage.val :=
    (target_isInductive_iff hV.1 hTransitive).mp hOmegaTarget.1
  have hImageOrdinal : V.IsOrdinal omegaImage.val :=
    classEmbedding_image_isOrdinal embedding hElementary hTransitive hKP
      hOmegaOrdinal hOmegaImage
  rcases KP.ordinal_trichotomy_l hKP hOmegaOrdinal hImageOrdinal with
    hEqual | hOmegaBelow | hImageBelow
  · exact hEqual.symm
  · have hOmegaC : C omega :=
      hTransitive omega omegaImage.val omegaImage.property hOmegaBelow
    have hOmegaTargetInductive :
        (Target V C hC).IsInductive ⟨omega, hOmegaC⟩ :=
      (target_isInductive_iff hV.1 hTransitive).mpr hOmega.1
    have hImageSubsetOmega :
        (Target V C hC).MemberSubset omegaImage ⟨omega, hOmegaC⟩ :=
      hOmegaTarget.2 ⟨omega, hOmegaC⟩ hOmegaTargetInductive
    have hSelf :
        (Target V C hC).mem ⟨omega, hOmegaC⟩ ⟨omega, hOmegaC⟩ :=
      hImageSubsetOmega ⟨omega, hOmegaC⟩ hOmegaBelow
    exact False.elim (KP.mem_irrefl_d hTargetKP ⟨omega, hOmegaC⟩ hSelf)
  · have hOmegaSubsetImage : V.MemberSubset omega omegaImage.val :=
      hOmega.2 omegaImage.val hImageInductive
    have hSelf : V.mem omegaImage.val omegaImage.val :=
      hOmegaSubsetImage omegaImage.val hImageBelow
    exact False.elim (KP.mem_irrefl_d hKP omegaImage.val hSelf)

theorem image_isOmega_ambient
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hElementary : embedding.Elementary)
    (hTransitive : ClassTransitive V C)
    (hV : V.Models ZF)
    (hTargetZF : (Target V C hC).Models ZF)
    {omega : V.Domain} {omegaImage : (Target V C hC).Domain}
    (hOmega : V.IsOmega omega)
    (hOmegaImage : embedding.relation omega omegaImage) :
    V.IsOmega omegaImage.val := by
  rw [image_eq_omega embedding hElementary hTransitive hV hTargetZF
    hOmega hOmegaImage]
  exact hOmega

theorem omega_fixed
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hElementary : embedding.Elementary)
    (hTransitive : ClassTransitive V C)
    (hV : V.Models ZF)
    (hTargetZF : (Target V C hC).Models ZF)
    {omega : V.Domain}
    (hOmega : V.IsOmega omega) :
    RelationFixesAt V C hC embedding.relation omega := by
  intro omegaImage hOmegaImage
  have hAmbient : V.IsOmega omegaImage.val :=
    image_isOmega_ambient embedding hElementary hTransitive hV hTargetZF
      hOmega hOmegaImage
  exact Structure.IsOmega.eq_l hV.1 hAmbient hOmega

theorem relation_fixes_empty
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hElementary : embedding.Elementary)
    (hTransitive : ClassTransitive V C)
    (hExtV : Extensional V)
    {empty : V.Domain}
    (hEmpty : ∀ value, ¬ V.mem value empty) :
    RelationFixesAt V C hC embedding.relation empty := by
  intro emptyImage hEmptyImage
  have hTargetEmpty :
      ∀ value : (Target V C hC).Domain,
        ¬ (Target V C hC).mem value emptyImage :=
    (empty_iff_of_relation embedding hElementary hEmptyImage).mp hEmpty
  have hAmbientEmpty : ∀ value : V.Domain, ¬ V.mem value emptyImage.val :=
    (target_empty_iff hTransitive).mp hTargetEmpty
  exact hExtV.eq_of_empty_l hAmbientEmpty hEmpty

theorem relation_fixes_successor
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hElementary : embedding.Elementary)
    (hTransitive : ClassTransitive V C)
    (hExtV : Extensional V)
    {predecessor successor : V.Domain}
    (hPredecessorFixed :
      RelationFixesAt V C hC embedding.relation predecessor)
    (hSuccessor : V.SuccessorOf successor predecessor) :
    RelationFixesAt V C hC embedding.relation successor := by
  intro successorImage hSuccessorImage
  obtain ⟨predecessorImage, hPredecessorImage⟩ :=
    embedding.isFunction.total predecessor
  have hPredecessorImageVal : predecessorImage.val = predecessor :=
    hPredecessorFixed predecessorImage hPredecessorImage
  have hTargetSuccessor :
      (Target V C hC).SuccessorOf successorImage predecessorImage :=
    (successorOf_iff_of_relation embedding hElementary
      hSuccessorImage hPredecessorImage).mp hSuccessor
  have hAmbientSuccessor :
      V.SuccessorOf successorImage.val predecessorImage.val :=
    (target_successorOf_iff hExtV hTransitive).mp hTargetSuccessor
  rw [hPredecessorImageVal] at hAmbientSuccessor
  exact Structure.SuccessorOf.eq hExtV hAmbientSuccessor hSuccessor

theorem naturals_fixed
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hElementary : embedding.Elementary)
    (hTransitive : ClassTransitive V C)
    (hExtV : Extensional V)
    {X : ClassPart V} (hSeparation : ClassSeparation X)
    (hjX : X.Relates (AmbientImage embedding))
    {omega : V.Domain}
    (hOmega : V.IsOmega omega) :
    FixesAllNaturals V C hC embedding.relation omega := by
  let property : V.Domain → Prop := fun natural =>
    RelationFixesAt V C hC embedding.relation natural
  have hPropertySet : ∃ propertySet, ∀ value,
      V.mem value propertySet ↔ V.mem value omega ∧ property value := by
    have hp : X.Contains property := by
      apply X.congr (X.binaryAt hjX (0 : Fin 1) 0)
      intro t
      constructor
      · rintro ⟨hTarget, hRel⟩ image himage
        exact congrArg Subtype.val (embedding.isFunction.functional himage hRel)
      · intro hf
        obtain ⟨image, hi⟩ := embedding.isFunction.total (t 0)
        have hi' : AmbientImage embedding (t 0) image.val := ⟨image.property, hi⟩
        exact (hf image hi : image.val = t 0) ▸ hi'
    exact hSeparation hp omega
  have hAll : ∀ natural, V.mem natural omega → property natural := by
    apply hOmega.induction property hPropertySet
    · intro empty hEmpty
      exact relation_fixes_empty embedding hElementary hTransitive hExtV hEmpty
    · intro predecessor hPredecessorOmega hPredecessorFixed successor hSuccessor
      exact relation_fixes_successor embedding hElementary hTransitive hExtV
        hPredecessorFixed hSuccessor
  intro natural hNatural
  exact hAll natural hNatural

theorem omega_and_naturals_fixed
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hElementary : embedding.Elementary)
    (hTransitive : ClassTransitive V C)
    (hV : V.Models ZF)
    (hTargetZF : (Target V C hC).Models ZF)
    {X : ClassPart V} (hSeparation : ClassSeparation X)
    (hjX : X.Relates (AmbientImage embedding))
    {omega : V.Domain}
    (hOmega : V.IsOmega omega) :
    RelationFixesAt V C hC embedding.relation omega ∧
      FixesAllNaturals V C hC embedding.relation omega := by
  exact ⟨omega_fixed embedding hElementary hTransitive hV hTargetZF hOmega,
    naturals_fixed embedding hElementary hTransitive hV.1 hSeparation hjX hOmega⟩

theorem exists_omega_and_naturals_fixed
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    (embedding : VToMEmbedding V C hC)
    (hElementary : embedding.Elementary)
    (hTransitive : ClassTransitive V C)
    (hV : V.Models ZF)
    (hTargetZF : (Target V C hC).Models ZF)
    {X : ClassPart V} (hSeparation : ClassSeparation X)
    (hjX : X.Relates (AmbientImage embedding)) :
    ∃ omega,
      V.IsOmega omega ∧
        RelationFixesAt V C hC embedding.relation omega ∧
        FixesAllNaturals V C hC embedding.relation omega := by
  obtain ⟨omega, hOmega⟩ := ZF.exists_omega hV
  exact ⟨omega, hOmega,
    omega_and_naturals_fixed embedding hElementary hTransitive hV hTargetZF
      hSeparation hjX hOmega⟩

end Reinhardt.LargeCardinals.OmegaFix
