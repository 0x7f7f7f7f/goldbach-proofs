import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.SetTheory.NBG.ClassRecursion
import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.Logic.DefinableClassRestriction
import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.LargeCardinals.ProtoOmegaHuge
import YesMetaZFC.SetTheory.Ord
import YesMetaZFC.SetTheory.KP.Ordinal

namespace Reinhardt
namespace LargeCardinals
namespace OrdinalTransport

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open Reinhardt.SetTheory.NBG
open Reinhardt.Logic
open Reinhardt.LargeCardinals.ProtoOmegaHuge

universe u v

theorem relation_isOrdinal_iff
    {S : Structure.{u}} {T : Structure.{v}}
    (j : ClassEmbedding S T) (hj : j.Elementary)
    {source : S.Domain} {target : T.Domain}
    (hRelation : j.relation source target) :
    S.IsOrdinal source ↔ T.IsOrdinal target := by
  let sourceEnv : Env S 1 :=
    { bound := fun _ => source
      free := fun _ => source }
  let targetEnv : Env T 1 :=
    { bound := fun _ => target
      free := fun _ => target }
  have hFormula :=
    classEmbedding_elementary_freeClosed j hj
      (Formula.isOrdinal (.newest : Term 1))
      (Formula.isOrdinal_freeClosed (.newest : Term 1) rfl)
      sourceEnv targetEnv (fun _ => hRelation)
  rw [Formula.satisfies_isOrdinal_iff, Formula.satisfies_isOrdinal_iff] at hFormula
  exact hFormula

theorem classStructure_sameMembers_iff
    {V : Structure.{u}} {M : Class V} {hM : ∃ value, M value}
    (hTrans : ClassTransitive V M)
    {left right : V.Domain} (hLeft : M left) (hRight : M right) :
    (ClassStructure V M hM).SameMembers ⟨left, hLeft⟩ ⟨right, hRight⟩ ↔
      V.SameMembers left right := by
  constructor
  · intro hSame value
    constructor
    · intro hValue
      have hValueM : M value := hTrans value left hLeft hValue
      exact (hSame ⟨value, hValueM⟩).mp hValue
    · intro hValue
      have hValueM : M value := hTrans value right hRight hValue
      exact (hSame ⟨value, hValueM⟩).mpr hValue
  · intro hSame value
    exact hSame value.val

theorem classStructure_isOrdinal_of_transitive
    {V : Structure.{u}} {M : Class V} {hM : ∃ value, M value}
    (hTrans : ClassTransitive V M)
    (hV : V.Models KP)
    {ordinal : V.Domain} (hOrdinalM : M ordinal)
    (hOrdinal : (ClassStructure V M hM).IsOrdinal ⟨ordinal, hOrdinalM⟩) :
    V.IsOrdinal ordinal := by
  have hMemberM {value : V.Domain} (hValue : V.mem value ordinal) : M value :=
    hTrans value ordinal hOrdinalM hValue
  refine ⟨?_, ?_⟩
  · intro middle hMiddle value hValue
    have hMiddleM : M middle := hMemberM hMiddle
    have hValueM : M value := hTrans value middle hMiddleM hValue
    exact hOrdinal.transitive ⟨middle, hMiddleM⟩ hMiddle ⟨value, hValueM⟩ hValue
  · refine ⟨{ irrefl := ?_, trans := ?_, compare := ?_ }, ?_⟩
    · intro value hValue hSelf
      exact hOrdinal.wellOrder.linear.irrefl
        ⟨value, hMemberM hValue⟩ hValue hSelf
    · intro left hLeft middle hMiddle right hRight hLeftMiddle hMiddleRight
      exact hOrdinal.wellOrder.linear.trans
        ⟨left, hMemberM hLeft⟩ hLeft
        ⟨middle, hMemberM hMiddle⟩ hMiddle
        ⟨right, hMemberM hRight⟩ hRight
        hLeftMiddle hMiddleRight
    · intro left hLeft right hRight
      rcases hOrdinal.wellOrder.linear.compare
          ⟨left, hMemberM hLeft⟩ hLeft
          ⟨right, hMemberM hRight⟩ hRight with
        hSame | hLeftRight | hRightLeft
      · exact Or.inl
          ((classStructure_sameMembers_iff hTrans
            (hMemberM hLeft) (hMemberM hRight)).mp hSame)
      · exact Or.inr (Or.inl hLeftRight)
      · exact Or.inr (Or.inr hRightLeft)
    · intro subset hSubset hNonempty
      obtain ⟨candidate, hCandidate, hMinimal⟩ :=
        KP.mem_minimal_exists_d hV hNonempty
      have hCandidateOrdinal : V.mem candidate ordinal := hSubset candidate hCandidate
      have hCandidateM : M candidate := hMemberM hCandidateOrdinal
      refine ⟨candidate, hCandidate, ?_⟩
      intro value hValue
      have hValueOrdinal : V.mem value ordinal := hSubset value hValue
      have hValueM : M value := hMemberM hValueOrdinal
      rcases hOrdinal.wellOrder.linear.compare
          ⟨candidate, hCandidateM⟩ hCandidateOrdinal
          ⟨value, hValueM⟩ hValueOrdinal with
        hSame | hCandidateValue | hValueCandidate
      · exact Or.inl
          ((classStructure_sameMembers_iff hTrans hCandidateM hValueM).mp hSame)
      · exact Or.inr hCandidateValue
      · exact False.elim (hMinimal value hValue hValueCandidate)

theorem classEmbedding_image_isOrdinal
    {V : Structure.{u}} {M : Class V} {hM : ∃ value, M value}
    (j : VToMEmbedding V M hM) (hj : j.Elementary)
    (hTrans : ClassTransitive V M)
    (hV : V.Models KP)
    {ordinal : V.Domain} (hOrdinal : V.IsOrdinal ordinal)
    {image : (ClassStructure V M hM).Domain}
    (hImage : j.relation ordinal image) :
    V.IsOrdinal image.val := by
  have hInternal : (ClassStructure V M hM).IsOrdinal image :=
    (relation_isOrdinal_iff j hj hImage).mp hOrdinal
  exact classStructure_isOrdinal_of_transitive hTrans hV image.property hInternal

def RelationMovesDown
    {V : Structure.{u}} {M : Class V} {hM : ∃ value, M value}
    (j : VToMEmbedding V M hM) : Class V :=
  fun value =>
    ∃ image : (ClassStructure V M hM).Domain,
      j.relation value image ∧ V.mem image.val value

def OrdinalLe (V : Structure.{u}) (left right : V.Domain) : Prop :=
  left = right ∨ V.mem left right

theorem not_image_mem_of_classSeparation
    {V : Structure.{u}} {M : Class V} {hM : ∃ value, M value}
    (j : VToMEmbedding V M hM) (hj : j.Elementary)
    (hTrans : ClassTransitive V M)
    (hV : V.Models KP)
    {X : ClassPart V} (hSeparation : ClassSeparation X) (hjX : X.Relates (AmbientImage j))
    {ordinal : V.Domain} (hOrdinal : V.IsOrdinal ordinal)
    {image : (ClassStructure V M hM).Domain}
    (hImage : j.relation ordinal image) :
    ¬ V.mem image.val ordinal := by
  intro hBad
  obtain ⟨successor, hSuccessorOrdinal, hSuccessor⟩ :=
    KP.ordinal_successor_l hV hOrdinal
  have hDown : X.Contains (RelationMovesDown j) := by
    apply X.congr (X.ex (n := 1) (X.conj (X.binaryAt hjX 1 0) (X.mem 0 1)))
    intro t
    constructor
    · rintro ⟨y, ⟨hy, hrel⟩, hmem⟩
      exact ⟨⟨y, hy⟩, hrel, hmem⟩
    · rintro ⟨y, hrel, hmem⟩
      exact ⟨y.val, ⟨y.property, hrel⟩, hmem⟩
  obtain ⟨counterexamples, hCounterexamples⟩ := hSeparation hDown successor
  have hOrdinalCounterexample : V.mem ordinal counterexamples :=
    (hCounterexamples ordinal).mpr
      ⟨hSuccessor.predecessor_mem, ⟨image, hImage, hBad⟩⟩
  have hCounterexamplesSubset : V.MemberSubset counterexamples successor :=
    fun value hValue => ((hCounterexamples value).mp hValue).1
  obtain ⟨least, hLeastMem, hLeast⟩ :=
    hSuccessorOrdinal.least_eq_l hV.1 hCounterexamplesSubset
      ⟨ordinal, hOrdinalCounterexample⟩
  have hLeastSuccessor : V.mem least successor := hCounterexamplesSubset least hLeastMem
  have hLeastOrdinal : V.IsOrdinal least := hSuccessorOrdinal.mem hLeastSuccessor
  have hLeastMovesDown : RelationMovesDown j least :=
    ((hCounterexamples least).mp hLeastMem).2
  obtain ⟨leastImage, hLeastImage, hLeastImageBelow⟩ := hLeastMovesDown
  have hLeastImageOrdinal : V.IsOrdinal leastImage.val :=
    classEmbedding_image_isOrdinal j hj hTrans hV hLeastOrdinal hLeastImage
  have hNoBelowMovesDown :
      ∀ value : V.Domain, V.mem value least → ¬ RelationMovesDown j value := by
    intro value hValueBelow hValueMovesDown
    have hValueSuccessor : V.mem value successor :=
      hSuccessorOrdinal.transitive least hLeastSuccessor value hValueBelow
    have hValueCounterexample : V.mem value counterexamples :=
      (hCounterexamples value).mpr ⟨hValueSuccessor, hValueMovesDown⟩
    rcases hLeast value hValueCounterexample with hEqual | hLeastValue
    · have hSelf : V.mem value value := hEqual ▸ hValueBelow
      exact KP.mem_irrefl_d hV value hSelf
    · have hSelf : V.mem least least :=
        hLeastOrdinal.transitive value hValueBelow least hLeastValue
      exact KP.mem_irrefl_d hV least hSelf
  obtain ⟨doubleImage, hDoubleImage⟩ := j.isFunction.total leastImage.val
  have hDoubleImageOrdinal : V.IsOrdinal doubleImage.val :=
    classEmbedding_image_isOrdinal j hj hTrans hV hLeastImageOrdinal hDoubleImage
  have hDoubleNotBelow : ¬ V.mem doubleImage.val leastImage.val := by
    intro hDoubleBelow
    exact hNoBelowMovesDown leastImage.val hLeastImageBelow
      ⟨doubleImage, hDoubleImage, hDoubleBelow⟩
  have hDoubleImageMem : V.mem doubleImage.val leastImage.val :=
    (j.preserves_mem hDoubleImage hLeastImage).mp hLeastImageBelow
  have hCompare :
      leastImage.val = doubleImage.val ∨
        V.mem leastImage.val doubleImage.val ∨
        V.mem doubleImage.val leastImage.val :=
    (hLeastImageOrdinal.trichotomy hV.1 hDoubleImageOrdinal
      (KP.difference_exists_d hV)
      (KP.intersection_exists_d hV leastImage.val doubleImage.val)).imp_left
        (hV.1.eq_of_same_members _ _)
  rcases hCompare with hEqual | hLeastDouble | hDoubleLeast
  · have hSelf : V.mem doubleImage.val doubleImage.val := by
      simpa only [hEqual] using hDoubleImageMem
    exact KP.mem_irrefl_d hV doubleImage.val hSelf
  · have hSelf : V.mem leastImage.val leastImage.val :=
      hLeastImageOrdinal.transitive doubleImage.val hDoubleImageMem
        leastImage.val hLeastDouble
    exact KP.mem_irrefl_d hV leastImage.val hSelf
  · exact False.elim (hDoubleNotBelow hDoubleLeast)

theorem ordinal_le_image_of_classSeparation
    {V : Structure.{u}} {M : Class V} {hM : ∃ value, M value}
    (j : VToMEmbedding V M hM) (hj : j.Elementary)
    (hTrans : ClassTransitive V M)
    (hV : V.Models KP)
    {X : ClassPart V} (hSeparation : ClassSeparation X) (hjX : X.Relates (AmbientImage j))
    {ordinal : V.Domain} (hOrdinal : V.IsOrdinal ordinal)
    {image : (ClassStructure V M hM).Domain}
    (hImage : j.relation ordinal image) :
    OrdinalLe V ordinal image.val := by
  have hImageOrdinal : V.IsOrdinal image.val :=
    classEmbedding_image_isOrdinal j hj hTrans hV hOrdinal hImage
  rcases hOrdinal.trichotomy hV.1 hImageOrdinal
      (KP.difference_exists_d hV)
      (KP.intersection_exists_d hV ordinal image.val) with
    hSame | hOrdinalImage | hImageOrdinalMem
  · exact Or.inl (hV.1.eq_of_same_members ordinal image.val hSame)
  · exact Or.inr hOrdinalImage
  · exact False.elim
      (not_image_mem_of_classSeparation j hj hTrans hV hSeparation hjX
        hOrdinal hImage hImageOrdinalMem)

theorem classEmbedding_contains_ordinals
    {V : Structure.{u}} {M : Class V} {hM : ∃ value, M value}
    (j : VToMEmbedding V M hM) (hj : j.Elementary)
    (hTrans : ClassTransitive V M)
    (hV : V.Models KP)
    {X : ClassPart V} (hSeparation : ClassSeparation X) (hjX : X.Relates (AmbientImage j))
    {ordinal : V.Domain} (hOrdinal : V.IsOrdinal ordinal) :
    M ordinal := by
  obtain ⟨image, hImage⟩ := j.isFunction.total ordinal
  rcases ordinal_le_image_of_classSeparation j hj hTrans hV hSeparation hjX
      hOrdinal hImage with hEqual | hOrdinalImage
  · rw [hEqual]
    exact image.property
  · exact hTrans ordinal image.val image.property hOrdinalImage

theorem criticalPoint_mem_image
    {V : Structure.{u}} {M : Class V} {hM : ∃ value, M value}
    (j : VToMEmbedding V M hM) (hj : j.Elementary)
    (hTrans : ClassTransitive V M)
    (hV : V.Models KP)
    {critical : V.Domain}
    (hCritical : IsCriticalPoint V M hM j critical)
    {image : (ClassStructure V M hM).Domain}
    (hImage : j.relation critical image) :
    V.mem critical image.val := by
  obtain ⟨moved, hMoved, hMovedNe⟩ := hCritical.moves
  have hImageEqMoved : image = moved := j.isFunction.functional hImage hMoved
  have hImageNe : image.val ≠ critical := by
    intro hEqual
    apply hMovedNe
    calc
      moved.val = image.val := congrArg Subtype.val hImageEqMoved.symm
      _ = critical := hEqual
  have hImageOrdinal : V.IsOrdinal image.val :=
    classEmbedding_image_isOrdinal j hj hTrans hV hCritical.ordinal hImage
  rcases hCritical.ordinal.trichotomy hV.1 hImageOrdinal
      (KP.difference_exists_d hV)
      (KP.intersection_exists_d hV critical image.val) with
    hSame | hCriticalImage | hImageCritical
  · exact False.elim
      (hImageNe (hV.1.eq_of_same_members critical image.val hSame).symm)
  · exact hCriticalImage
  · obtain ⟨imageImage, hImageImage⟩ := j.isFunction.total image.val
    have hFix : imageImage.val = image.val :=
      hCritical.fixesBelow image.val hImageOrdinal hImageCritical imageImage hImageImage
    have hImageImageMem : V.mem imageImage.val image.val :=
      (j.preserves_mem hImageImage hImage).mp hImageCritical
    have hSelf : V.mem image.val image.val := by
      simpa only [hFix] using hImageImageMem
    exact False.elim (KP.mem_irrefl_d hV image.val hSelf)

end OrdinalTransport
end LargeCardinals
end Reinhardt
