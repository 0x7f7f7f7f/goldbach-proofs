import Conjectures.YesMetaSetTheory.ReinhardtLargeCardinalFoundations.SetTheory.NBG.ClassEmbedding

namespace Reinhardt
namespace SetTheory
namespace NBG

open YesMetaZFC.SetTheory

universe u

abbrev ClassParameters (M : Structure.{u}) (parameterCount : Nat) :=
  Fin parameterCount → Class M

abbrev ParameterizedClass (M : Structure.{u}) (parameterCount : Nat) :=
  ClassParameters M parameterCount → Class M

abbrev ParameterizedClassRelation (M : Structure.{u}) (parameterCount : Nat) :=
  ClassParameters M parameterCount → ClassRelation M M

def TotalOn (M : Structure.{u}) (R : ClassRelation M M) (domain : M.Domain) : Prop :=
  ∀ argument : M.Domain, M.mem argument domain → ∃ value : M.Domain, R argument value

def FunctionalOn (M : Structure.{u}) (R : ClassRelation M M) (domain : M.Domain) : Prop :=
  ∀ {argument value value' : M.Domain},
    M.mem argument domain → R argument value → R argument value' → value = value'

def ClassSeparation (M : Structure.{u}) : Prop :=
  ∀ {parameterCount : Nat}
    (parameters : ClassParameters M parameterCount)
    (predicate : ParameterizedClass M parameterCount)
    (source : M.Domain),
    ∃ subset : M.Domain,
      ∀ value : M.Domain,
        M.mem value subset ↔
          M.mem value source ∧ predicate parameters value

def ClassCollection (M : Structure.{u}) : Prop :=
  ∀ {parameterCount : Nat}
    (parameters : ClassParameters M parameterCount)
    (relation : ParameterizedClassRelation M parameterCount)
    (source : M.Domain),
    TotalOn M (relation parameters) source →
      ∃ collection : M.Domain,
        ∀ argument : M.Domain,
          M.mem argument source →
            ∃ value : M.Domain,
              M.mem value collection ∧ relation parameters argument value

def ParameterizedClassReplacement (M : Structure.{u}) : Prop :=
  ∀ {parameterCount : Nat}
    (parameters : ClassParameters M parameterCount)
    (relation : ParameterizedClassRelation M parameterCount)
    (source : M.Domain),
    TotalOn M (relation parameters) source →
    FunctionalOn M (relation parameters) source →
      ∃ image : M.Domain,
        ∀ value : M.Domain,
          M.mem value image ↔
            ∃ argument : M.Domain,
              M.mem argument source ∧ relation parameters argument value

theorem parameterizedClassReplacement_of_separation_collection
    {M : Structure.{u}}
    (hSeparation : ClassSeparation M)
    (hCollection : ClassCollection M) :
    ParameterizedClassReplacement M := by
  intro parameterCount parameters relation source hTotal hFunctional
  obtain ⟨bound, hBound⟩ := hCollection parameters relation source hTotal
  let imagePredicate : ParameterizedClass M parameterCount :=
    fun currentParameters value =>
      ∃ argument : M.Domain,
        M.mem argument source ∧ relation currentParameters argument value
  obtain ⟨image, hImage⟩ := hSeparation parameters imagePredicate bound
  refine ⟨image, fun value => ?_⟩
  constructor
  · intro hValue
    exact ((hImage value).mp hValue).2
  · rintro ⟨argument, hArgument, hRelation⟩
    obtain ⟨collected, hCollectedMem, hCollectedRelation⟩ := hBound argument hArgument
    have hValue : value = collected :=
      hFunctional hArgument hRelation hCollectedRelation
    refine (hImage value).mpr ⟨?_, ⟨argument, hArgument, hRelation⟩⟩
    rw [hValue]
    exact hCollectedMem

theorem classReplacement_of_separation_collection
    {M : Structure.{u}}
    (hSeparation : ClassSeparation M)
    (hCollection : ClassCollection M) :
    ClassReplacement M where
  image R hR domain := by
    let parameters : ClassParameters M 0 := Fin.elim0
    let relation : ParameterizedClassRelation M 0 := fun _ => R
    have hTotal : TotalOn M R domain := fun argument _ => hR.total argument
    have hFunctional : FunctionalOn M R domain := by
      intro argument value value' hArgument hValue hValue'
      exact hR.functional hValue hValue'
    obtain ⟨image, hImage⟩ :=
      parameterizedClassReplacement_of_separation_collection
        hSeparation hCollection parameters relation domain hTotal hFunctional
    exact ⟨image, hImage⟩

theorem restrictedGraph_set_of_separation_collection
    {M : Structure.{u}}
    (hExt : Extensional M)
    (hPairExists : ∀ left right : M.Domain, ∃ pair : M.Domain, KPair_d M pair left right)
    (hSeparation : ClassSeparation M)
    (hCollection : ClassCollection M)
    {R : ClassRelation M M} (hR : IsClassFunction R)
    (domain : M.Domain) :
    ∃ graph : M.Domain, RestrictedGraphSet M R domain graph :=
  restrictedGraph_set hExt hPairExists
    (classReplacement_of_separation_collection hSeparation hCollection) hR domain

def InternalSubsetClosure (M : Structure.{u}) (C : Class M) : Prop :=
  ∀ subset ambient : M.Domain,
    C ambient →
    (∀ value : M.Domain, M.mem value subset → M.mem value ambient) →
    C subset

theorem subset_mem_of_internalSubsetClosure
    {M : Structure.{u}} {C : Class M}
    (hClosed : InternalSubsetClosure M C)
    {subset ambient : M.Domain}
    (hAmbient : C ambient)
    (hSubset : ∀ value : M.Domain, M.mem value subset → M.mem value ambient) :
    C subset :=
  hClosed subset ambient hAmbient hSubset

theorem restrictedGraph_mem_of_internalSubsetClosure
    {M : Structure.{u}}
    (hExt : Extensional M)
    (hPairExists : ∀ left right : M.Domain, ∃ pair : M.Domain, KPair_d M pair left right)
    (hSeparation : ClassSeparation M)
    (hCollection : ClassCollection M)
    {R : ClassRelation M M} (hR : IsClassFunction R)
    (domain : M.Domain)
    {C : Class M} {ambient : M.Domain}
    (hClosed : InternalSubsetClosure M C)
    (hAmbient : C ambient)
    (hGraphAmbient :
      ∀ pair : M.Domain, RestrictedGraph M R domain pair → M.mem pair ambient) :
    ∃ graph : M.Domain, RestrictedGraphSet M R domain graph ∧ C graph := by
  obtain ⟨graph, hGraph⟩ :=
    restrictedGraph_set_of_separation_collection
      hExt hPairExists hSeparation hCollection hR domain
  refine ⟨graph, hGraph, hClosed graph ambient hAmbient ?_⟩
  intro pair hPairMem
  exact hGraphAmbient pair ((hGraph pair).mp hPairMem)

end NBG
end SetTheory
end Reinhardt
