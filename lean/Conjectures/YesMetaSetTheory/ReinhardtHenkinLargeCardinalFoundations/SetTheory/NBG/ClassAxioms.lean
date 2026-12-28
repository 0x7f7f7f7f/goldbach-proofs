import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.SetTheory.NBG.ClassEmbedding

namespace Reinhardt.SetTheory.NBG

open YesMetaZFC.SetTheory

universe u
variable {M : Structure.{u}} {X : ClassPart M}

def TotalOn (M : Structure.{u}) (R : ClassRelation M M) (domain : M.Domain) : Prop :=
  ∀ argument : M.Domain, M.mem argument domain → ∃ value : M.Domain, R argument value

def FunctionalOn (M : Structure.{u}) (R : ClassRelation M M) (domain : M.Domain) : Prop :=
  ∀ {argument value value' : M.Domain},
    M.mem argument domain → R argument value → R argument value' → value = value'

def ClassSeparation (X : ClassPart M) : Prop :=
  ∀ {P : Class M}, X.Contains P → ∀ source : M.Domain,
    ∃ subset, ∀ x, M.mem x subset ↔ M.mem x source ∧ P x

def ClassCollection (X : ClassPart M) : Prop :=
  ∀ {R : ClassRelation M M}, X.Relates R → ∀ source, TotalOn M R source →
    ∃ bound, ∀ x, M.mem x source → ∃ y, M.mem y bound ∧ R x y

def ParameterizedClassReplacement (X : ClassPart M) : Prop :=
  ∀ {R : ClassRelation M M}, X.Relates R → ∀ source,
    TotalOn M R source → FunctionalOn M R source →
    ∃ image, ∀ y, M.mem y image ↔ ∃ x, M.mem x source ∧ R x y

theorem parameterizedClassReplacement_of_separation_collection
    (hSeparation : ClassSeparation X) (hCollection : ClassCollection X) :
    ParameterizedClassReplacement X := by
  intro R hr source hTotal hFunctional
  obtain ⟨bound, hBound⟩ := hCollection hr source hTotal
  obtain ⟨image, hImage⟩ := hSeparation (X.imagePredicate hr source) bound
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
    (hSeparation : ClassSeparation X) (hCollection : ClassCollection X) :
    ClassReplacement X where
  image _ hr hR domain :=
    parameterizedClassReplacement_of_separation_collection hSeparation hCollection hr domain
      (fun argument _ => hR.total argument) (fun _ => hR.functional)

theorem definable_separation (hZF : M.Models ZF) : ClassSeparation (ClassPart.definable M) :=
  fun hr => Henkin.Definable.separate hZF hr

theorem definable_collection (hZF : M.Models ZF) : ClassCollection (ClassPart.definable M) :=
  fun hr => Henkin.Definable.collect hZF hr

structure ClassSemantics (M : Structure.{u}) where
  modelsZF : M.Models ZF
  classes : ClassPart M
  classReplacement : ClassReplacement classes

def ClassSemantics.ofZF (hZF : M.Models ZF) : ClassSemantics M where
  modelsZF := hZF
  classes := ClassPart.definable M
  classReplacement := classReplacement_of_separation_collection
    (definable_separation hZF) (definable_collection hZF)

theorem classSemantics_conservative (P : Structure.{u} → Prop) :
    (∀ M, ClassSemantics M → P M) ↔ (∀ M, M.Models ZF → P M) :=
  ⟨fun h M z => h M (.ofZF z), fun h M s => h M s.modelsZF⟩

theorem restrictedGraph_set_of_separation_collection
    (hExt : Extensional M)
    (hPairExists : ∀ left right : M.Domain, ∃ pair : M.Domain, KPair_d M pair left right)
    (hSeparation : ClassSeparation X)
    (hCollection : ClassCollection X)
    {R : ClassRelation M M} (hr : X.Relates R) (hR : IsClassFunction R)
    (domain : M.Domain) :
    ∃ graph : M.Domain, RestrictedGraphSet M R domain graph :=
  restrictedGraph_set hExt hPairExists
    (classReplacement_of_separation_collection hSeparation hCollection) hr hR domain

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
    (hExt : Extensional M)
    (hPairExists : ∀ left right : M.Domain, ∃ pair : M.Domain, KPair_d M pair left right)
    (hSeparation : ClassSeparation X)
    (hCollection : ClassCollection X)
    {R : ClassRelation M M} (hr : X.Relates R) (hR : IsClassFunction R)
    (domain : M.Domain)
    {C : Class M} {ambient : M.Domain}
    (hClosed : InternalSubsetClosure M C)
    (hAmbient : C ambient)
    (hGraphAmbient :
      ∀ pair : M.Domain, RestrictedGraph M R domain pair → M.mem pair ambient) :
    ∃ graph : M.Domain, RestrictedGraphSet M R domain graph ∧ C graph := by
  obtain ⟨graph, hGraph⟩ :=
    restrictedGraph_set_of_separation_collection
      hExt hPairExists hSeparation hCollection hr hR domain
  refine ⟨graph, hGraph, hClosed graph ambient hAmbient ?_⟩
  intro pair hPairMem
  exact hGraphAmbient pair ((hGraph pair).mp hPairMem)

end Reinhardt.SetTheory.NBG
