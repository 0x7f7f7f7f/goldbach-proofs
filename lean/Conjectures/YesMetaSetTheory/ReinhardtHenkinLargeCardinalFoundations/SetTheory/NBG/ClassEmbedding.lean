import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.SetTheory.NBG.ClassPart

namespace Reinhardt
namespace SetTheory
namespace NBG

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project

universe u v

abbrev Class (M : Structure.{u}) := M.Domain → Prop

abbrev ClassRelation (S : Structure.{u}) (T : Structure.{v}) :=
  S.Domain → T.Domain → Prop

structure IsClassFunction {S : Structure.{u}} {T : Structure.{v}}
    (R : ClassRelation S T) : Prop where
  total : ∀ x : S.Domain, ∃ y : T.Domain, R x y
  functional : ∀ {x : S.Domain} {y y' : T.Domain}, R x y → R x y' → y = y'

def ClassStructure (M : Structure.{u}) (C : Class M) (hC : ∃ x, C x) :
    Structure.{u} where
  Domain := {x // C x}
  nonempty := by
    obtain ⟨x, hx⟩ := hC
    exact ⟨⟨x, hx⟩⟩
  mem left right := M.mem left.val right.val

def ClassTransitive (M : Structure.{u}) (C : Class M) : Prop :=
  ∀ x y : M.Domain, C y → M.mem x y → C x

theorem classStructure_extensional
    {M : Structure.{u}} {C : Class M} {hC : ∃ x, C x}
    (hExt : Extensional M) (hTrans : ClassTransitive M C) :
    Extensional (ClassStructure M C hC) where
  eq_of_same_members left right hSame := by
    apply Subtype.ext
    apply hExt.eq_of_same_members
    intro value
    constructor
    · intro hLeft
      have hValue : C value := hTrans value left.val left.property hLeft
      exact (hSame ⟨value, hValue⟩).mp hLeft
    · intro hRight
      have hValue : C value := hTrans value right.val right.property hRight
      exact (hSame ⟨value, hValue⟩).mpr hRight

structure ClassEmbedding (S : Structure.{u}) (T : Structure.{v}) where
  relation : ClassRelation S T
  isFunction : IsClassFunction relation
  preserves_mem :
    ∀ {x y : S.Domain} {x' y' : T.Domain},
      relation x x' → relation y y' →
        (S.mem x y ↔ T.mem x' y')

abbrev VToVEmbedding (V : Structure.{u}) := ClassEmbedding V V

abbrev VToMEmbedding (V : Structure.{u}) (M : Class V) (hM : ∃ x, M x) :=
  ClassEmbedding V (ClassStructure V M hM)

def AmbientImage {V : Structure.{u}} {M : Class V} {hM : ∃ x, M x}
    (j : VToMEmbedding V M hM) : ClassRelation V V :=
  fun argument value => ∃ hValue : M value, j.relation argument ⟨value, hValue⟩

def VToMEmbedding.projectAmbient {V : Structure.{u}} {M : Class V} {hM : ∃ x, M x}
    (j : VToMEmbedding V M hM) : ClassEmbedding V V where
  relation := AmbientImage j
  isFunction := {
    total := fun argument => by
      obtain ⟨value, hValue⟩ := j.isFunction.total argument
      exact ⟨value.1, ⟨value.2, hValue⟩⟩
    functional := by
      intro argument value value' hValue hValue'
      rcases hValue with ⟨_, hValue⟩
      rcases hValue' with ⟨_, hValue'⟩
      exact congrArg Subtype.val (j.isFunction.functional hValue hValue')
  }
  preserves_mem := by
    intro left right left' right' hLeft hRight
    rcases hLeft with ⟨_, hLeft⟩
    rcases hRight with ⟨_, hRight⟩
    exact j.preserves_mem hLeft hRight

namespace ClassEmbedding

def identity (M : Structure.{u}) : ClassEmbedding M M where
  relation x y := x = y
  isFunction := {
    total := fun x => ⟨x, rfl⟩
    functional := by
      intro x y y' hxy hxy'
      exact hxy.symm.trans hxy'
  }
  preserves_mem := by
    intro x y x' y' hx hy
    cases hx
    cases hy
    exact Iff.rfl

end ClassEmbedding

def EnvRel {S : Structure.{u}} {T : Structure.{v}}
    (j : ClassEmbedding S T) {depth : Nat}
    (source : Env S depth) (target : Env T depth) : Prop :=
  (∀ index : Fin depth, j.relation (source.bound index) (target.bound index)) ∧
    (∀ id : FreeVarId, j.relation (source.free id) (target.free id))

namespace EnvRel

theorem push {S : Structure.{u}} {T : Structure.{v}}
    {j : ClassEmbedding S T} {depth : Nat}
    {source : Env S depth} {target : Env T depth}
    (hEnv : EnvRel j source target)
    {value : S.Domain} {value' : T.Domain}
    (hValue : j.relation value value') :
    EnvRel j (source.push value) (target.push value') := by
  constructor
  · intro index
    refine Fin.cases ?_ (fun previous => ?_) index
    · exact hValue
    · exact hEnv.1 previous
  · exact hEnv.2

end EnvRel

def ClassEmbedding.Elementary {S : Structure.{u}} {T : Structure.{v}}
    (j : ClassEmbedding S T) : Prop :=
  ∀ {depth : Nat} (formula : Formula 1 depth)
    (source : Env S depth) (target : Env T depth),
    EnvRel j source target →
      (Formula.satisfies source formula ↔ Formula.satisfies target formula)

theorem ClassEmbedding.elementary_identity (M : Structure.{u}) :
    (ClassEmbedding.identity M).Elementary := by
  intro depth formula source target related
  have hBound : source.bound = target.bound := funext related.1
  have hFree : source.free = target.free := funext related.2
  have hEnv : source = target := by
    cases source
    cases target
    congr
  subst target
  exact Iff.rfl

structure ClassReplacement {M : Structure.{u}} (X : ClassPart M) : Prop where
  image :
    ∀ (R : ClassRelation M M), X.Relates R → IsClassFunction R →
      ∀ domain : M.Domain, ∃ image : M.Domain,
        ∀ value : M.Domain,
          M.mem value image ↔ ∃ argument : M.Domain, M.mem argument domain ∧ R argument value

def GraphCode (M : Structure.{u}) (R : ClassRelation M M)
    (argument pair : M.Domain) : Prop :=
  ∃ value : M.Domain, R argument value ∧ KPair_d M pair argument value

theorem ClassPart.graphCode {M : Structure.{u}} (X : ClassPart M)
    (hExt : Extensional M) {R : ClassRelation M M} (hR : X.Relates R) :
    X.Relates (GraphCode M R) := by
  apply X.congr (X.ex (n := 2) (X.conj (X.binaryAt hR (1 : Fin 3) 0)
    (X.ofDef (Henkin.Definable.kpair hExt 2 1 0))))
  intro t
  rfl

def RestrictedGraph (M : Structure.{u}) (R : ClassRelation M M)
    (domain pair : M.Domain) : Prop :=
  ∃ argument value : M.Domain,
    M.mem argument domain ∧ R argument value ∧ KPair_d M pair argument value

def RestrictedGraphSet (M : Structure.{u}) (R : ClassRelation M M)
    (domain graph : M.Domain) : Prop :=
  ∀ pair : M.Domain, M.mem pair graph ↔ RestrictedGraph M R domain pair

theorem graphCode_isClassFunction
    {M : Structure.{u}} (hExt : Extensional M)
    (hPair : ∀ left right : M.Domain, ∃ pair : M.Domain, KPair_d M pair left right)
    {R : ClassRelation M M} (hR : IsClassFunction R) :
    IsClassFunction (GraphCode M R) where
  total argument := by
    obtain ⟨value, hArgument⟩ := hR.total argument
    obtain ⟨pair, hPairCode⟩ := hPair argument value
    exact ⟨pair, value, hArgument, hPairCode⟩
  functional := by
    intro argument pair pair' hPairCode hPairCode'
    obtain ⟨value, hArgument, hCode⟩ := hPairCode
    obtain ⟨value', hArgument', hCode'⟩ := hPairCode'
    have hValue : value = value' := hR.functional hArgument hArgument'
    cases hValue
    exact kpair_unique_l M hExt hCode hCode'

theorem restrictedGraph_set
    {M : Structure.{u}} (hExt : Extensional M)
    (hPair : ∀ left right : M.Domain, ∃ pair : M.Domain, KPair_d M pair left right)
    {X : ClassPart M} (hReplacement : ClassReplacement X)
    {R : ClassRelation M M} (hr : X.Relates R) (hR : IsClassFunction R)
    (domain : M.Domain) :
    ∃ graph : M.Domain, RestrictedGraphSet M R domain graph := by
  have hCode : IsClassFunction (GraphCode M R) :=
    graphCode_isClassFunction hExt hPair hR
  obtain ⟨graph, hGraph⟩ := hReplacement.image (GraphCode M R) (X.graphCode hExt hr) hCode domain
  refine ⟨graph, fun pair => ?_⟩
  rw [hGraph pair]
  change
    (∃ argument : M.Domain,
      M.mem argument domain ∧ ∃ value : M.Domain,
        R argument value ∧ KPair_d M pair argument value) ↔
      ∃ argument value : M.Domain,
        M.mem argument domain ∧ R argument value ∧ KPair_d M pair argument value
  constructor
  · rintro ⟨argument, hMember, value, hArgument, hCodePair⟩
    exact ⟨argument, value, hMember, hArgument, hCodePair⟩
  · rintro ⟨argument, value, hMember, hArgument, hCodePair⟩
    exact ⟨argument, hMember, value, hArgument, hCodePair⟩

theorem restrictedGraphSet_unique
    {M : Structure.{u}} (hExt : Extensional M)
    {R : ClassRelation M M} {domain graph graph' : M.Domain}
    (hGraph : RestrictedGraphSet M R domain graph)
    (hGraph' : RestrictedGraphSet M R domain graph') :
    graph = graph' :=
  hExt.eq_of_same_members graph graph' fun pair => (hGraph pair).trans (hGraph' pair).symm

end NBG
end SetTheory
end Reinhardt
