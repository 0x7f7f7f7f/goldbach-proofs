import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.SetTheory.NBG.ClassEmbedding
import YesMetaZFC.SetTheory.Card

namespace Reinhardt
namespace LargeCardinals
namespace ProtoOmegaHuge

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open Reinhardt.SetTheory.NBG

universe u

def RelationFixesAt
    (V : Structure.{u}) (C : Class V) (hC : ∃ value, C value)
    (relation : ClassRelation V (ClassStructure V C hC))
    (value : V.Domain) : Prop :=
  ∀ target, relation value target → target.val = value

def RelationMovesAt
    (V : Structure.{u}) (C : Class V) (hC : ∃ value, C value)
    (relation : ClassRelation V (ClassStructure V C hC))
    (value : V.Domain) : Prop :=
  ∃ target, relation value target ∧ target.val ≠ value

structure CriticalPointSignature
    (V : Structure.{u}) (C : Class V) (hC : ∃ value, C value)
    (relation : ClassRelation V (ClassStructure V C hC))
    (critical : V.Domain) : Prop where
  ordinal : V.IsOrdinal critical
  moves : RelationMovesAt V C hC relation critical
  fixesBelow :
    ∀ ordinal, V.IsOrdinal ordinal → V.mem ordinal critical →
      RelationFixesAt V C hC relation ordinal

abbrev IsCriticalPoint
    (V : Structure.{u}) (C : Class V) (hC : ∃ value, C value)
    (embedding : ClassEmbedding V (ClassStructure V C hC))
    (critical : V.Domain) : Prop :=
  CriticalPointSignature V C hC embedding.relation critical

noncomputable def IsLeastFixedCardinalAbove
    (V : Structure.{u}) (C : Class V) (hC : ∃ value, C value)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    (relation : ClassRelation V (ClassStructure V C hC))
    (critical fixed : V.Domain) : Prop :=
  V.IsCardinal I fixed ∧
    V.mem critical fixed ∧
    RelationFixesAt V C hC relation fixed ∧
    ∀ candidate,
      V.IsCardinal I candidate →
      V.mem critical candidate →
      RelationFixesAt V C hC relation candidate →
      candidate = fixed ∨ V.mem fixed candidate

def ExternalFunctionClosure
    (V : Structure.{u}) (C : Class V) {𝒞 : OrderedPairConvention}
    (I : 𝒞.Interpretation V) (length : V.Domain) : Prop :=
  ∀ graph codomain : V.Domain,
    V.IsSetFunctionFromTo I graph length codomain →
    (∀ index value, V.PairMember I index value graph → C value) →
    C graph

noncomputable def ProtoOmegaHugeWitness
    (V : Structure.{u}) (C : Class V) (hC : ∃ value, C value)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation V)
    (embedding : VToMEmbedding V C hC)
    (critical fixed : V.Domain) : Prop :=
  ClassTransitive V C ∧
    (ClassStructure V C hC).Models ZF ∧
    embedding.Elementary ∧
    IsCriticalPoint V C hC embedding critical ∧
    IsLeastFixedCardinalAbove V C hC I embedding.relation critical fixed ∧
    ExternalFunctionClosure V C I fixed

noncomputable def ProtoOmegaHugeAt
    {V : Structure.{u}} {𝒞 : OrderedPairConvention}
    (X : ClassPart V) (I : 𝒞.Interpretation V) (critical : V.Domain) : Prop :=
  ∃ (C : Class V) (hC : ∃ value, C value)
      (embedding : VToMEmbedding V C hC) (fixed : V.Domain),
    X.Contains C ∧ X.Relates (AmbientImage embedding) ∧
      ProtoOmegaHugeWitness V C hC I embedding critical fixed

theorem ProtoOmegaHugeWitness.graph_mem
    {V : Structure.{u}} {C : Class V} {hC : ∃ value, C value}
    {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation V}
    {embedding : VToMEmbedding V C hC}
    {critical fixed graph codomain : V.Domain}
    (hProto : ProtoOmegaHugeWitness V C hC I embedding critical fixed)
    (hGraph : V.IsSetFunctionFromTo I graph fixed codomain)
    (hValues : ∀ index value, V.PairMember I index value graph → C value) :
    C graph :=
  hProto.2.2.2.2.2 graph codomain hGraph hValues

end ProtoOmegaHuge
end LargeCardinals
end Reinhardt
