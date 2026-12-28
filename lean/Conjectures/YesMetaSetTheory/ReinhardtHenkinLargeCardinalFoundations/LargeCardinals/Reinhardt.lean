import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.SetTheory.NBG.ClassAxioms
import YesMetaZFC.SetTheory.Ord.Basic

namespace Reinhardt
namespace SetTheory
namespace NBG

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project

universe u

namespace ClassEmbedding

def Moves {model : Structure.{u}} (embedding : VToVEmbedding model)
    (source : model.Domain) : Prop :=
  ∃ target : model.Domain,
    embedding.relation source target ∧ source ≠ target

def IsFixedPoint {model : Structure.{u}} (embedding : VToVEmbedding model)
    (source : model.Domain) : Prop :=
  embedding.relation source source

def IsNontrivial {model : Structure.{u}} (embedding : VToVEmbedding model) : Prop :=
  ∃ source : model.Domain, Moves embedding source

def MovesOrdinal {model : Structure.{u}} (embedding : VToVEmbedding model)
    (ordinal : model.Domain) : Prop :=
  model.IsOrdinal ordinal ∧
    ∃ image : model.Domain,
      model.IsOrdinal image ∧
        embedding.relation ordinal image ∧ ordinal ≠ image

def IsCriticalPoint {model : Structure.{u}} (embedding : VToVEmbedding model)
    (critical : model.Domain) : Prop :=
  MovesOrdinal embedding critical ∧
    ∀ ordinal : model.Domain,
      model.IsOrdinal ordinal → model.mem ordinal critical →
        IsFixedPoint embedding ordinal

def MapsAbove {model : Structure.{u}} (embedding : VToVEmbedding model)
    (source bound : model.Domain) : Prop :=
  ∃ image : model.Domain,
    model.IsOrdinal image ∧
      embedding.relation source image ∧ model.mem bound image

theorem identity_isFixedPoint (model : Structure.{u}) (source : model.Domain) :
    IsFixedPoint (ClassEmbedding.identity model) source := rfl

theorem isFixedPoint_iff {model : Structure.{u}}
    {embedding : VToVEmbedding model} {source : model.Domain} :
    IsFixedPoint embedding source ↔
      ∀ target : model.Domain, embedding.relation source target → target = source := by
  constructor
  · intro hFixed target hRelated
    exact embedding.isFunction.functional hRelated hFixed
  · intro hOnly
    obtain ⟨target, hRelated⟩ := embedding.isFunction.total source
    have hTarget : target = source := hOnly target hRelated
    rw [hTarget] at hRelated
    exact hRelated

theorem movesOrdinal_moves {model : Structure.{u}}
    {embedding : VToVEmbedding model} {ordinal : model.Domain}
    (hMoved : MovesOrdinal embedding ordinal) :
    Moves embedding ordinal := by
  obtain ⟨image, _hImageOrdinal, hRelated, hDifferent⟩ := hMoved.2
  exact ⟨image, hRelated, hDifferent⟩

theorem criticalPoint_isNontrivial {model : Structure.{u}}
    {embedding : VToVEmbedding model} {critical : model.Domain}
    (hCritical : IsCriticalPoint embedding critical) :
    IsNontrivial embedding :=
  ⟨critical, movesOrdinal_moves hCritical.1⟩

theorem criticalPoint_fixes_below {model : Structure.{u}}
    {embedding : VToVEmbedding model} {critical ordinal : model.Domain}
    (hCritical : IsCriticalPoint embedding critical)
    (hOrdinal : model.IsOrdinal ordinal) (hBelow : model.mem ordinal critical) :
    IsFixedPoint embedding ordinal :=
  hCritical.2 ordinal hOrdinal hBelow

end ClassEmbedding

def IsReinhardtWitness {model : Structure.{u}}
    (embedding : VToVEmbedding model) (critical : model.Domain) : Prop :=
  embedding.Elementary ∧ ClassEmbedding.IsCriticalPoint embedding critical

def Reinhardt {model : Structure.{u}} (X : ClassPart model) (critical : model.Domain) : Prop :=
  ∃ embedding : VToVEmbedding model,
    X.Relates embedding.relation ∧ IsReinhardtWitness embedding critical

def SuperReinhardt {model : Structure.{u}} (X : ClassPart model) (critical : model.Domain) : Prop :=
  model.IsOrdinal critical ∧
    ∀ height : model.Domain, model.IsOrdinal height →
      ∃ embedding : VToVEmbedding model,
        X.Relates embedding.relation ∧ IsReinhardtWitness embedding critical ∧
          ClassEmbedding.MapsAbove embedding critical height

theorem reinhardtWitness_isNontrivial {model : Structure.{u}}
    {embedding : VToVEmbedding model} {critical : model.Domain}
    (hWitness : IsReinhardtWitness embedding critical) :
    ClassEmbedding.IsNontrivial embedding :=
  ClassEmbedding.criticalPoint_isNontrivial hWitness.2

theorem superReinhardt_toReinhardt {model : Structure.{u}} {X : ClassPart model}
    {critical : model.Domain} (hSuper : SuperReinhardt X critical) :
    Reinhardt X critical := by
  obtain ⟨embedding, hr, hWitness, _⟩ := hSuper.2 critical hSuper.1
  exact ⟨embedding, hr, hWitness⟩

theorem kpair_exists_of_ZF {model : Structure.{u}}
    (hZF : model.Models ZF) :
    ∀ left right : model.Domain,
      ∃ pair : model.Domain, KPair_d model pair left right :=
  (kpair_interpretation_l model hZF.1 (KP.exists_pair (ZF.modelsKP hZF))).total

theorem classEmbedding_restrictedGraph_set {model : Structure.{u}}
    (hSemantics : ClassSemantics model)
    (embedding : VToVEmbedding model) (hr : hSemantics.classes.Relates embedding.relation)
    (domain : model.Domain) :
    ∃ graph : model.Domain,
      RestrictedGraphSet model embedding.relation domain graph :=
  restrictedGraph_set hSemantics.modelsZF.1
    (kpair_exists_of_ZF hSemantics.modelsZF)
    hSemantics.classReplacement hr embedding.isFunction domain

theorem reinhardt_witness_restrictedGraph_set {model : Structure.{u}}
    (hSemantics : ClassSemantics model) {critical : model.Domain}
    (hReinhardt : Reinhardt hSemantics.classes critical) (domain : model.Domain) :
    ∃ embedding : VToVEmbedding model,
      ∃ graph : model.Domain,
        hSemantics.classes.Relates embedding.relation ∧ IsReinhardtWitness embedding critical ∧
          RestrictedGraphSet model embedding.relation domain graph := by
  obtain ⟨embedding, hr, hWitness⟩ := hReinhardt
  obtain ⟨graph, hGraph⟩ :=
    classEmbedding_restrictedGraph_set hSemantics embedding hr domain
  exact ⟨embedding, graph, hr, hWitness, hGraph⟩

theorem superReinhardt_witness_restrictedGraph_set {model : Structure.{u}}
    (hSemantics : ClassSemantics model) {critical height : model.Domain}
    (hSuper : SuperReinhardt hSemantics.classes critical)
    (hHeight : model.IsOrdinal height) (domain : model.Domain) :
    ∃ embedding : VToVEmbedding model,
      ∃ graph : model.Domain,
        hSemantics.classes.Relates embedding.relation ∧ IsReinhardtWitness embedding critical ∧
          ClassEmbedding.MapsAbove embedding critical height ∧
          RestrictedGraphSet model embedding.relation domain graph := by
  obtain ⟨embedding, hr, hWitness, hAbove⟩ := hSuper.2 height hHeight
  obtain ⟨graph, hGraph⟩ :=
    classEmbedding_restrictedGraph_set hSemantics embedding hr domain
  exact ⟨embedding, graph, hr, hWitness, hAbove, hGraph⟩

end NBG
end SetTheory
end Reinhardt
