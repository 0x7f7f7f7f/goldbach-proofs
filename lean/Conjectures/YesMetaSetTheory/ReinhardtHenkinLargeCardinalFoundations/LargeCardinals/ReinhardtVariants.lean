import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.LargeCardinals.Reinhardt
import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.SetTheory.RankEmbedding
import YesMetaZFC.SetTheory.Card.Basic
import YesMetaZFC.SetTheory.SetConstruction

namespace Reinhardt.SetTheory.NBG

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel

universe u

noncomputable def IsClassRankCut {M : Structure.{u}} (hZF : M.Models ZF)
    (A : Class M) (height cut : M.Domain) : Prop :=
  ∃ rank : M.Domain,
    V_d (kp_pair_l (ZF.modelsKP hZF)) height rank ∧
      ∀ x : M.Domain, M.mem x cut ↔ M.mem x rank ∧ A x

noncomputable def ClassEmbedding.PreservesClass {M : Structure.{u}}
    (j : VToVEmbedding M) (hZF : M.Models ZF) (A : Class M) : Prop :=
  (∀ height : M.Domain, M.IsOrdinal height →
    ∃ cut : M.Domain, IsClassRankCut hZF A height cut) ∧
  ∀ x : M.Domain, A x ↔
    ∃ height cut image : M.Domain,
      M.IsOrdinal height ∧ IsClassRankCut hZF A height cut ∧
        j.relation cut image ∧ M.mem x image

noncomputable def ASuperReinhardt {M : Structure.{u}} (S : ClassSemantics M)
    (A : Class M) (critical : M.Domain) : Prop :=
  S.classes.Contains A ∧ M.IsCardinal (kp_pair_l (ZF.modelsKP S.modelsZF)) critical ∧
  ∀ bound : M.Domain, M.IsOrdinal bound →
    ∃ j : VToVEmbedding M,
      S.classes.Relates j.relation ∧ IsReinhardtWitness j critical ∧
        j.MapsAbove critical bound ∧ j.PreservesClass S.modelsZF A

theorem aSuperReinhardt_toSuperReinhardt {M : Structure.{u}} {S : ClassSemantics M}
    {A : Class M} {critical : M.Domain} (h : ASuperReinhardt S A critical) :
    SuperReinhardt S.classes critical := by
  refine ⟨h.2.1.1, ?_⟩
  intro bound hBound
  obtain ⟨j, hr, hWitness, hAbove, _⟩ := h.2.2 bound hBound
  exact ⟨j, hr, hWitness, hAbove⟩

namespace RankSecondOrder

def sets {M : Structure.{u}} {carrier : M.Domain}
    (nonempty : ∃ x : M.Domain, M.mem x carrier) : Structure.{u} :=
  ClassStructure M (fun x => M.mem x carrier) nonempty

def predicate {M : Structure.{u}} {carrier : M.Domain}
    {ne : ∃ x : M.Domain, M.mem x carrier} (code : M.Domain) : Class (sets ne) :=
  fun x => M.mem x.val code

def relation {M : Structure.{u}} {carrier : M.Domain}
    {ne : ∃ x : M.Domain, M.mem x carrier} (code : M.Domain) :
    ClassRelation (sets ne) (sets ne) :=
  fun x y => ∃ pair : M.Domain, KPair_d M pair x.val y.val ∧ M.mem pair code

structure ModelsZF (M : Structure.{u}) (carrier classes : M.Domain)
    (ne : ∃ x : M.Domain, M.mem x carrier) : Prop where
  firstOrder : (sets ne).Models ZF
  separation :
    ∀ code : M.Domain, M.mem code classes → ∀ source : (sets ne).Domain,
      ∃ subset : (sets ne).Domain, ∀ x : (sets ne).Domain,
        (sets ne).mem x subset ↔ (sets ne).mem x source ∧ predicate (ne := ne) code x
  collection :
    ∀ code : M.Domain, M.mem code classes → ∀ source : (sets ne).Domain,
      (∀ x : (sets ne).Domain, (sets ne).mem x source →
        ∃ y : (sets ne).Domain, relation (ne := ne) code x y) →
      ∃ bound : (sets ne).Domain, ∀ x : (sets ne).Domain, (sets ne).mem x source →
        ∃ y : (sets ne).Domain, (sets ne).mem y bound ∧ relation (ne := ne) code x y
  replacement :
    ∀ code : M.Domain, M.mem code classes → ∀ source : (sets ne).Domain,
      (∀ x : (sets ne).Domain, (sets ne).mem x source →
        ∃ y : (sets ne).Domain, relation (ne := ne) code x y ∧
          ∀ z : (sets ne).Domain, relation (ne := ne) code x z → z = y) →
      ∃ image : (sets ne).Domain, ∀ y : (sets ne).Domain,
        (sets ne).mem y image ↔
          ∃ x : (sets ne).Domain, (sets ne).mem x source ∧ relation (ne := ne) code x y

noncomputable def ASuperReinhardtAt {M : Structure.{u}} {carrier classes : M.Domain}
    {ne : ∃ x : M.Domain, M.mem x carrier} (hZF : ModelsZF M carrier classes ne)
    (A : M.Domain) (critical : (sets ne).Domain) : Prop :=
  (sets ne).IsCardinal (kp_pair_l (ZF.modelsKP hZF.firstOrder)) critical ∧
  ∀ bound : (sets ne).Domain, (sets ne).IsOrdinal bound →
    ∃ graph : M.Domain, M.mem graph classes ∧
      ∃ j : VToVEmbedding (sets ne),
        (∀ pair : M.Domain, M.mem pair graph ↔
          ∃ x y : (sets ne).Domain, j.relation x y ∧ KPair_d M pair x.val y.val) ∧
        IsReinhardtWitness j critical ∧ j.MapsAbove critical bound ∧
          j.PreservesClass hZF.firstOrder (predicate (ne := ne) A)

def SuperReinhardtAt {M : Structure.{u}} {carrier : M.Domain}
    (classes : M.Domain) {ne : ∃ x : M.Domain, M.mem x carrier}
    (critical : (sets ne).Domain) : Prop :=
  (sets ne).IsOrdinal critical ∧
  ∀ bound : (sets ne).Domain, (sets ne).IsOrdinal bound →
    ∃ graph : M.Domain, M.mem graph classes ∧
      ∃ j : VToVEmbedding (sets ne),
        (∀ pair : M.Domain, M.mem pair graph ↔
          ∃ x y : (sets ne).Domain, j.relation x y ∧ KPair_d M pair x.val y.val) ∧
        IsReinhardtWitness j critical ∧ j.MapsAbove critical bound

theorem aSuperReinhardtAt_toSuperReinhardt
    {M : Structure.{u}} {carrier classes : M.Domain}
    {ne : ∃ x : M.Domain, M.mem x carrier} {hZF : ModelsZF M carrier classes ne}
    {A : M.Domain} {critical : (sets ne).Domain}
    (h : ASuperReinhardtAt hZF A critical) : SuperReinhardtAt (ne := ne) classes critical := by
  refine ⟨h.1.1, ?_⟩
  intro bound hBound
  obtain ⟨g, hg, j, hj, hWitness, hAbove, _⟩ := h.2 bound hBound
  exact ⟨g, hg, j, hj, hWitness, hAbove⟩

end RankSecondOrder

noncomputable def TotallyReinhardt {M : Structure.{u}} (hZF : M.Models ZF)
    (κ : M.Domain) : Prop :=
  M.IsCardinal (kp_pair_l (ZF.modelsKP hZF)) κ ∧
  ∃ segment : RankSegment hZF κ, ∃ classes : M.Domain,
    M.IsPowerSetOf classes segment.carrier ∧
      ∃ ne : ∃ x : M.Domain, M.mem x segment.carrier,
        ∃ hRankZF : RankSecondOrder.ModelsZF M segment.carrier classes ne,
          ∀ A : M.Domain, M.mem A classes →
            ∃ critical : (RankSecondOrder.sets ne).Domain,
              RankSecondOrder.ASuperReinhardtAt hRankZF A critical

theorem totallyReinhardt_rankReflectsSuperReinhardt
    {M : Structure.{u}} {hZF : M.Models ZF} {κ : M.Domain}
    (h : TotallyReinhardt hZF κ) :
    ∃ segment : RankSegment hZF κ, ∃ classes : M.Domain,
      M.IsPowerSetOf classes segment.carrier ∧
        ∃ ne : ∃ x : M.Domain, M.mem x segment.carrier,
          RankSecondOrder.ModelsZF M segment.carrier classes ne ∧
            ∃ critical : (RankSecondOrder.sets ne).Domain,
              RankSecondOrder.SuperReinhardtAt (ne := ne) classes critical := by
  obtain ⟨_, segment, classes, hPower, ne, hRankZF, hForall⟩ := h
  have hCarrier : M.mem segment.carrier classes :=
    (hPower segment.carrier).mpr (fun _ hMember => hMember)
  obtain ⟨critical, hCritical⟩ := hForall segment.carrier hCarrier
  exact ⟨segment, classes, hPower, ne, hRankZF, critical,
    RankSecondOrder.aSuperReinhardtAt_toSuperReinhardt hCritical⟩

end Reinhardt.SetTheory.NBG
