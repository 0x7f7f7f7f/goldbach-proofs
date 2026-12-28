import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.SetTheory.CumulativeClosure

namespace Reinhardt.SetTheory

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)

structure RankSegment (height : M.Domain) where
  carrier : M.Domain
  rank : V_d (kp_pair_l (ZF.modelsKP hZF)) height carrier

theorem RankSegment.ordinal {height : M.Domain}
    (segment : RankSegment hZF height) : M.IsOrdinal height :=
  v_ordinal_l (kp_pair_l (ZF.modelsKP hZF)) segment.rank

theorem RankSegment.transitive {height : M.Domain}
    (segment : RankSegment hZF height) : M.TransitiveSet segment.carrier :=
  v_transitive_l (kp_pair_l (ZF.modelsKP hZF)) segment.rank

theorem RankSegment.ordinal_mem {height α : M.Domain}
    (segment : RankSegment hZF height) (hα : M.mem α height) :
    M.mem α segment.carrier :=
  ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP hZF)) hZF segment.rank hα

theorem RankSegment.membershipModel_exists {height : M.Domain}
    (segment : RankSegment hZF height)
    (hne : ∃ x, M.mem x segment.carrier) :
    ∃ code relation, Smem_d (kp_pair_l (ZF.modelsKP hZF)) code segment.carrier relation := by
  obtain ⟨code, relation, model, relation_iff⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP hZF)) hZF hne
  exact ⟨code, relation, ⟨model, relation_iff⟩⟩

structure RankModel (height : M.Domain) where
  segment : RankSegment hZF height
  code : M.Domain
  relation : M.Domain
  membership : Smem_d (kp_pair_l (ZF.modelsKP hZF)) code segment.carrier relation

theorem RankModel.relation_iff {height : M.Domain}
    (model : RankModel hZF height) (x y : M.Domain) :
    M.PairMember (kp_pair_l (ZF.modelsKP hZF)) x y model.relation ↔
      M.mem x model.segment.carrier ∧ M.mem y model.segment.carrier ∧ M.mem x y :=
  model.membership.2 x y

structure RankEmbedding (sourceHeight targetHeight : M.Domain) where
  source : RankModel hZF sourceHeight
  target : RankModel hZF targetHeight
  omega : M.Domain
  isOmega : M.IsOmega omega
  graph : M.Domain
  elementary : Smap_d (kp_pair_l (ZF.modelsKP hZF)) omega source.code target.code
    source.segment.carrier target.segment.carrier graph

theorem RankEmbedding.graph_isSetInjection
    {sourceHeight targetHeight : M.Domain}
    (embedding : RankEmbedding hZF sourceHeight targetHeight) :
    M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF)) embedding.graph
      embedding.source.segment.carrier embedding.target.segment.carrier :=
  embedding.elementary.1

theorem RankEmbedding.externalFormulaPreservation
    {sourceHeight targetHeight : M.Domain}
    (embedding : RankEmbedding hZF sourceHeight targetHeight)
    {n} (φ : Formula 1 n) (hφ : φ.FreeClosed)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := embedding.source.relation)
      embedding.source.membership.1.2.1) n)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := embedding.target.relation)
      embedding.target.membership.1.2.1) n)
    (hp : ∀ i, M.PairMember (kp_pair_l (ZF.modelsKP hZF)) (ρ.bound i).val (η.bound i).val embedding.graph) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ :=
  smap_source_l (kp_pair_l (ZF.modelsKP hZF)) hZF embedding.isOmega embedding.source.membership.1
    embedding.target.membership.1 embedding.elementary φ hφ ρ η hp

structure RankSelfEmbedding (height : M.Domain) where
  model : RankModel hZF height
  omega : M.Domain
  isOmega : M.IsOmega omega
  graph : M.Domain
  elementary : Smap_d (kp_pair_l (ZF.modelsKP hZF)) omega model.code model.code
    model.segment.carrier model.segment.carrier graph

def RankSelfEmbedding.toEmbedding {height : M.Domain}
    (embedding : RankSelfEmbedding hZF height) :
    RankEmbedding hZF height height where
  source := embedding.model
  target := embedding.model
  omega := embedding.omega
  isOmega := embedding.isOmega
  graph := embedding.graph
  elementary := embedding.elementary

theorem RankSelfEmbedding.graph_isSetInjection {height : M.Domain}
    (embedding : RankSelfEmbedding hZF height) :
    M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF)) embedding.graph
      embedding.model.segment.carrier embedding.model.segment.carrier :=
  embedding.elementary.1

def IsCriticalPointOn (graph source critical : M.Domain) : Prop :=
  M.mem critical source ∧ M.IsOrdinal critical ∧
    (∀ β, M.mem β critical → Rd_entry_d β β graph) ∧
    ¬ Rd_entry_d critical critical graph

def IsNontrivialFromTo (graph source target : M.Domain) : Prop :=
  ∃ x y, M.mem x source ∧ M.mem y target ∧ Rd_entry_d x y graph ∧ x ≠ y

def IsNontrivialOn (graph source : M.Domain) : Prop :=
  IsNontrivialFromTo graph source source

theorem criticalPointOn_nontrivialFromTo
    {graph source target critical : M.Domain}
    (hcritical : IsCriticalPointOn graph source critical)
    (hgraph : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hZF)) graph source target) :
    IsNontrivialFromTo graph source target := by
  obtain ⟨image, himage, edge⟩ := hgraph.1.2.2 critical hcritical.1
  refine ⟨critical, image, hcritical.1, himage, edge, ?_⟩
  intro equality
  subst image
  exact hcritical.2.2.2 edge

theorem RankEmbedding.criticalPoint_nontrivial
    {sourceHeight targetHeight critical : M.Domain}
    (embedding : RankEmbedding hZF sourceHeight targetHeight)
    (hcritical : IsCriticalPointOn embedding.graph
      embedding.source.segment.carrier critical) :
    IsNontrivialFromTo embedding.graph embedding.source.segment.carrier
      embedding.target.segment.carrier :=
  criticalPointOn_nontrivialFromTo hZF hcritical embedding.graph_isSetInjection

end Reinhardt.SetTheory
