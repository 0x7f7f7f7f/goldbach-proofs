import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.Logic.DefinableClassRestriction
import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.SetTheory.NBG.ClassAxioms
import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.SetTheory.RankRestriction
import YesMetaZFC.SetTheory.CumulativeRank

namespace Reinhardt.SetTheory.RankClass

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
open Reinhardt.Logic
open Reinhardt.SetTheory.NBG

universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)

def rankParameterEnv {M : Structure.{u}} (α : M.Domain) : Env M 1 :=
  ⟨fun _ => α, fun _ => α⟩

noncomputable def rankCarrierFormula : Formula 1 2 :=
  v_m kpair_convention_l (.bound 1) .newest

noncomputable def rankMemberFormula : Formula 1 2 :=
  v_bound_m kpair_convention_l .newest (.bound 1)

theorem rankCarrierFormula_freeClosed : rankCarrierFormula.FreeClosed :=
  v_m_freeClosed kpair_convention_l (.bound 1 : Term 2) (.newest : Term 2) rfl rfl

theorem rankMemberFormula_freeClosed : rankMemberFormula.FreeClosed :=
  v_bound_m_freeClosed kpair_convention_l (.newest : Term 2) (.bound 1 : Term 2) rfl rfl

theorem rankCarrierFormula_satisfies (α carrier : M.Domain) :
    Formula.satisfies ((rankParameterEnv α).push carrier) rankCarrierFormula ↔
      V_d (kp_pair_l (ZF.modelsKP hZF)) α carrier := by
  rw [rankCarrierFormula, v_sat_l (kp_pair_l (ZF.modelsKP hZF)) hZF.1]
  rfl

theorem rankMemberFormula_satisfies (α x : M.Domain) :
    Formula.satisfies ((rankParameterEnv α).push x) rankMemberFormula ↔
      V_bound_d (kp_pair_l (ZF.modelsKP hZF)) x α := by
  rw [rankMemberFormula, v_bound_sat_l (kp_pair_l (ZF.modelsKP hZF)) hZF.1]
  rfl

theorem rankMemberFormula_mem_iff {α carrier : M.Domain}
    (hRank : V_d (kp_pair_l (ZF.modelsKP hZF)) α carrier) (x : M.Domain) :
    Formula.satisfies ((rankParameterEnv α).push x) rankMemberFormula ↔
      M.mem x carrier := by
  rw [rankMemberFormula_satisfies hZF α x]
  change (∃ V, V_d (kp_pair_l (ZF.modelsKP hZF)) α V ∧ M.mem x V) ↔ M.mem x carrier
  constructor
  · rintro ⟨V, hV, hx⟩
    have hEq : V = carrier := ZF.v_unique_l (kp_pair_l (ZF.modelsKP hZF)) hZF hV hRank
    simpa [hEq] using hx
  · intro hx
    exact ⟨carrier, hRank, hx⟩

theorem rankSegment_parameterClass_iff {α : M.Domain}
    (segment : RankSegment hZF α) (x : M.Domain) :
    ParameterClass (rankParameterEnv α) rankMemberFormula x ↔
      M.mem x segment.carrier := by
  simpa [ParameterClass] using
    rankMemberFormula_mem_iff hZF segment.rank x

theorem rankSegment_parameterClass_nonempty {α : M.Domain}
    (segment : RankSegment hZF α)
    (hNonempty : ∃ x, M.mem x segment.carrier) :
    ∃ x, ParameterClass (rankParameterEnv α) rankMemberFormula x := by
  obtain ⟨x, hx⟩ := hNonempty
  exact ⟨x, (rankSegment_parameterClass_iff hZF segment x).mpr hx⟩

theorem fixedCarrier_of_fixedHeight
    (j : ClassEmbedding M M) (hj : j.Elementary)
    {α carrier image : M.Domain}
    (hRank : V_d (kp_pair_l (ZF.modelsKP hZF)) α carrier)
    (hFixedHeight : j.relation α α)
    (hCarrier : j.relation carrier image) :
    image = carrier := by
  have hBound :
      ∀ index,
        j.relation (((rankParameterEnv α).push carrier).bound index)
          (((rankParameterEnv α).push image).bound index) := by
    intro index
    refine Fin.cases hCarrier (fun _ => hFixedHeight) index
  have hPreserves :=
    classEmbedding_elementary_freeClosed j hj rankCarrierFormula
      rankCarrierFormula_freeClosed
      ((rankParameterEnv α).push carrier)
      ((rankParameterEnv α).push image)
      hBound
  have hSource : Formula.satisfies ((rankParameterEnv α).push carrier) rankCarrierFormula :=
    (rankCarrierFormula_satisfies hZF α carrier).mpr hRank
  have hTarget : Formula.satisfies ((rankParameterEnv α).push image) rankCarrierFormula :=
    hPreserves.mp hSource
  have hImageRank : V_d (kp_pair_l (ZF.modelsKP hZF)) α image :=
    (rankCarrierFormula_satisfies hZF α image).mp hTarget
  exact ZF.v_unique_l (kp_pair_l (ZF.modelsKP hZF)) hZF hImageRank hRank

noncomputable def rankSegmentRestriction
    (j : ClassEmbedding M M) (hj : j.Elementary)
    {α : M.Domain} (segment : RankSegment hZF α)
    (hFixedHeight : j.relation α α)
    (hNonempty : ∃ x, M.mem x segment.carrier) :
    ClassEmbedding
      (ClassStructure M
        (ParameterClass (rankParameterEnv α) rankMemberFormula)
        (rankSegment_parameterClass_nonempty hZF segment hNonempty))
      (ClassStructure M
        (ParameterClass (rankParameterEnv α) rankMemberFormula)
        (parameterClass_nonempty_target j hj rankMemberFormula
          rankMemberFormula_freeClosed (rankParameterEnv α) (rankParameterEnv α)
          (fun _ => hFixedHeight)
          (rankSegment_parameterClass_nonempty hZF segment hNonempty))) :=
  restrictClassEmbedding j hj rankMemberFormula rankMemberFormula_freeClosed
    (rankParameterEnv α) (rankParameterEnv α) (fun _ => hFixedHeight)
    (rankSegment_parameterClass_nonempty hZF segment hNonempty)

theorem rankSegmentRestriction_elementary
    (j : ClassEmbedding M M) (hj : j.Elementary)
    {α : M.Domain} (segment : RankSegment hZF α)
    (hFixedHeight : j.relation α α)
    (hNonempty : ∃ x, M.mem x segment.carrier) :
    (rankSegmentRestriction hZF j hj segment hFixedHeight hNonempty).Elementary :=
  fixedParameterRestriction_elementary j hj rankMemberFormula
    rankMemberFormula_freeClosed (rankParameterEnv α) (fun _ => hFixedHeight)
    (rankSegment_parameterClass_nonempty hZF segment hNonempty)

theorem rankSegment_relation_value_mem
    (j : ClassEmbedding M M) (hj : j.Elementary)
    {α : M.Domain} (segment : RankSegment hZF α)
    (hFixedHeight : j.relation α α)
    {x y : M.Domain}
    (hx : M.mem x segment.carrier)
    (hRelation : j.relation x y) :
    M.mem y segment.carrier := by
  have hSource : ParameterClass (rankParameterEnv α) rankMemberFormula x :=
    (rankSegment_parameterClass_iff hZF segment x).mpr hx
  have hTarget : ParameterClass (rankParameterEnv α) rankMemberFormula y :=
    (parameterClass_preserved j hj rankMemberFormula rankMemberFormula_freeClosed
      (rankParameterEnv α) (rankParameterEnv α) (fun _ => hFixedHeight)
      hRelation).mp hSource
  exact (rankSegment_parameterClass_iff hZF segment y).mp hTarget

theorem rankSegment_internalSubsetClosure {α : M.Domain}
    (segment : RankSegment hZF α) :
    InternalSubsetClosure M (fun x => M.mem x segment.carrier) := by
  intro subset ambient hAmbient hSubset
  exact v_subset_mem_l (kp_pair_l (ZF.modelsKP hZF)) segment.rank hAmbient hSubset

theorem rankSegment_graph_set
    {X : ClassPart M} (hReplacement : ClassReplacement X)
    (j : ClassEmbedding M M) (hj : X.Relates j.relation)
    {α : M.Domain} (segment : RankSegment hZF α)
    (fallback : M.Domain) :
    ∃ graph : M.Domain,
      RestrictedGraphSet M
        (classRestrictionRelation j
          (ParameterClass (rankParameterEnv α) rankMemberFormula) fallback)
        segment.carrier graph :=
  classRestrictionRelation_graph_set hZF.1 (kp_pair_l (ZF.modelsKP hZF)).total hReplacement j hj
    (ParameterClass (rankParameterEnv α) rankMemberFormula)
    (X.congr (X.ofDef (Henkin.Definable.memParam (0 : Fin 1) segment.carrier))
      (fun t => (rankSegment_parameterClass_iff hZF segment (t 0)).symm))
    fallback segment.carrier

theorem rankSegment_graph_set_of_separation_collection
    {X : ClassPart M} (hSeparation : ClassSeparation X)
    (hCollection : ClassCollection X)
    (j : ClassEmbedding M M) (hj : X.Relates j.relation)
    {α : M.Domain} (segment : RankSegment hZF α)
    (fallback : M.Domain) :
    ∃ graph : M.Domain,
      RestrictedGraphSet M
        (classRestrictionRelation j
          (ParameterClass (rankParameterEnv α) rankMemberFormula) fallback)
        segment.carrier graph :=
  rankSegment_graph_set hZF
    (classReplacement_of_separation_collection hSeparation hCollection)
    j hj segment fallback

theorem rankSegment_graph_mem_iff
    (j : ClassEmbedding M M)
    {α : M.Domain} (segment : RankSegment hZF α)
    (fallback graph : M.Domain)
    (hGraph : RestrictedGraphSet M
      (classRestrictionRelation j
        (ParameterClass (rankParameterEnv α) rankMemberFormula) fallback)
      segment.carrier graph)
    (pair : M.Domain) :
    M.mem pair graph ↔
      ∃ argument value : M.Domain,
        M.mem argument segment.carrier ∧ j.relation argument value ∧
          KPair_d M pair argument value := by
  exact classRestrictionRelation_graph_mem_iff_of_subset hGraph
    (fun argument hArgument =>
      (rankSegment_parameterClass_iff hZF segment argument).mpr hArgument)
    pair

theorem rankSegment_graphAmbient_of_pairClosure
    (j : ClassEmbedding M M) (hj : j.Elementary)
    {α : M.Domain} (segment : RankSegment hZF α)
    (hFixedHeight : j.relation α α)
    (fallback ambient : M.Domain)
    (hPairs : ∀ argument value pair : M.Domain,
      M.mem argument segment.carrier →
      M.mem value segment.carrier →
      KPair_d M pair argument value →
      M.mem pair ambient) :
    ∀ pair : M.Domain,
      RestrictedGraph M
        (classRestrictionRelation j
          (ParameterClass (rankParameterEnv α) rankMemberFormula) fallback)
        segment.carrier pair →
      M.mem pair ambient := by
  intro pair hPairGraph
  have hSubset : ∀ argument, M.mem argument segment.carrier →
      ParameterClass (rankParameterEnv α) rankMemberFormula argument :=
    fun argument hArgument =>
      (rankSegment_parameterClass_iff hZF segment argument).mpr hArgument
  obtain ⟨argument, value, hArgument, hRelation, hPair⟩ :=
    (restrictedGraph_classRestriction_iff j
      (ParameterClass (rankParameterEnv α) rankMemberFormula)
      fallback segment.carrier pair hSubset).mp hPairGraph
  have hValue : M.mem value segment.carrier :=
    rankSegment_relation_value_mem hZF j hj segment hFixedHeight hArgument hRelation
  exact hPairs argument value pair hArgument hValue hPair

theorem rankSegment_graph_mem
    {X : ClassPart M} (hReplacement : ClassReplacement X)
    (j : ClassEmbedding M M) (hj : X.Relates j.relation)
    {α : M.Domain} (segment : RankSegment hZF α)
    (fallback ambient : M.Domain)
    (hAmbient : M.mem ambient segment.carrier)
    (hGraphAmbient : ∀ pair : M.Domain,
      RestrictedGraph M
        (classRestrictionRelation j
          (ParameterClass (rankParameterEnv α) rankMemberFormula) fallback)
        segment.carrier pair →
      M.mem pair ambient) :
    ∃ graph : M.Domain,
      RestrictedGraphSet M
        (classRestrictionRelation j
          (ParameterClass (rankParameterEnv α) rankMemberFormula) fallback)
        segment.carrier graph ∧ M.mem graph segment.carrier := by
  obtain ⟨graph, hGraph⟩ := rankSegment_graph_set hZF hReplacement j hj segment fallback
  refine ⟨graph, hGraph, ?_⟩
  exact rankSegment_internalSubsetClosure hZF segment graph ambient hAmbient
    (fun pair hPairMem => hGraphAmbient pair ((hGraph pair).mp hPairMem))

theorem rankSelfEmbedding_restrict_of_externalFixedHeight
    (j : ClassEmbedding M M) (hj : j.Elementary)
    {upperHeight lowerHeight : M.Domain}
    (embedding : RankSelfEmbedding hZF upperHeight)
    (lower : RankModel hZF lowerHeight)
    (hAgree : ∀ {x y : M.Domain}, M.mem x embedding.model.segment.carrier →
      j.relation x y → Rd_entry_d x y embedding.graph)
    (hLowerHeight : M.mem lowerHeight upperHeight)
    (hFixedHeight : j.relation lowerHeight lowerHeight) :
    ∃ restricted : RankSelfEmbedding hZF lowerHeight,
      restricted.model = lower ∧ restricted.omega = embedding.omega ∧
      ∀ x y, Rd_entry_d x y restricted.graph ↔
        M.mem x lower.segment.carrier ∧ Rd_entry_d x y embedding.graph := by
  obtain ⟨image, hCarrier⟩ := j.isFunction.total lower.segment.carrier
  have hImageEq : image = lower.segment.carrier :=
    fixedCarrier_of_fixedHeight hZF j hj lower.segment.rank hFixedHeight hCarrier
  rw [hImageEq] at hCarrier
  have hGraphFixed : Rd_entry_d lower.segment.carrier lower.segment.carrier embedding.graph :=
    hAgree (RankModel.lowerCarrier_mem hZF embedding.model lower hLowerHeight) hCarrier
  exact RankSelfEmbedding.restrict_to_rank hZF embedding lower hGraphFixed

end Reinhardt.SetTheory.RankClass
