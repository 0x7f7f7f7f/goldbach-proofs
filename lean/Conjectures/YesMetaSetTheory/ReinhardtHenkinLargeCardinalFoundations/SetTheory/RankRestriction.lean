import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.SetTheory.RankEmbedding
import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.SetTheory.InternalTransitiveRestriction
import YesMetaZFC.Model.SetTheory.Internal.LargestSet
import YesMetaZFC.Model.SetTheory.Relations.RankImage

namespace Reinhardt.SetTheory

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)

theorem RankModel.lowerCarrier_mem
    {upperHeight lowerHeight : M.Domain}
    (upper : RankModel hZF upperHeight)
    (lower : RankModel hZF lowerHeight)
    (hLowerHeight : M.mem lowerHeight upperHeight) :
    M.mem lower.segment.carrier upper.segment.carrier :=
  ZF.v_mem_l (kp_pair_l (ZF.modelsKP hZF)) hZF lower.segment.rank upper.segment.rank hLowerHeight

theorem RankModel.lowerHeight_mem
    {upperHeight lowerHeight : M.Domain}
    (upper : RankModel hZF upperHeight)
    (_lower : RankModel hZF lowerHeight)
    (hLowerHeight : M.mem lowerHeight upperHeight) :
    M.mem lowerHeight upper.segment.carrier :=
  ZF.v_ordinal_mem_l (kp_pair_l (ZF.modelsKP hZF)) hZF upper.segment.rank hLowerHeight

theorem RankModel.relativeRank_of_limit
    {upperHeight lowerHeight : M.Domain}
    (upper : RankModel hZF upperHeight)
    (lower : RankModel hZF lowerHeight)
    (hLimit : M.IsLimitOrdinal upperHeight)
    (hLowerHeight : M.mem lowerHeight upperHeight) :
    Vr_d upper.segment.carrier lowerHeight lower.segment.carrier := by
  obtain ⟨B, F, hB, hF, hCertificate, _⟩ :=
    vr_source_l hZF upper.segment.rank hLimit hLowerHeight lower.segment.rank
  exact ⟨B, F, hB, hF, fun t _ => hCertificate t⟩

theorem RankSelfEmbedding.fixedCarrier_of_relativeRank
    {upperHeight lowerHeight : M.Domain}
    (embedding : RankSelfEmbedding hZF upperHeight)
    (lower : RankModel hZF lowerHeight)
    (hLowerHeight : M.mem lowerHeight upperHeight)
    (hFixedHeight : Rd_entry_d lowerHeight lowerHeight embedding.graph)
    (hRelative : Vr_d embedding.model.segment.carrier lowerHeight
      lower.segment.carrier) :
    Rd_entry_d lower.segment.carrier lower.segment.carrier embedding.graph := by
  have hHeight : M.mem lowerHeight embedding.model.segment.carrier :=
    RankModel.lowerHeight_mem hZF embedding.model lower hLowerHeight
  have hCarrier : M.mem lower.segment.carrier embedding.model.segment.carrier :=
    RankModel.lowerCarrier_mem hZF embedding.model lower hLowerHeight
  have sourceRank : Rr_rank_d (kp_pair_l (ZF.modelsKP hZF)) embedding.model.segment.carrier embedding.model.relation
      lowerHeight lower.segment.carrier :=
    (rr_rank_mem_l (kp_pair_l (ZF.modelsKP hZF)) (ZF.modelsKP hZF) embedding.model.membership
      (v_transitive_l (kp_pair_l (ZF.modelsKP hZF)) embedding.model.segment.rank) hHeight hCarrier).mpr hRelative
  obtain ⟨η, hη, edgeHeight⟩ := embedding.elementary.1.1.2.2 lowerHeight hHeight
  obtain ⟨W, hW, edgeCarrier⟩ := embedding.elementary.1.1.2.2 lower.segment.carrier hCarrier
  let source : Fin 2 → M.Domain := Fin.cases lower.segment.carrier (fun _ => lowerHeight)
  let target : Fin 2 → M.Domain := Fin.cases W (fun _ => η)
  have assign : ∀ i, Rd_entry_d (source i) (target i) embedding.graph :=
    Fin.cases edgeCarrier (fun _ => edgeHeight)
  have moved := ((rr_rank_truth_l (kp_pair_l (ZF.modelsKP hZF))).mp sourceRank).map_l (kp_pair_l (ZF.modelsKP hZF)) hZF embedding.isOmega
    embedding.model.membership.1 embedding.model.membership.1 embedding.elementary
    (by simp -implicitDefEqProofs) assign
  have targetRank : Rr_rank_d (kp_pair_l (ZF.modelsKP hZF)) embedding.model.segment.carrier embedding.model.relation η W :=
    (rr_rank_truth_l (kp_pair_l (ZF.modelsKP hZF))).mpr moved
  have targetRelative : Vr_d embedding.model.segment.carrier η W :=
    (rr_rank_mem_l (kp_pair_l (ZF.modelsKP hZF)) (ZF.modelsKP hZF) embedding.model.membership
      (v_transitive_l (kp_pair_l (ZF.modelsKP hZF)) embedding.model.segment.rank) hη hW).mp targetRank
  have hηEq : η = lowerHeight :=
    embedding.elementary.1.1.1.2 lowerHeight η lowerHeight edgeHeight hFixedHeight
  subst η
  have hEq : lower.segment.carrier = W :=
    hRelative.unique_l hZF (v_transitive_l (kp_pair_l (ZF.modelsKP hZF)) embedding.model.segment.rank)
      hCarrier hW targetRelative
  rw [← hEq] at edgeCarrier
  exact edgeCarrier

theorem RankSelfEmbedding.restrict_to_rank
    {upperHeight lowerHeight : M.Domain}
    (embedding : RankSelfEmbedding hZF upperHeight)
    (lower : RankModel hZF lowerHeight)
    (hFixedCarrier : Rd_entry_d lower.segment.carrier lower.segment.carrier embedding.graph) :
    ∃ restricted : RankSelfEmbedding hZF lowerHeight,
      restricted.model = lower ∧ restricted.omega = embedding.omega ∧
      ∀ x y, Rd_entry_d x y restricted.graph ↔
        M.mem x lower.segment.carrier ∧ Rd_entry_d x y embedding.graph := by
  have hUpper := RankSegment.transitive hZF embedding.model.segment
  have hLower := RankSegment.transitive hZF lower.segment
  obtain ⟨j, hElementary, hGraph⟩ := Smap_d.transitive_restrict_internal_l hZF
    embedding.isOmega hUpper hUpper embedding.model.membership embedding.model.membership
    embedding.elementary hFixedCarrier hLower hLower lower.membership lower.membership
  exact ⟨{ model := lower
           omega := embedding.omega
           isOmega := embedding.isOmega
           graph := j
           elementary := hElementary }, rfl, rfl, hGraph⟩

theorem RankSelfEmbedding.restrict_to_fixed_rank
    {upperHeight lowerHeight : M.Domain}
    (embedding : RankSelfEmbedding hZF upperHeight)
    (lower : RankModel hZF lowerHeight)
    (hLowerHeight : M.mem lowerHeight upperHeight)
    (hFixedHeight : Rd_entry_d lowerHeight lowerHeight embedding.graph)
    (hRelative : Vr_d embedding.model.segment.carrier lowerHeight lower.segment.carrier) :
    ∃ restricted : RankSelfEmbedding hZF lowerHeight,
      restricted.model = lower ∧ restricted.omega = embedding.omega ∧
      ∀ x y, Rd_entry_d x y restricted.graph ↔
        M.mem x lower.segment.carrier ∧ Rd_entry_d x y embedding.graph :=
  RankSelfEmbedding.restrict_to_rank hZF embedding lower
    (RankSelfEmbedding.fixedCarrier_of_relativeRank hZF embedding lower hLowerHeight hFixedHeight hRelative)

theorem RankSelfEmbedding.fixedCarrier_of_successor
    {upperHeight lowerHeight : M.Domain}
    (embedding : RankSelfEmbedding hZF upperHeight)
    (lower : RankModel hZF lowerHeight)
    (hSuccessor : M.SuccessorOf upperHeight lowerHeight) :
    Rd_entry_d lower.segment.carrier lower.segment.carrier embedding.graph := by
  have hTop := sr_top_power_l (ZF.v_successor_l (kp_pair_l (ZF.modelsKP hZF)) hZF lower.segment.rank
    embedding.model.segment.rank hSuccessor)
  obtain ⟨image, hImage, hEdge⟩ := embedding.elementary.1.1.2.2 _ hTop.1
  let φ : Formula 1 2 := Formula.subset .newest (.bound 1)
  let env (x : M.Domain) : Env M 1 := ⟨fun _ => x, fun _ => x⟩
  have hTransport := embedding.elementary.forall_delta_l hZF embedding.isOmega
    (RankSegment.transitive hZF embedding.model.segment)
    (RankSegment.transitive hZF embedding.model.segment)
    embedding.model.membership embedding.model.membership φ
    (by simp [φ]) (.atom _ _ _) (env lower.segment.carrier) (env image) (fun _ => hEdge)
  simp only [φ, Formula.satisfies_subset_iff] at hTransport
  have hLargest :
      (∀ a, M.mem a embedding.model.segment.carrier → M.MemberSubset a lower.segment.carrier) ↔
        (∀ a, M.mem a embedding.model.segment.carrier → M.MemberSubset a image) := hTransport
  have hEqual := hTop.unique_l hZF.1 ⟨hImage, hLargest.mp hTop.2⟩
  exact hEqual.symm ▸ hEdge

theorem RankSelfEmbedding.restrict_to_predecessor
    {upperHeight lowerHeight : M.Domain}
    (embedding : RankSelfEmbedding hZF upperHeight)
    (lower : RankModel hZF lowerHeight)
    (hSuccessor : M.SuccessorOf upperHeight lowerHeight) :
    ∃ restricted : RankSelfEmbedding hZF lowerHeight,
      restricted.model = lower ∧ restricted.omega = embedding.omega ∧
      ∀ x y, Rd_entry_d x y restricted.graph ↔
        M.mem x lower.segment.carrier ∧ Rd_entry_d x y embedding.graph :=
  RankSelfEmbedding.restrict_to_rank hZF embedding lower
    (RankSelfEmbedding.fixedCarrier_of_successor hZF embedding lower hSuccessor)

end Reinhardt.SetTheory
