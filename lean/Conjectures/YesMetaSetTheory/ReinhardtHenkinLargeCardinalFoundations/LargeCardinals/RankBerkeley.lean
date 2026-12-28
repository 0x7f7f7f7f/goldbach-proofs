import Conjectures.YesMetaSetTheory.ReinhardtHenkinLargeCardinalFoundations.SetTheory.RankEmbedding
import YesMetaZFC.SetTheory.Card.Aleph.Basic

namespace Reinhardt.LargeCardinals

open Reinhardt.SetTheory
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel

universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)

structure RankBerkeleyWitness (lam ζ α : M.Domain) where
  embedding : RankSelfEmbedding hZF ζ
  lambdaBelowHeight : M.mem lam ζ
  alphaBelowLambda : M.mem α lam
  critical : M.Domain
  alphaBelowCritical : M.mem α critical
  criticalBelowLambda : M.mem critical lam
  fixedBelow : ∀ β, M.mem β critical → Rd_entry_d β β embedding.graph
  moved : ¬ Rd_entry_d critical critical embedding.graph

theorem RankBerkeleyWitness.heightOrdinal {lam ζ α : M.Domain}
    (witness : RankBerkeleyWitness hZF lam ζ α) : M.IsOrdinal ζ :=
  witness.embedding.model.segment.ordinal

theorem RankBerkeleyWitness.lambdaOrdinal {lam ζ α : M.Domain}
    (witness : RankBerkeleyWitness hZF lam ζ α) : M.IsOrdinal lam :=
  witness.heightOrdinal.mem witness.lambdaBelowHeight

theorem RankBerkeleyWitness.criticalOrdinal {lam ζ α : M.Domain}
    (witness : RankBerkeleyWitness hZF lam ζ α) : M.IsOrdinal witness.critical :=
  witness.lambdaOrdinal.mem witness.criticalBelowLambda

theorem RankBerkeleyWitness.criticalBelowHeight {lam ζ α : M.Domain}
    (witness : RankBerkeleyWitness hZF lam ζ α) : M.mem witness.critical ζ :=
  witness.heightOrdinal.transitive lam witness.lambdaBelowHeight
    witness.critical witness.criticalBelowLambda

theorem RankBerkeleyWitness.critical_mem {lam ζ α : M.Domain}
    (witness : RankBerkeleyWitness hZF lam ζ α) :
    M.mem witness.critical witness.embedding.model.segment.carrier :=
  RankSegment.ordinal_mem hZF witness.embedding.model.segment witness.criticalBelowHeight

theorem RankBerkeleyWitness.criticalPointOn {lam ζ α : M.Domain}
    (witness : RankBerkeleyWitness hZF lam ζ α) :
    IsCriticalPointOn witness.embedding.graph
      witness.embedding.model.segment.carrier witness.critical :=
  ⟨witness.critical_mem, witness.criticalOrdinal, witness.fixedBelow, witness.moved⟩

theorem RankBerkeleyWitness.nontrivial {lam ζ α : M.Domain}
    (witness : RankBerkeleyWitness hZF lam ζ α) :
    IsNontrivialOn witness.embedding.graph
      witness.embedding.model.segment.carrier :=
  criticalPointOn_nontrivialFromTo hZF witness.criticalPointOn
    witness.embedding.graph_isSetInjection

structure RankBerkeleyFixedWitness (lam ζ α : M.Domain) where
  data : RankBerkeleyWitness hZF lam ζ α
  lambdaFixed : Rd_entry_d lam lam data.embedding.graph

def RankBerkeleyFixedWitness.forgetFixedPoint {lam ζ α : M.Domain}
    (witness : RankBerkeleyFixedWitness hZF lam ζ α) :
    RankBerkeleyWitness hZF lam ζ α :=
  witness.data

theorem RankBerkeleyFixedWitness.nontrivial {lam ζ α : M.Domain}
    (witness : RankBerkeleyFixedWitness hZF lam ζ α) :
    IsNontrivialOn witness.data.embedding.graph
      witness.data.embedding.model.segment.carrier :=
  witness.data.nontrivial

noncomputable def RankBerkeleyWithoutFixedPoint (lam : M.Domain) : Prop :=
  (∃ ω, M.IsOmega ω ∧ M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP hZF)) ω lam) ∧
    ∀ ζ α : M.Domain, M.IsOrdinal ζ → M.mem lam ζ → M.mem α lam →
      Nonempty (RankBerkeleyWitness hZF lam ζ α)

noncomputable def RankBerkeleyFixedPoint (lam : M.Domain) : Prop :=
  (∃ ω, M.IsOmega ω ∧ M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP hZF)) ω lam) ∧
    ∀ ζ α : M.Domain, M.IsOrdinal ζ → M.mem lam ζ → M.mem α lam →
      Nonempty (RankBerkeleyFixedWitness hZF lam ζ α)

theorem rankBerkeleyFixedPoint_forgetFixedPoint {lam : M.Domain}
    (h : RankBerkeleyFixedPoint hZF lam) :
    RankBerkeleyWithoutFixedPoint hZF lam := by
  obtain ⟨hlam, witnesses⟩ := h
  refine ⟨hlam, fun ζ α hζ hlamζ hαlam => ?_⟩
  obtain ⟨witness⟩ := witnesses ζ α hζ hlamζ hαlam
  exact ⟨witness.forgetFixedPoint⟩

end Reinhardt.LargeCardinals
