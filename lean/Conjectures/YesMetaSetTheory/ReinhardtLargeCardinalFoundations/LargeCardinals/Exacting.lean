import YesMetaZFC.Model.SetTheory.Embedding.Elementary
import YesMetaZFC.Model.SetTheory.Embedding.TransitiveRestriction
import YesMetaZFC.Model.SetTheory.FunctionSemantics
import YesMetaZFC.SetTheory.Card.Basic
import YesMetaZFC.SetTheory.Cumulative
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph

namespace Reinhardt.LargeCardinals

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.InnerModel
open Definitional.Project

universe u

private noncomputable def PairI {M : Structure.{u}} (hZF : M.Models ZF) :
    kpair_convention_l.Interpretation M :=
  kp_pair_l (ZF.modelsKP hZF)

noncomputable def CriticalPointAt {M : Structure.{u}}
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    (κ κ' j : M.Domain) : Prop :=
  M.IsOrdinal κ ∧ M.IsOrdinal κ' ∧ M.PairMember I κ κ' j ∧ κ' ≠ κ ∧
    ∀ α, M.IsOrdinal α → M.mem α κ → M.PairMember I α α j

structure ExactingWitness {M : Structure.{u}} (hZF : M.Models ZF)
    (ω ζ lam Vζ Vlam X c d Rζ RX j : M.Domain) : Prop where
  zetaOrdinal : M.IsOrdinal ζ
  lambdaBelowZeta : M.mem lam ζ
  rankZeta : V_d (PairI hZF) ζ Vζ
  rankLambda : V_d (PairI hZF) lam Vlam
  zetaModel : Smem_d (PairI hZF) c Vζ Rζ
  subModel : Smem_d (PairI hZF) d X RX
  substructure : Ssub_d (PairI hZF) c d Vζ Rζ X RX
  elementary : Selem_d (PairI hZF) ω c d
  embedding : Smap_d (PairI hZF) ω d c X Vζ j
  containsRank : M.MemberSubset Vlam X
  containsLambda : M.mem lam X
  fixesLambda : M.PairMember (PairI hZF) lam lam j
  movesBelowLambda :
    ¬ ∀ α, M.IsOrdinal α → M.mem α lam → M.PairMember (PairI hZF) α α j

noncomputable def Exacting {M : Structure.{u}} (hZF : M.Models ZF)
    (lam : M.Domain) : Prop :=
  M.IsCardinal (PairI hZF) lam ∧
    ∃ ω, M.IsOmega ω ∧
      ∀ ζ, M.IsOrdinal ζ → M.mem lam ζ →
        ∃ Vζ Vlam X c d Rζ RX j,
          ExactingWitness hZF ω ζ lam Vζ Vlam X c d Rζ RX j

structure UltraexactingWitness {M : Structure.{u}} (hZF : M.Models ZF)
    (ω ζ lam Vζ Vlam X c d Rζ RX j r : M.Domain) : Prop where
  zetaOrdinal : M.IsOrdinal ζ
  lambdaBelowZeta : M.mem lam ζ
  rankZeta : V_d (PairI hZF) ζ Vζ
  rankLambda : V_d (PairI hZF) lam Vlam
  zetaModel : Smem_d (PairI hZF) c Vζ Rζ
  subModel : Smem_d (PairI hZF) d X RX
  substructure : Ssub_d (PairI hZF) c d Vζ Rζ X RX
  elementary : Selem_d (PairI hZF) ω c d
  embedding : Smap_d (PairI hZF) ω d c X Vζ j
  containsRank : M.MemberSubset Vlam X
  containsLambda : M.mem lam X
  fixesLambda : M.PairMember (PairI hZF) lam lam j
  movesBelowLambda :
    ¬ ∀ α, M.IsOrdinal α → M.mem α lam → M.PairMember (PairI hZF) α α j
  restrictionMem : M.mem r X
  restriction : M.IsRestrictionOf (PairI hZF) r j Vlam

noncomputable def Ultraexacting {M : Structure.{u}} (hZF : M.Models ZF)
    (lam : M.Domain) : Prop :=
  M.IsCardinal (PairI hZF) lam ∧
    ∃ ω, M.IsOmega ω ∧
      ∀ ζ, M.IsOrdinal ζ → M.mem lam ζ →
        ∃ Vζ Vlam X c d Rζ RX j r,
          UltraexactingWitness hZF ω ζ lam Vζ Vlam X c d Rζ RX j r

theorem UltraexactingWitness.toExacting {M : Structure.{u}} (hZF : M.Models ZF)
    {ω ζ lam Vζ Vlam X c d Rζ RX j r : M.Domain}
    (w : UltraexactingWitness hZF ω ζ lam Vζ Vlam X c d Rζ RX j r) :
    ExactingWitness hZF ω ζ lam Vζ Vlam X c d Rζ RX j :=
  { zetaOrdinal := w.zetaOrdinal
    lambdaBelowZeta := w.lambdaBelowZeta
    rankZeta := w.rankZeta
    rankLambda := w.rankLambda
    zetaModel := w.zetaModel
    subModel := w.subModel
    substructure := w.substructure
    elementary := w.elementary
    embedding := w.embedding
    containsRank := w.containsRank
    containsLambda := w.containsLambda
    fixesLambda := w.fixesLambda
    movesBelowLambda := w.movesBelowLambda }

theorem UltraexactingWitness.restriction_isSetInjectionFromTo
    {M : Structure.{u}} (hZF : M.Models ZF)
    {ω ζ lam Vζ Vlam X c d Rζ RX j r : M.Domain}
    (w : UltraexactingWitness hZF ω ζ lam Vζ Vlam X c d Rζ RX j r) :
    M.IsSetInjectionFromTo (PairI hZF) r Vlam Vζ :=
  ⟨w.restriction.isSetFunctionFromTo w.embedding.1.1 w.containsRank,
    fun x y z hx hy =>
      w.embedding.1.2 x y z
        ((w.restriction.2 x z).mp hx).2
        ((w.restriction.2 y z).mp hy).2⟩

theorem ultraexacting_implies_exacting {M : Structure.{u}}
    (hZF : M.Models ZF) {lam : M.Domain}
    (h : Ultraexacting hZF lam) : Exacting hZF lam := by
  rcases h with ⟨hlam, ω, hω, hall⟩
  refine ⟨hlam, ω, hω, ?_⟩
  intro ζ hζ hlamζ
  rcases hall ζ hζ hlamζ with ⟨Vζ, Vlam, X, c, d, Rζ, RX, j, r, hw⟩
  exact ⟨Vζ, Vlam, X, c, d, Rζ, RX, j, UltraexactingWitness.toExacting hZF hw⟩

structure ExtendibleWitness {M : Structure.{u}} (hZF : M.Models ZF)
    (ω ζ η κ κ' Vζ Vη c d Rζ Rη j : M.Domain) : Prop where
  zetaOrdinal : M.IsOrdinal ζ
  etaOrdinal : M.IsOrdinal η
  kappaBelowZeta : M.mem κ ζ
  zetaBelowEta : M.mem ζ η
  rankZeta : V_d (PairI hZF) ζ Vζ
  rankEta : V_d (PairI hZF) η Vη
  sourceModel : Smem_d (PairI hZF) c Vζ Rζ
  targetModel : Smem_d (PairI hZF) d Vη Rη
  embedding : Smap_d (PairI hZF) ω c d Vζ Vη j
  critical : CriticalPointAt (PairI hZF) κ κ' j
  imageAboveZeta : M.mem ζ κ'

noncomputable def Extendible {M : Structure.{u}} (hZF : M.Models ZF)
    (κ : M.Domain) : Prop :=
  M.IsCardinal (PairI hZF) κ ∧
    ∃ ω, M.IsOmega ω ∧
      ∀ ζ, M.IsOrdinal ζ → M.mem κ ζ →
        ∃ η κ' Vζ Vη c d Rζ Rη j,
          ExtendibleWitness hZF ω ζ η κ κ' Vζ Vη c d Rζ Rη j

noncomputable def UltraexactingAboveExtendible {M : Structure.{u}}
    (hZF : M.Models ZF) : Prop :=
  ∃ δ lam, M.mem δ lam ∧ Extendible hZF δ ∧ Ultraexacting hZF lam

end Reinhardt.LargeCardinals
