import YesMetaZFC.Model.SetTheory.Embedding.ElementaryTrace
import YesMetaZFC.SetTheory.Collapse.Uniqueness
import YesMetaZFC.SetTheory.FinitaryHullSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCriticalPoint.Support.CoverLeastWitnessTerminalCopyProduction
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCriticalPoint.Support.CoverOwnerRelativePowersetLocalEnumeration
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCriticalPoint.Support.LocalCoreInductiveInitialSegmentCoherence
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCriticalPoint.Support.StackCofinalCandidateCollection
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCriticalPoint.Support.StackConstructionActiveRowOrigin
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCriticalPoint.Support.ThickCollapsingWeaselDefiningHull
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCriticalPoint.Support.ThickHullGapCollapseCriticalExtender
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCriticalPoint.Support.ThickHullGapHullPropertyTrace
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCriticalPoint.Support.ThickHullGapTransfiniteSeedArchive
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCriticalPoint.Support.CertifiedActivationStageCollection

theorem Conjectures.YesMetaSetTheory.JensenSteelThickHullCriticalPoint :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω X T K c R p C S T₀ D₀ K₀ seed hull ν : M.Domain}
    (hω : M.IsOmega ω) (trans : M.TransitiveSet X)
    (source : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (skolem : YesMetaZFC.SetTheory.Internal.Ssk_d I ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember I a x K₀ → M.PairMember I a x K)
    (hHull : YesMetaZFC.SetTheory.Fc_hull_d I ω X T K seed hull)
    (hν : M.IsOrdinal ν)
    (lower : ∀ α, M.mem α ν → M.mem α hull)
    (miss : ¬ M.mem ν hull)
    (upper : ∃ b, M.mem b hull ∧ M.IsOrdinal b ∧ (ν = b ∨ M.mem ν b)),
    ∃ B F j e R' image,
      M.TransitiveSet B ∧ YesMetaZFC.SetTheory.Mc_iso_d hull B F ∧
      M.IsSetBijectionFromTo I j B hull ∧
      (∀ x y, M.PairMember I y x j ↔ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y F) ∧
      YesMetaZFC.SetTheory.Internal.Smem_d I e B R' ∧
      YesMetaZFC.SetTheory.Internal.Smap_d I ω e c B X j ∧
      YesMetaZFC.SetTheory.InnerModel.Rd_entry_d ν image j ∧ M.mem ν image ∧
      (∀ α, M.mem α ν → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d α α j) ∧
      (∀ θ, M.IsOrdinal θ → M.mem θ hull →
        (ν = θ ∨ M.mem ν θ) → (image = θ ∨ M.mem image θ)) ∧
      (∀ b, M.mem b hull → M.IsOrdinal b →
        (ν = b ∨ M.mem ν b) → (image = b ∨ M.mem image b)) ∧
      YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I X j ν image ∧
      ∀ B' F', M.TransitiveSet B' → YesMetaZFC.SetTheory.Mc_iso_d hull B' F' →
        (B = B' ∧ F = F') := by
  intro M Z I
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_thick_hull_inverse_collapse_critical_l Z
