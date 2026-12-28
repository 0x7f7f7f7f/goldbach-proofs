import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderMacro
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Trace
import YesMetaZFC.SetTheory.Card.SmallBound
import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.Model.SetTheory.Source.FinitePartial
import Conjectures.YesMetaSetTheory.JensenSteelPrefixAndLocalSourceBounds.CoverCountableCopyRestrictedEmptySupport
import Conjectures.YesMetaSetTheory.JensenSteelPrefixAndLocalSourceBounds.CoverCountablePositiveRootInternalWitnessPool
import Conjectures.YesMetaSetTheory.JensenSteelPrefixAndLocalSourceBounds.CoverEarlyRootCanonicalCutCarrier
import Conjectures.YesMetaSetTheory.JensenSteelPrefixAndLocalSourceBounds.CoverLeastWitnessCanonicalCodeCarrier
import Conjectures.YesMetaSetTheory.JensenSteelPrefixAndLocalSourceBounds.LocalCoreSkolemFiniteSourceInputs
import Conjectures.YesMetaSetTheory.JensenSteelPrefixAndLocalSourceBounds.RelativeUltrapowerSmallRepresentativeBounds

theorem Conjectures.YesMetaSetTheory.JensenSteelPrefixAndLocalSourceBounds :
  (∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {A α γ X L C : M.Domain}
    (oa : M.IsOrdinal α) (level : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α X)
    (og : M.IsOrdinal γ) (order : YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d A γ X L)
    (hC : M.mem C X),
    ∃ D, M.mem D X ∧ M.TransitiveSet D ∧ M.MemberSubset D X ∧
      M.MemberSubset C D ∧ (∀ t r, M.mem r C → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d t r L → M.mem t D)) ∧
(∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω μ K X R μ' L γ Ω τ : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K X R) (reg : M.IsRegularCardinal I Ω)
    (ωΩ : M.mem ω Ω) (μ'Ω : M.mem μ' Ω)
    (supports : M.MemberSubset L μ')
    (oτ : M.IsOrdinal τ) (ωτ : M.mem ω τ)
    (μτ : M.mem μ τ) (γτ : M.mem γ τ)
    (powerClosed : ∀ θ, M.IsInfiniteCardinal I ω θ → M.mem θ τ →
      ∀ P, M.IsPowerSetOf P θ →
        ∃ ξ, M.mem ξ Ω ∧ M.CardinalLessOrEqual I P ξ),
    ∀ b, M.mem b γ → ∃ χ G, M.mem χ Ω ∧ M.IsInfiniteCardinal I ω χ ∧
      M.CardinalLessOrEqual I L χ ∧ M.CardinalLessOrEqual I G χ ∧
      ∀ n D f, M.mem n ω → YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d μ n D → M.mem f X →
        YesMetaZFC.SetTheory.InnerModel.Fn0_d D b f → M.mem f G) ∧
(∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω carrier length tuple : M.Domain}
    (hω : M.IsOmega ω) (hcarrier : M.TransitiveSet carrier)
    (pair : ∀ a b, M.mem a carrier → M.mem b carrier →
      ∃ code, M.mem code carrier ∧ YesMetaZFC.SetTheory.Pair_d M code a b)
    (union : ∀ value, M.mem value carrier →
      ∃ code, M.mem code carrier ∧ M.IsUnionOf code value)
    (hωcarrier : M.mem ω carrier)
    (hlength : M.mem length ω)
    (htuple : M.IsSetFunctionFromTo I tuple length carrier),
    ∃ bound, M.mem bound carrier ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d length bound tuple) := by
  exact ⟨
    @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_early_skolem_jensen_cut_carrier_l,
    @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_power_bound_representative_pool_l,
    @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_skolem_value_bound_of_pair_union_l⟩
