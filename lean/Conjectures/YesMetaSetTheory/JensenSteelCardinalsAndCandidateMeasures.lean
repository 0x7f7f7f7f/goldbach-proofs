import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Ultrapower
import YesMetaZFC.SetTheory.Filter.SourceUltrafilter
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import Conjectures.YesMetaSetTheory.JensenSteelCardinalsAndCandidateMeasures.CoverCountablePositiveRootFiniteWitnessSupport
import Conjectures.YesMetaSetTheory.JensenSteelCardinalsAndCandidateMeasures.CoverEarlyRootInternalJensenNameCopy
import Conjectures.YesMetaSetTheory.JensenSteelCardinalsAndCandidateMeasures.CoverLeastWitnessTerminalThreshold
import Conjectures.YesMetaSetTheory.JensenSteelCardinalsAndCandidateMeasures.LocalCoreSkolemCanonicalMinimum
import Conjectures.YesMetaSetTheory.JensenSteelCardinalsAndCandidateMeasures.RelativeUltrapowerInternalCardinalLimit
import Conjectures.YesMetaSetTheory.JensenSteelCardinalsAndCandidateMeasures.StackIterationExtensionCandidateMeasure

theorem Conjectures.YesMetaSetTheory.JensenSteelCardinalsAndCandidateMeasures :
  (∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω μ K X R c L F Y S d j Ω A a : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K X R) (sourceCode : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (targetCode : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S) (actual : YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω μ L F c d j)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω μ L X F)
    (regular : M.IsRegularCardinal I Ω) (ωΩ : M.mem ω Ω) (LΩ : M.mem L Ω)
    (oa : M.IsOrdinal a)
    (level : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A a X) (height : YesMetaZFC.SetTheory.InnerModel.Ra_height_d Ω X)
    (acceptable : YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d Kp A a)
    (unbounded : ∀ ξ, M.mem ξ Ω →
      ∃ θ, M.mem θ Ω ∧ (∃ h : M.mem θ X, let nx : Nonempty {x // M.mem x X} := ⟨⟨ω, source.omega_mem⟩⟩
          (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx).IsCardinal (YesMetaZFC.SetTheory.Internal.rt_pair_l source.transitive nx Z.1
            (source.algebra_l Kp).pair) ⟨θ, h⟩) ∧ M.mem ξ θ),
    ∃ δ, M.IsOrdinal δ ∧ (M.mem δ Ω ∨ δ = Ω) ∧
      ∀ x, M.mem x δ ↔ M.mem x Y ∧ M.IsOrdinal x) ∧
(∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω κ L X F m a D U Xc : M.Domain}
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ L X F)
    (_hm : M.mem m ω) (ha : YesMetaZFC.SetTheory.InnerModel.Fn0_d m L a) (space : YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ m D)
    (row : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a U F)
    (closed : YesMetaZFC.SetTheory.InnerModel.Rd_closed_d Xc) (inside : M.MemberSubset Xc X) (hD : M.mem D Xc),
    ∃ V, YesMetaZFC.SetTheory.FilterZF.Sf_ultra_d Xc D V ∧
      ∀ A, M.mem A Xc → M.MemberSubset A D → (M.mem A V ↔ M.mem A U)) := by
  refine ⟨?_, @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_stack_candidate_support_measure_restrict_l⟩
  intro M Z k pair ω μ K X R c L F Y S d j Ω A a source sourceCode targetCode actual family
    regular ωΩ LΩ oa level height acceptable unbounded
  apply YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_mini_universe_internal_cardinals_ultrapower_height_le_of_unbounded_l Z source sourceCode targetCode actual family
    regular ωΩ LΩ oa level height acceptable
  intro ξ hξ
  obtain ⟨θ, hθ, ⟨hmem, hcard⟩, hξθ⟩ := unbounded ξ hξ
  exact ⟨θ, hθ, ⟨hmem, hcard⟩, hξθ⟩
