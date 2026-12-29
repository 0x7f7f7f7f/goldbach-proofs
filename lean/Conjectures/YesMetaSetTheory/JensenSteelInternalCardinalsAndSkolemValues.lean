import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderMacro
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolem
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Ultrapower
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax
import Conjectures.YesMetaSetTheory.JensenSteelInternalCardinalsAndSkolemValues.CoverCountablePositiveRootAmenableCollection
import Conjectures.YesMetaSetTheory.JensenSteelInternalCardinalsAndSkolemValues.CoverEarlyRootInternalJensenOrder
import Conjectures.YesMetaSetTheory.JensenSteelInternalCardinalsAndSkolemValues.CoverLeastWitnessTreeCoordinateBound
import Conjectures.YesMetaSetTheory.JensenSteelInternalCardinalsAndSkolemValues.LocalCoreSkolemCanonicalLabels
import Conjectures.YesMetaSetTheory.JensenSteelInternalCardinalsAndSkolemValues.RelativeUltrapowerMiniUniverseInternalCardinals
import Conjectures.YesMetaSetTheory.JensenSteelInternalCardinalsAndSkolemValues.RelativeUltrapowerRegularJensenIndex
import Conjectures.YesMetaSetTheory.JensenSteelInternalCardinalsAndSkolemValues.StackIterationExtensionCandidateCapture

theorem Conjectures.YesMetaSetTheory.JensenSteelInternalCardinalsAndSkolemValues :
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
    (internalCardinals : ∀ ξ, M.mem ξ Ω →
      ∃ θ, M.mem θ Ω ∧ M.mem ξ θ ∧ M.IsLimitOrdinal θ ∧
        (∃ h : M.mem θ X, let nx : Nonempty {x // M.mem x X} := ⟨⟨ω, source.omega_mem⟩⟩
          (YesMetaZFC.SetTheory.InnerModel.rt_model_l X nx).IsCardinal (YesMetaZFC.SetTheory.Internal.rt_pair_l source.transitive nx Z.1
            (source.algebra_l Kp).pair) ⟨θ, h⟩)),
    ∃ δ, M.IsOrdinal δ ∧ (M.mem δ Ω ∨ δ = Ω) ∧
      ∀ x, M.mem x δ ↔ M.mem x Y ∧ M.IsOrdinal x) ∧
(∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω κ ℓ X R c A L u a i F J O B A₀ p T S q C W n v D U α γ : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ B X R) (model : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (theory : YesMetaZFC.SetTheory.Internal.Sc_theory_d I ω X R)
    (oa : M.IsOrdinal α) (level : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α X)
    (og : M.IsOrdinal γ) (orderValue : YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d A γ X L)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω κ ℓ X F)
    (system : YesMetaZFC.SetTheory.LargeCardinal.Ep_system_d I ω κ ℓ X R F J O B A₀ p T S)
    (limit : YesMetaZFC.SetTheory.Internal.Di_limit_d A₀ p T S q C W)
    (hA : M.mem A X) (hu : M.mem u X)
    (hn : M.mem n ω) (vJ : M.mem v J) (vf : YesMetaZFC.SetTheory.InnerModel.Fn0_d n ℓ v)
    (space : YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D) (hD : M.mem D X) (hU : M.mem U X)
    (ha : M.mem a X) (hi : M.mem i X)
    (rows : ∀ s, M.mem s D → ∃ r, M.mem r X ∧
      (∃ v : Fin 5 → M.Domain, (∀ j, M.mem (v j) X) ∧ YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d v r ∧
        YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A (v 1) (v 2) ∧ YesMetaZFC.SetTheory.InnerModel.Ra_swc_d Kp (v 0) (v 1) (v 2) (v 3) (v 4) u a i s))
    (total : ∀ s, M.mem s D →
      ∃ x, M.mem x U ∧ YesMetaZFC.SetTheory.InnerModel.Ra_sw_val_d Kp A X L u a i s x),
    ∃ H, M.mem H C ∧ (∃ k, M.mem k ω ∧ ∃ E w f b, M.mem b X ∧ ∃ t, M.mem t X ∧
      YesMetaZFC.SetTheory.InnerModel.Fn0_d k ℓ w ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ k E ∧
      (YesMetaZFC.SetTheory.InnerModel.Fn0_d E X f ∧ ∀ s x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s x f ↔
        M.mem s E ∧ M.mem x X ∧ YesMetaZFC.SetTheory.InnerModel.Ra_sw_val_d Kp A X L u b t s x) ∧ YesMetaZFC.SetTheory.LargeCardinal.Ep_repr_d q w f H)) ∧
(∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω c d X R Y S e u u' C C' V V' T T' D D' K K' : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X) (hY : M.TransitiveSet Y)
    (source : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (target : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
    (arrow : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y e)
    (sourceRule : YesMetaZFC.SetTheory.Internal.Ssk_d I ω c X u C V T D K)
    (targetRule : YesMetaZFC.SetTheory.Internal.Ssk_d I ω d Y u' C' V' T' D' K')
    (hωX : M.mem ω X)
    (pair : ∀ a b, M.mem a X → M.mem b X →
      ∃ code, M.mem code X ∧ YesMetaZFC.SetTheory.Pair_d M code a b)
    (union : ∀ value, M.mem value X →
      ∃ code, M.mem code X ∧ M.IsUnionOf code value),
    (∀ a b, M.mem a T →
      (YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a b e ↔ M.mem b T' ∧ b = a)) ∧
    (∀ b, M.mem b T' ↔ ∃ a, M.mem a T ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d a b e)) := by
  refine ⟨?_, ?_, @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_skolem_canonical_label_image_l⟩
  · intro M Z k pair ω μ K X R c L F Y S d j Ω A a source sourceCode targetCode actual family
      regular ωΩ LΩ oa level height acceptable internalCardinals
    apply YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_mini_universe_internal_cardinals_ultrapower_height_le_l Z source sourceCode targetCode actual family
      regular ωΩ LΩ oa level height acceptable
    intro ξ hξ
    obtain ⟨θ, hθ, ξθ, hlim, hmem, hcard⟩ := internalCardinals ξ hξ
    exact ⟨θ, hθ, ξθ, hlim, ⟨hmem, hcard⟩⟩
  · intro M Z k pair ω κ ℓ X R c A L u a i F J O B A₀ p T S q C W n v D U α γ
      source model theory oa level og order family system limit hA hu hn vJ vf space hD hU ha hi rows total
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_early_skolem_value_of_internal_jensen_order_bounded_minimum_l Z source model theory oa level og order family system limit
      hA hu hn vJ vf space hD hU ha hi rows total
