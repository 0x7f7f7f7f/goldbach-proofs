import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderMacro
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolem
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax
import Conjectures.YesMetaSetTheory.JensenSteelMiniUniverseAndSkolemWitnesses.CoverCountablePositiveRootInternalPredicateCollection
import Conjectures.YesMetaSetTheory.JensenSteelMiniUniverseAndSkolemWitnesses.CoverEarlyRootUniformJensenCut
import Conjectures.YesMetaSetTheory.JensenSteelMiniUniverseAndSkolemWitnesses.CoverLeastWitnessOrdinalSelection
import Conjectures.YesMetaSetTheory.JensenSteelMiniUniverseAndSkolemWitnesses.LocalCoreSkolemFixedSyntaxLabels
import Conjectures.YesMetaSetTheory.JensenSteelMiniUniverseAndSkolemWitnesses.RelativeUltrapowerMiniUniverseHeight
import Conjectures.YesMetaSetTheory.JensenSteelMiniUniverseAndSkolemWitnesses.StackIterationExtensionRepresentatives

theorem Conjectures.YesMetaSetTheory.JensenSteelMiniUniverseAndSkolemWitnesses :
  (∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω μ K X R c L F Y S d j Ω A a : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω μ K X R) (sourceCode : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (targetCode : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S) (actual : YesMetaZFC.SetTheory.LargeCardinal.It_ultra_d I ω μ L F c d j)
    (family : YesMetaZFC.SetTheory.LargeCardinal.Em_source_d ω μ L X F)
    (background : M.IsUncountableCardinal I ω Ω) (LΩ : M.mem L Ω)
    (oa : M.IsOrdinal a) (limitIndex : M.IsLimitOrdinal a)
    (level : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A a X) (height : YesMetaZFC.SetTheory.InnerModel.Ra_height_d Ω X)
    (acceptable : YesMetaZFC.SetTheory.InnerModel.Ra_acceptable_d Kp A a)
    (unbounded : ∀ ξ, M.mem ξ Ω →
      ∃ θ, M.mem θ Ω ∧ M.IsInfiniteCardinal I ω θ ∧ M.mem ξ θ),
    ∃ δ, M.IsOrdinal δ ∧ (M.mem δ Ω ∨ δ = Ω) ∧
      ∀ x, M.mem x δ ↔ M.mem x Y ∧ M.IsOrdinal x) ∧
(∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω κ K X R c A L u a i n D α γ : M.Domain}
    (source : YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω κ K X R) (model : YesMetaZFC.SetTheory.Internal.Smem_d I c X R)
    (theory : YesMetaZFC.SetTheory.Internal.Sc_theory_d I ω X R)
    (oa : M.IsOrdinal α) (level : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α X)
    (og : M.IsOrdinal γ) (order : YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d A γ X L)
    (hA : M.mem A X) (hu : M.mem u X)
    (hn : M.mem n ω) (space : YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D) (hD : M.mem D X)
    (ha : M.mem a X) (hi : M.mem i X)
    (rows : ∀ s, M.mem s D → ∃ r, M.mem r X ∧
      (∃ v : Fin 5 → M.Domain, (∀ j, M.mem (v j) X) ∧ YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d v r ∧
        YesMetaZFC.SetTheory.InnerModel.Ra_cut_d A (v 1) (v 2) ∧ YesMetaZFC.SetTheory.InnerModel.Ra_swc_d Kp (v 0) (v 1) (v 2) (v 3) (v 4) u a i s)),
    ∃ Cw, M.mem Cw X ∧ M.TransitiveSet Cw ∧
      ∀ s, M.mem s D → ∀ x,
        (YesMetaZFC.SetTheory.InnerModel.Ra_sw_val_d Kp A Cw L u a i s x ↔
          YesMetaZFC.SetTheory.InnerModel.Ra_sw_val_d Kp A X L u a i s x)) ∧
(∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω sourceCode targetCode carrier sourceRelation targetCarrier targetRelation map
      default formulaSet tupleSpace labels domain graph : M.Domain}
    (hω : M.IsOmega ω) (hcarrier : M.TransitiveSet carrier)
    (htarget : M.TransitiveSet targetCarrier)
    (source : YesMetaZFC.SetTheory.Internal.Smem_d I sourceCode carrier sourceRelation)
    (target : YesMetaZFC.SetTheory.Internal.Smem_d I targetCode targetCarrier targetRelation)
    (arrow : YesMetaZFC.SetTheory.Internal.Smap_d I ω sourceCode targetCode carrier targetCarrier map)
    (sourceRule : YesMetaZFC.SetTheory.Internal.Ssk_d I ω sourceCode carrier default formulaSet tupleSpace labels domain graph)
    (hωcarrier : M.mem ω carrier)
    (pair : ∀ a b, M.mem a carrier → M.mem b carrier →
      ∃ code, M.mem code carrier ∧ YesMetaZFC.SetTheory.Pair_d M code a b)
    (union : ∀ value, M.mem value carrier →
      ∃ code, M.mem code carrier ∧ M.IsUnionOf code value),
    ∀ label, M.mem label labels → YesMetaZFC.SetTheory.InnerModel.Rd_entry_d label label map) := by
  refine ⟨@YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_mini_universe_ultrapower_height_le_l, ?_, @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_skolem_rule_fixed_of_syntax_pair_union_l⟩
  intro M Z k pair ω κ K X R c A L u a i n D α γ source model theory oa level og order hA hu hn space hD ha hi rows
  have rows' : ∀ s, M.mem s D → ∃ r, M.mem r X ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_early_skolem_witness_pack_d
        (YesMetaZFC.SetTheory.ZF.modelsKP Z) A X u a i s r := rows
  obtain ⟨Cw, hCw, trCw, read⟩ :=
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_early_skolem_uniform_jensen_minimum_read_l
      Z source model theory oa level og order hA hu hn space hD ha hi rows'
  exact ⟨Cw, hCw, trCw, fun s hs x =>
    (YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_early_skolem_bounded_minimum_denote_l
      Z A Cw L u a i s x).symm.trans (read s hs x)⟩
