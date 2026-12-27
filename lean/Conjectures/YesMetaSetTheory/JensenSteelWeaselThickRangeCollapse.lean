import Conjectures.YesMetaSetTheory.JensenSteelComparisonExcludesOldRoot.CoverComparisonFirstArrow
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison.ThickIterationHull
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison.ThickIterationRange
import Conjectures.YesMetaSetTheory.JensenSteelWeaselThickRangeCollapse.CoveringTerminalWeaselHull

theorem Conjectures.YesMetaSetTheory.JensenSteelWeaselThickRangeCollapse :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let membership := YesMetaZFC.SetTheory.Internal.Smem_d I
  let elementaryMap := YesMetaZFC.SetTheory.Internal.Smap_d I
  let sourceCertificate := YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I
  let finiteSet := YesMetaZFC.SetTheory.Finite_d I
  let collapseIso := YesMetaZFC.SetTheory.Mc_iso_d (M := M)
  let hull := YesMetaZFC.SetTheory.Fc_hull_d I
  let finiteTuples := YesMetaZFC.SetTheory.Fseq_space_d I
  let strongThick := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_strong_thick_d I
  let thick := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I
  let agreeRows := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_hull_rows_d I
  let factorData (ω N Y σ θ τ targetAllowed labels targetEval : M.Domain) : Prop :=
    ∃ i δ sourceAllowed C keys tuples eval,
      M.IsCofinalOrdinalSequence I i δ θ ∧
      (∀ a b, M.PairMember I a b i → entry a b σ) ∧
      strongThick δ τ sourceAllowed C ∧
      (∀ a b, M.mem a C → M.IsCofinality I τ a → M.PairMember I a b i →
        ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember I x z i ∧ M.mem y z) ∧
      (∀ a b, M.mem a C → M.mem a sourceAllowed → M.PairMember I a b i →
        M.mem b targetAllowed) ∧
      M.IsSetFunctionFromTo I eval keys N ∧ finiteTuples ω N tuples ∧
      M.IsCartesianProduct I keys labels tuples ∧
      agreeRows ω N Y labels eval targetEval σ
  let parameterHull (ω Y θ τ allowed labels eval μ z : M.Domain) : Prop :=
    ∀ Γ A H, thick Y θ τ allowed Γ →
      (∀ x, M.mem x A ↔ M.mem x Γ ∨ M.mem x μ ∨ M.mem x z) →
      hull ω Y labels eval A H →
      ∃ C f, M.TransitiveSet C ∧ collapseIso H C f ∧
        ∀ B, M.mem B Y → M.MemberSubset B μ → M.mem B C
  ∀ {ω b d N R Y S K σ v z μ θ τ targetAllowed labels targetKeys targetEval : M.Domain}
    (tN : M.TransitiveSet N) (source : membership b N R) (target : membership d Y S)
    (targetSource : sourceCertificate ω ω K Y S)
    (arrow : elementaryMap ω b d N Y σ) (parameter : entry v z σ)
    (fixed : ∀ x, M.mem x μ → entry x x σ) (atμ : entry μ μ σ)
    (finite : finiteSet ω z)
    (targetGraph : M.IsSetFunctionFromTo I targetEval targetKeys Y)
    (data : factorData ω N Y σ θ τ targetAllowed labels targetEval)
    (hullAt : parameterHull ω Y θ τ targetAllowed labels targetEval μ z),
    ∃ ran F, M.IsRangeOf I ran σ ∧ thick Y θ τ targetAllowed ran ∧
      hull ω Y labels targetEval ran ran ∧ collapseIso ran N F ∧
      ∀ A, M.MemberSubset A μ → (M.mem A N ↔ M.mem A Y) := by
  intro M Z
  dsimp only
  intro ω b d N R Y S K σ v z μ θ τ targetAllowed labels targetKeys targetEval
  intro tN source target targetSource arrow parameter fixed atμ finite targetGraph data hullAt
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_weasel_parameter_hull_range_l Z tN source target targetSource arrow parameter
    fixed atμ finite targetGraph data hullAt
