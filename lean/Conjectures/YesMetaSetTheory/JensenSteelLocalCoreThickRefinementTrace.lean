import Conjectures.YesMetaSetTheory.JensenSteelWeaselLocalDefinabilityPrefix.LocalCorePrefixRepresentation
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison.ThickIterationHull
import YesMetaZFC.SetTheory.Card.FiniteSequenceSyntax
import YesMetaZFC.SetTheory.Filter.Internal
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreThickRefinementTrace.LocalCoreThickRefinements

theorem Conjectures.YesMetaSetTheory.JensenSteelLocalCoreThickRefinementTrace :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  ∀ {ω c d R S j e X Y δ θ τ sourceAllowed targetAllowed
      κ length family G U V T D F K D' K' cutoff P Q : M.Domain}
    (hω : M.IsOmega ω) (hcf : M.IsCofinality I κ δ)
    (regular : M.IsRegularCardinal I τ)
    (ωκ : M.mem ω κ) (τκ : M.mem τ κ) (small : M.mem length κ)
    (fn : YesMetaZFC.SetTheory.InnerModel.Fn0_d length family G) (nonempty : ∃ idx, M.mem idx length)
    (clubs : ∀ idx C, Row idx C G → YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_tau_club_d I δ τ C)
    (clubAllowed : ∀ idx C, Row idx C G → M.MemberSubset C sourceAllowed)
    (continuousRows : ∀ idx C, Row idx C G →
      ∀ a b, M.mem a C → M.IsCofinality I τ a → M.PairMember I a b j →
        ∀ y, M.mem y b → ∃ x z, M.mem x a ∧
          M.PairMember I x z j ∧ M.mem y z)
    (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (target : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
    (ordinalMap : M.IsCofinalOrdinalSequence I j δ θ)
    (arrow : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y e)
    (agrees : ∀ a b, M.PairMember I a b j → M.PairMember I a b e)
    (δX : M.MemberSubset δ X) (θY : M.MemberSubset θ Y)
    (sourceSpec : ∀ A, M.mem A U ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I X δ τ sourceAllowed A)
    (targetSpec : ∀ A, M.mem A V ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I Y θ τ targetAllowed A)
    (sourceFilter : YesMetaZFC.SetTheory.FilterZF.IsFilter_d (ℳ := M) X U)
    (targetFilter : YesMetaZFC.SetTheory.FilterZF.IsFilter_d (ℳ := M) Y V)
    (allowed : ∀ a b, M.mem a sourceAllowed → M.PairMember I a b j →
      M.mem b targetAllowed)
    (oCut : M.IsOrdinal cutoff)
    (fixesCut : ∀ x, M.mem x cutoff → M.PairMember I x x e)
    (sourceSeeds : ∀ A, M.mem A U → M.MemberSubset A X)
    (sourceGraph : M.IsSetFunctionFromTo I K D X)
    (targetGraph : M.IsSetFunctionFromTo I K' D' Y)
    (tuples : YesMetaZFC.SetTheory.Fseq_space_d I ω X F)
    (tableDomain : M.IsCartesianProduct I D T F)
    (rows : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_hull_rows_d I ω X Y T K K' e)
    (sourcePrefix : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_local_core_prefix_spec_d Z ω X T K U P)
    (targetPrefix : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_local_core_prefix_spec_d Z ω Y T K' V Q),
    ∃ C ran,
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_strong_thick_d I δ τ sourceAllowed C ∧
      (∀ a b, M.mem a C → M.IsCofinality I τ a → M.PairMember I a b j →
        ∀ y, M.mem y b → ∃ x z, M.mem x a ∧
          M.PairMember I x z j ∧ M.mem y z) ∧
      M.IsRangeOf I ran e ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_thick_d I Y θ τ targetAllowed ran ∧
      (∀ μ, M.mem μ cutoff → (M.mem μ P ↔ M.mem μ Q)) := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_local_core_nodrop_range_prefix_trace_l
