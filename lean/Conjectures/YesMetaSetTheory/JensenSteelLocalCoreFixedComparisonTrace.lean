import Conjectures.YesMetaSetTheory.JensenSteelWeaselDefinability
import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreFixedComparisonTrace.LocalCoreDifferentParameterTrace

theorem Conjectures.YesMetaSetTheory.JensenSteelLocalCoreFixedComparisonTrace :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  ∀ {ω c d R S e X Y U V T D F K D' K' cutoff P Q : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (oCut : M.IsOrdinal cutoff)
    (source : YesMetaZFC.SetTheory.Internal.Smem_d I c X R) (target : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S)
    (arrow : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d X Y e)
    (fixesCut : ∀ x, M.mem x cutoff → M.PairMember I x x e)
    (sourceSeeds : ∀ A, M.mem A U → M.MemberSubset A X)
    (targetRefine : ∀ B, M.mem B V → ∃ A B', M.mem A U ∧
      M.MemberSubset B' B ∧ YesMetaZFC.SetTheory.Ev_image_d I e A B')
    (sourceRefine : ∀ A, M.mem A U → ∃ A' B, M.mem A' U ∧
      M.MemberSubset A' A ∧ M.mem B V ∧ YesMetaZFC.SetTheory.Ev_image_d I e A' B)
    (sourceGraph : M.IsSetFunctionFromTo I K D X)
    (targetGraph : M.IsSetFunctionFromTo I K' D' Y)
    (tuples : YesMetaZFC.SetTheory.Fseq_space_d I ω X F) (tableDomain : M.IsCartesianProduct I D T F)
    (rows : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_hull_rows_d I ω X Y T K K' e)
    (sourcePrefix : ∀ x, M.mem x P ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_weasel_def_at_d I ω X T K U x)
    (targetPrefix : ∀ x, M.mem x Q ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_weasel_def_at_d I ω Y T K' V x),
    ∀ μ, M.mem μ cutoff → (M.mem μ P ↔ M.mem μ Q) := by
  intro M Z Kp I ω c d R S e X Y U V T D F K D' K' cutoff P Q
  intro hω tX oCut source target arrow fixesCut sourceSeeds targetRefine sourceRefine
  intro sourceGraph targetGraph tuples tableDomain rows sourcePrefix targetPrefix
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_local_core_prefix_fixed_trace_l Z hω tX oCut source target arrow fixesCut
    sourceSeeds targetRefine sourceRefine sourceGraph targetGraph tuples tableDomain rows
    ⟨sourcePrefix⟩ ⟨targetPrefix⟩
