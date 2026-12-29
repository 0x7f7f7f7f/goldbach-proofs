import Conjectures.YesMetaSetTheory.JensenSteelExactRankRangeFromLowerNumberings.Support.EnumeratedRank

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 只用真初段各自的小编号即可回收整个极限秩段的精确像。 -/
theoremₛ js_owner_root_rank_prefix_exact_range_of_numbering_l
    {ω μ K K' O P W R c d f θ θ' α V : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K O P) (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' W R)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d O P)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d W O f)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f θ θ') (hαθ : M.mem α θ)
    (hV : M.mem V W) (rankW : Vr_d W α V) (lim : M.IsLimitOrdinal α)
    (numberings : ∀ ζ, M.mem ζ α → ∃ A β e,
      M.mem A W ∧ Vr_d W ζ A ∧ M.mem β θ ∧ M.mem e W ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) e β A ∧ M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) e β A) :
    ∀ V', M.mem V' O → Rd_entry_d V V' f →
      ∀ y, M.mem y V' → ∃ x, M.mem x V ∧ Rd_entry_d x y f := by
  have hα : Rd_entry_d α α f := critical.fixed α hαθ
  intro V' hV'O iV y hy
  have rankO := (compare.hierarchy_l Z root.omega root.transitive owner.transitive
    rootModel ownerModel hα iV).mp rankW
  obtain_dep ⟨ζ, B, hζ, hB, rankB, yB⟩ :=
    sc_rank_limit_l Z owner.omega owner.transitive ownerModel owner.theory hV'O rankO lim hy
  obtain_dep ⟨A, β, e, hA, rankA, hβ, he, fn, onto⟩ := numberings ζ hζ
  have fixed := compare.enumerated_rank_fixed_l Z root.omega root.transitive owner.transitive
    rootModel ownerModel (critical.fixed ζ (critical.ordinal.transitive α hαθ ζ hζ))
    (critical.fixed β hβ) (fun i hi => critical.fixed i (critical.ordinal.transitive β hβ i hi))
    hA rankA he (fn0_of_function_l (ZF.modelsKP Z) fn) onto
  have eq : B = A := rankB.unique_l Z owner.transitive hB fixed.1 fixed.2.1
  have yy := fixed.2.2.2 y (eq ▸ yB)
  exact ⟨y, (compare.member_l (kp_pair_l (ZF.modelsKP Z)) Z root.omega rootModel ownerModel yy iV).mpr hy, yy⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
