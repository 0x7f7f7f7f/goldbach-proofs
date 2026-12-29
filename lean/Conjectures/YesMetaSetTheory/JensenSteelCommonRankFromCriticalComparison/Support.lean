import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawCoherence
import YesMetaZFC.SetTheory.LargeCardinal.Extender.StrengthAgreement

/-! # 从原根到拥有者的实际比较取得共有相对秩段

原根已有的相对秩段沿实际比较搬到拥有者。比较临界点必须高于该段的秩高度；
精确像条件表示比较在这一段没有创新。得到同一集合在两边的相对秩后，固定图
通过传递性把拥有者内 `μ` 的子集返回原根，不再消费双方秩相合定理。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 实际比较的临界点高于 `α`，且秩段像是精确像时，产生两边同一相对秩段、
    固定有界秩图以及 `μ` 的子集返回。`exactRange` 是第一次分歧及无创新论证
    应当提供的比较性质；本定理不把共同层或双方秩相合作为输入。 -/
theoremₛ js_owner_root_common_rank_prefix_of_critical_comparison_l
    {ω μ K K' O P W R c d f θ θ' α V τ Eroot : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K O P) (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K' W R)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d O P)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d W O f)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W f θ θ') (hαθ : M.mem α θ)
    (hV : M.mem V W) (rankW : Vr_d W α V)
    (sharedRoot : Ja_value_d Eroot τ V) (height : Ra_height_d α V)
    (hμV : M.mem μ V) (lim : M.IsLimitOrdinal α)
    (exactRange : ∀ V', M.mem V' O → Rd_entry_d V V' f →
      ∀ y, M.mem y V' → ∃ x, M.mem x V ∧ Rd_entry_d x y f) :
    ∃ common,
      M.mem common O ∧ M.mem common W ∧
      Vr_d O α common ∧ Vr_d W α common ∧
      Ra_height_d α common ∧ Ja_value_d Eroot τ common ∧ M.mem μ common ∧
      Rd_entry_d common common f ∧
      (∀ x, M.mem x common → Rd_entry_d x x f) ∧
      (∀ C, M.mem C O → M.MemberSubset C μ → M.mem C W) := by
  obtain_dep ⟨V', hV'O, iV⟩ := compare.1.1.2.2 V hV
  have rel x y u v (hx : Rd_entry_d x u f) (hy : Rd_entry_d y v f) :
      M.mem x y ↔ M.mem u v :=
    compare.member_l (kp_pair_l (ZF.modelsKP Z)) Z root.omega rootModel ownerModel hx hy
  have cover : ∀ x, M.mem x V' → ∃ y, M.mem y V ∧ Rd_entry_d y x f :=
    fun x hx => exactRange V' hV'O iV x hx
  have hα : Rd_entry_d α α f := critical.fixed α hαθ
  have wc := rankW
  obtain_dep ⟨B, F, hB, hF, cx⟩ := wc
  obtain_dep ⟨B', hB', iB⟩ := compare.1.1.2.2 B hB
  obtain_dep ⟨F', hF', iF⟩ := compare.1.1.2.2 F hF
  let ψ : Formula 1 5 := vc_matrix_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have tr := compare.forall_delta_l Z root.omega root.transitive owner.transitive
    rootModel ownerModel ψ (by simp -implicitDefEqProofs [ψ]) (vc_matrix_delta_l ..)
    ⟨Fin.cases F (Fin.cases B (Fin.cases V (fun _ => α))), fun _ => α⟩
    ⟨Fin.cases F' (Fin.cases B' (Fin.cases V' (fun _ => α))), fun _ => α⟩
    (Fin.cases iF (Fin.cases iB (Fin.cases iV (fun _ => hα))))
  simp only [ψ, vc_matrix_sat_l (ZF.modelsKP Z)] at tr
  have ci := tr.mp cx
  have rankImage : Vr_d O α V' := ⟨B', F', hB', hF', ci⟩
  have transitiveImage := rankImage.transitive_l owner.transitive hV'O
  obtain_dep ⟨_, point⟩ := mem_embedding_fixed_l Z root.transitive compare.1 rel
    transitiveImage (fun x hx => (cover x hx).imp (fun _ h => h.2))
  have same : V = V' := Z.1.eq_of_same_members V V' (fun x => ⟨
    fun hx => by
      obtain_dep ⟨y, _, hxy⟩ := compare.1.1.2.2 x (root.transitive V hV x hx)
      have hy := (rel x V y V' hxy iV).mp hx
      have yx := compare.1.2 x y y hxy (point y hy)
      exact yx.symm ▸ hy,
    fun hx => (rel x V x V' (point x hx) iV).mpr hx⟩)
  subst V'
  have rankO : Vr_d O α V := rankImage
  have agree : Ea_agree_d ω μ O W := by
    intro n D A hn hD hA
    exact ((owner.rank_agree_l Z hV'O rankO lim hμV) n D A hn hD hA).symm.trans
      ((root.rank_agree_l Z hV rankW lim hμV) n D A hn hD hA)
  have returnSubset (C : M.Domain) (hC : M.mem C O) (sub : M.MemberSubset C μ) :
      M.mem C W :=
    agree.subset_l.set_l Z owner root hC sub
  exact ⟨V, hV'O, hV, rankO, rankW, height, sharedRoot, hμV, iV, point,
    returnSubset⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
