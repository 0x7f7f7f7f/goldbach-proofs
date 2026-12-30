import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_Stacking_RegularHullCertifiedSuccessor
import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_Stacking_RegularCollapseCertification

/-! # Stacking 3.4 后继分支的同一坍塌认证

在第 76 轮的同栈、同逆坍塌限制图上，使用实际 `ω`-闭源及其遗传大小界，
在 `2^{<γ} = γ` 与 `Hθ` 中补足 Definition 2.2 的认证。结论同时给出
实际栈高度小于背景基数 γ。与内部后继的比较需要吸收论证。 -/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 在同一原逆坍塌上装配第 76 轮的限制图与 Definition 2.2 认证。
    `smallP` 是实际传递源在背景基数 γ 下的大小界。 -/
theoremₛ stacking_regular_hull_successor_cert_l
    {ω θ T X γ κ lam targetStack targetE c R S P f k p Stack E : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (wκ : M.mem ω κ)
    (lim : M.IsLimitOrdinal θ) (γθ : M.mem γ θ) (hT : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ T)
    (moved : M.mem κ γ)
    (trP : M.TransitiveSet P) (collapse : Mc_iso_d X P f)
    (src : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) p P R) (dst : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c T S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω p c P T k)
    (reverse : ∀ x a, Rd_entry_d a x k ↔ Rd_entry_d x a f)
    (κγ : Rd_entry_d κ γ k) (fixed : ∀ ξ, M.mem ξ κ → Rd_entry_d ξ ξ k)
    (closedP : ∀ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) g ω P → M.mem g P)
    (closedX : ∀ g, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) g ω X → M.mem g X)
    (stackEdge : Rd_entry_d Stack targetStack k) (eEdge : Rd_entry_d E targetE k)
    (trStack : M.TransitiveSet Stack) (κStack : M.mem κ Stack)
    (olam : M.IsOrdinal lam) (height : Ra_height_d lam Stack)
    (above : M.mem κ lam) (length : lam = γ ∨ M.mem lam γ)
    (smallP : ∃ μ, M.mem μ γ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) P μ)
    (smallE : ∃ Q, M.TransitiveSet Q ∧ M.mem targetE Q ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Q γ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) γ)
    (powers : ∀ α U, M.mem α γ → M.IsPowerSetOf U α → M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U γ)
    (countable : ∀ η W, M.mem η γ → M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) W ω η →
      ∃ μ, M.mem μ γ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) W μ)
    (largeTarget : ∃ U μ, M.IsPowerSetOf U γ ∧ M.mem μ θ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) U μ) :
    M.mem lam γ ∧ ∃ Full F D U V,
      Stacking_hull_collapse_fragment_d C ω κ γ lam Stack E Full F ∧
      Stacking_collapse_cert_2_2_d (ZFC.models_zf_l C) ω κ γ lam Stack E F ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) F D U ∧
      (∀ x, M.mem x D ↔ M.mem x Stack ∧ M.MemberSubset x κ) ∧
      M.IsPowerSetOf U lam ∧ M.IsPowerSetOf V γ ∧
      ∀ x z, Rd_entry_d x z F ↔ M.mem x Stack ∧ M.MemberSubset x κ ∧
        ∃ y, Rd_entry_d x y k ∧ ∀ a, M.mem a z ↔ M.mem a y ∧ M.mem a lam := by
  have cardγ := regular.isCardinal
  have wP : M.mem ω P :=
    trP κ (map.1.1.input_mem_of_pairMember κγ) ω wκ
  have omegaγ : M.mem ω γ := cardγ.1.transitive κ moved ω wκ
  have stackMem : M.mem Stack P := map.1.1.input_mem_of_pairMember stackEdge
  have eMem : M.mem E P := map.1.1.input_mem_of_pairMember eEdge
  have stackP : M.MemberSubset Stack P := trP Stack stackMem
  have sub : M.MemberSubset lam γ := length.elim
    (fun eq => eq ▸ fun _ h => h)
    (fun lt => cardγ.1.transitive lam lt)
  have smallStack : ∃ μ, M.mem μ γ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) Stack μ := by
    obtain_dep ⟨μ, μγ, q, qq⟩ := smallP
    obtainₛ g, gg := ⟪Stack ↪ P⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) via stackP
    exact ⟨μ, μγ, ZF.exists_compositionInjection (ZFC.models_zf_l C) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) gg qq⟩
  obtain_dep ⟨Full, F, D, U, V, fullFn, fullGraph, fullPow, localFn, localGraph,
    localPow, domain, frag, fullRows, localRows⟩ :=
    stacking_regular_collapse_restriction_fragment_l C map stackP olam sub
  obtain_dep ⟨lamγ, F', D', U', cert', graph', domain', pow', rows'⟩ :=
    stacking_regular_local_collapse_cert_l C wf hw wP lim γθ hT trP src dst map κγ
      moved fixed omegaγ regular powers countable largeTarget closedP stackP κStack
      olam height smallStack eEdge smallE
  have same : F' = F := by
    apply (ZFC.models_zf_l C).1.eq_of_same_members
    intro q
    constructor
    · intro hq
      obtain_dep ⟨x, z, tag⟩ := graph'.1.1 q hq
      have hxz : Rd_entry_d x z F' := ⟨q, tag, hq⟩
      obtain_dep ⟨xStack, xκ, y, xy, cut⟩ := (rows' x z).mp hxz
      have hxF : Rd_entry_d x z F := (localRows x z).mpr ⟨xStack, xκ, y, xy, cut⟩
      obtain_dep ⟨r, rtag, rF⟩ := hxF
      exact (kpair_unique_l M (ZFC.models_zf_l C).1 tag rtag).symm ▸ rF
    · intro hq
      obtain_dep ⟨x, z, tag⟩ := localGraph.1.1 q hq
      have hxz : Rd_entry_d x z F := ⟨q, tag, hq⟩
      obtain_dep ⟨xStack, xκ, y, xy, cut⟩ := (localRows x z).mp hxz
      have hxF' : Rd_entry_d x z F' := (rows' x z).mpr ⟨xStack, xκ, y, xy, cut⟩
      obtain_dep ⟨r, rtag, rF'⟩ := hxF'
      exact (kpair_unique_l M (ZFC.models_zf_l C).1 tag rtag).symm ▸ rF'
  have hullFrag : Stacking_hull_collapse_fragment_d C ω κ γ lam Stack E Full F :=
    ⟨P, T, X, f, k, p, c, R, S, D, U, V, trP, collapse, reverse, src, dst, map,
      closedP, closedX, stackMem, eMem, trStack, κStack, κγ, fixed, olam, height,
      above, length, fullFn, localFn, fullPow, localPow, domain, frag, fullRows, localRows⟩
  exact ⟨lamγ, Full, F, D, U, V, hullFrag, same ▸ cert', localGraph, domain, localPow, fullPow,
    localRows⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
