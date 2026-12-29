import Conjectures.YesMetaSetTheory.JensenSteelBackgroundCopyWellfoundedLimit.ArchivedPassiveLimit.CoverEarlyRootExistentialRepresentative

/-! # Claim 5.23：指定存在见证的目标真值读回

原存在指令先给出一个临时真值见证。固定源商值的运输代表把该见证读回较早
模型，规范代表定理再证明临时见证等于指定的规范目标见证。于是目标归属、
赋值更新和矩阵真值全部传给指定的规范见证；最后的既有消费者只更新并检查
这个规范见证，不把原存在量词的任意见证作为输出。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从原存在指令的实际真值读出指定规范见证的目标赋值与矩阵真值。

`transported` 只提供固定源商值的源侧归属、双射配对和规范复制代表；它不提供
目标归属、目标更新或目标矩阵真值。后三项由原指令解包、规范代表唯一性和
等号代换得到，随后送入既有规范存在见证消费者。 -/
theoremₛ js_cover_early_root_existential_canonical_target_trace_l
    {ω κ κ' K K' K₀ K₁ X R Y S c d π N T N' T' b b' σ
      ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W
      J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W'
      A B α β γ δ L P c₀ d₀ R₀ S₁ ρ u₀ u₁ sourceValue targetValue
      U U' cu cu' RU SU e E₀ E₁ ν Fₚ r₀ o i s f₀ g₀ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ N' T')
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T') (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (κfixed : Rd_entry_d κ κ σ) (low : ∀ x, M.mem x κ → Rd_entry_d x x σ)
    (agree : Ea_agree_d ω κ X N) (agree' : Ea_agree_d ω κ Y N')
    (length : Rd_entry_d ℓ ℓ' σ) (fF : Rd_entry_d F F' σ)
    (family : Em_source_d ω κ ℓ X F) (family' : Em_source_d ω κ ℓ' Y F')
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ X R F J O Z₀ A₀ p₀ T₀ S₀)
    (limit : Di_limit_d A₀ p₀ T₀ S₀ q C W)
    (system' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ' Y S F' J' O' Z₀' A₀' p₀' T₀' S₀')
    (limit' : Di_limit_d A₀' p₀' T₀' S₀' q' C' W')
    (oa : M.IsOrdinal α) (hx : Ja_value_d A α X)
    (ob : M.IsOrdinal β) (hy : Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (hl : Ra_order_value_d A γ X L)
    (od : M.IsOrdinal δ) (hp : Ra_order_value_d B δ Y P)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ X A R₀) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d₀ Y B S₁)
    (skolem : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d₀ S₁ π sx.1 sy.1)
    (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c₀ X ρ) (lt : M.mem κ ρ)
    (uu : Rd_entry_d u₀ u₁ π)
    (witness : Js_early_skolem_canonical_witness_support_d (ZF.modelsKP Z)
      ω κ ℓ ℓ' X Y A B L P u₀ u₁ q q' π σ sourceValue targetValue)
    (src : Smdl_d (kp_pair_l (ZF.modelsKP Z)) cu U RU) (dst : Smdl_d (kp_pair_l (ZF.modelsKP Z)) cu' U' SU)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e U U') (transfer : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cu cu' U U' e)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω ν Fₚ) (instruction : Rd_entry_d r₀ o Fₚ)
    (existsOp : Sop_d (kp_pair_l (ZF.modelsKP Z)) 3 o i s)
    (hE : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E₀ ω U) (hE' : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E₁ ω U')
    (hf : M.mem f₀ E₀) (hg : M.mem g₀ E₁) (assign : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f₀ g₀)
    (truth : Ssat_d (kp_pair_l (ZF.modelsKP Z)) U' SU E₁ Fₚ ν r₀ g₀)
    (transported : ∀ y g₁, M.mem y U' → Senv_update_d (kp_pair_l (ZF.modelsKP Z)) g₀ i y g₁ →
      Ssat_d (kp_pair_l (ZF.modelsKP Z)) U' SU E₁ Fₚ ν s g₁ →
      M.mem sourceValue U ∧ Rd_entry_d sourceValue y e ∧
        Js_early_skolem_value_copy_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ sourceValue y) :
    ∃ f₁ g₁,
      Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ sourceValue targetValue ∧
      Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f₀ i sourceValue f₁ ∧
      Senv_update_d (kp_pair_l (ZF.modelsKP Z)) g₀ i targetValue g₁ ∧
      Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f₁ g₁ ∧
      Ssat_d (kp_pair_l (ZF.modelsKP Z)) U RU E₀ Fₚ ν s f₁ ∧ Ssat_d (kp_pair_l (ZF.modelsKP Z)) U' SU E₁ Fₚ ν s g₁ := by
  obtain_dep ⟨_, eval⟩ := seval_exists_l (kp_pair_l (ZF.modelsKP Z)) Z U' SU E₁ Fₚ program.2.1.1
  obtain_dep ⟨y, g₁, yU', updateY, traceY⟩ :=
    (ssat_exists_l (kp_pair_l (ZF.modelsKP Z)) Z program eval instruction existsOp hg).mp truth
  obtain_dep ⟨sourceMember, sourcePair, copy⟩ := transported y g₁ yU' updateY traceY
  have known := js_early_skolem_match_of_value_copy_l Z
    source target mx my root crit owner owner' mn mn' map length family family'
    system limit system' limit' oa hx ob hy og hl od hp sx sy skolem uu copy
  obtain_dep ⟨targetEq, matched⟩ :=
    js_early_skolem_target_value_of_canonical_witness_support_l Z
      source target mx my root crit owner owner' mn mn' map κfixed low agree agree'
      length fF family family' system limit system' limit'
      oa hx ob hy og hl od hp sx sy skolem projectum lt uu known witness
  subst y
  have targetMember : M.mem targetValue U' := yU'
  have targetUpdate : Senv_update_d (kp_pair_l (ZF.modelsKP Z)) g₀ i targetValue g₁ := updateY
  have targetTrace : Ssat_d (kp_pair_l (ZF.modelsKP Z)) U' SU E₁ Fₚ ν s g₁ := traceY
  obtain_dep ⟨f₁, traced⟩ := (js_cover_early_root_existential_canonical_witness_l Z
    source target mx my root crit owner owner' mn mn' map κfixed low agree agree'
    length fF family family' system limit system' limit'
    oa hx ob hy og hl od hp sx sy skolem projectum lt uu matched witness
    src dst bij transfer program instruction existsOp hE hE' hf hg assign
    sourceMember targetMember sourcePair targetUpdate targetTrace).2
  exact ⟨f₁, g₁, traced⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
