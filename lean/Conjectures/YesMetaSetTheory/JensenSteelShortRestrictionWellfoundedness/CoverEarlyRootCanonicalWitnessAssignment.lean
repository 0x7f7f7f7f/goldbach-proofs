import Conjectures.YesMetaSetTheory.JensenSteelShortRestrictionWellfoundedness.CoverEarlyRootSelectedCopyRow

/-! # Claim 5.23：规范见证的单坐标赋值更新

在实际 Skolem 名字同构中用复制支撑读出规范见证的配对，再构造源赋值并搬运
矩阵真值。`named` 与 `rows` 是 `js_early_skolem_named_iso_l` 在同一对极限上
产生的两条读回律。目标更新在目标模型中已有真值，两张原赋值只运输自由参数。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在实际名字同构上以规范复制行更新存在指令的两边赋值。 -/
theoremₛ js_cover_early_root_existential_selected_copy_assignment_l
    {ω κ κ' K K' K₀ K₁ X R Y S c d π N T N' T' b b' σ
      ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W
      J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W'
      A B α β γ δ L P c₀ d₀ R₀ S₁ ρ u₀ u₁ sourceValue knownTarget targetValue
      U U' cu cu' RU SU e E₀ E₁ ν Fₚ r₀ o i s f₀ g₀ g₁ : M.Domain}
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
    (copy : Js_early_skolem_value_copy_d (ZF.modelsKP Z)
      ω κ ℓ X Y A B L P u₀ u₁ q q' π σ sourceValue targetValue)
    (known : Js_early_skolem_match_d (ZF.modelsKP Z)
      ω κ ℓ X Y A B L P u₀ u₁ q q' π σ sourceValue knownTarget)
    (src : Smdl_d (kp_pair_l (ZF.modelsKP Z)) cu U RU) (dst : Smdl_d (kp_pair_l (ZF.modelsKP Z)) cu' U' SU)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e U U') (transfer : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cu cu' U U' e)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω ν Fₚ) (instruction : Rd_entry_d r₀ o Fₚ)
    (existsOp : Sop_d (kp_pair_l (ZF.modelsKP Z)) 3 o i s)
    (hE : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E₀ ω U) (hE' : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E₁ ω U')
    (hf : M.mem f₀ E₀) (hg : M.mem g₀ E₁) (assign : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f₀ g₀)
    (named : ∀ H, M.mem H U ↔ Js_early_skolem_value_d (ZF.modelsKP Z) ω κ ℓ X A L u₀ q H)
    (rows : ∀ H H', Rd_entry_d H H' e ↔ M.mem H U ∧
      Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H H')
    (targetUpdate : Senv_update_d (kp_pair_l (ZF.modelsKP Z)) g₀ i targetValue g₁)
    (targetTrace : Ssat_d (kp_pair_l (ZF.modelsKP Z)) U' SU E₁ Fₚ ν s g₁) :
    knownTarget = targetValue ∧
      ∃ f₁,
        Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ sourceValue targetValue ∧
        Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f₀ i sourceValue f₁ ∧
        Senv_update_d (kp_pair_l (ZF.modelsKP Z)) g₀ i targetValue g₁ ∧
        Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f₁ g₁ ∧
        Ssat_d (kp_pair_l (ZF.modelsKP Z)) U RU E₀ Fₚ ν s f₁ ∧ Ssat_d (kp_pair_l (ZF.modelsKP Z)) U' SU E₁ Fₚ ν s g₁ := by
  obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨witness⟩⟩ :=
    js_early_skolem_value_copy_target_row_l Z
      source target mx my root crit owner owner' mn mn' map length
      family family' system limit system' limit' oa hx ob hy og hl od hp sx sy skolem uu copy
  obtain_dep ⟨targetEq, matched⟩ :=
    js_early_skolem_target_value_of_canonical_witness_support_l Z
      source target mx my root crit owner owner' mn mn' map κfixed low agree agree'
      length fF family family' system limit system' limit'
      oa hx ob hy og hl od hp sx sy skolem projectum lt uu known witness
  obtain_dep ⟨slotMem, matrixRef⟩ := (program.2.2 r₀ o instruction).refs_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) existsOp
  have instructionMem := (program.2.1.2.2 r₀).mpr ⟨o, instruction⟩
  have matrixMem := program.2.1.1.transitive r₀ instructionMem s matrixRef
  have sourceMember := (named sourceValue).mpr copy.value
  have matchedPair := (rows sourceValue targetValue).mpr ⟨sourceMember, matched⟩
  have targetMember := bij.1.1.output_mem_of_pairMember matchedPair
  obtain_dep ⟨f₁, sourceUpdate, sourceFn⟩ :=
    senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ((hE f₀).mp hf) slotMem sourceMember
  have targetFn := targetUpdate.function_l (kp_pair_l (ZF.modelsKP Z)) ((hE' g₀).mp hg) slotMem targetMember
  have updatedAssign := assign.update_l (kp_pair_l (ZF.modelsKP Z)) bij.1.1.1 matchedPair sourceUpdate targetUpdate
  have sourceTrace := (transfer.ssat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 src dst program matrixMem hE hE'
    ((hE f₁).mpr sourceFn) ((hE' g₁).mpr targetFn) updatedAssign).mpr targetTrace
  exact ⟨targetEq, f₁, matched, sourceUpdate, targetUpdate, updatedAssign,
    sourceTrace, targetTrace⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
