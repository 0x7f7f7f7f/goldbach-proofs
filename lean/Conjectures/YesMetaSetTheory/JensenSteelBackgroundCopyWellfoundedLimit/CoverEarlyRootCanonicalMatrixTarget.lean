import Conjectures.YesMetaSetTheory.JensenSteelBackgroundCopyWellfoundedLimit.CoverEarlyRootCanonicalMatrixTrace
import Conjectures.YesMetaSetTheory.JensenSteelBackgroundCopyWellfoundedLimit.CoverEarlyRootCanonicalWitnessAssignment

/-! # Claim 5.23：规范矩阵的目标保存前缀

第 66 轮的有界最小包在它自己的微层中给出同槽更新和真值。这里把这份
微层证书与真实复制双射上的赋值前缀并列保存，并从实际目标图行构造目标
Jensen 见证包。目标有界最小式的读回以记录落入目标截口及其初段闭包为
精确剩余条件；本草稿不把微层真值冒充实际目标商 `U'` 上的 `targetTrace`。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 源有界最小包的微层真值，与真实复制双射上的同槽赋值前缀同时保存。

第一合取项是第 66 轮的实际微层矩阵真值；第二合取项只在已经给出选中点
所属和复制配对的实际商上更新两张赋值。这里没有声称两个合取项的真值
载体相同。 -/
theoremₛ js_early_skolem_bounded_minimum_copy_assignment_prefix_l
    {ω A Cw L u a i s x y ν Fₚ r₀ o
      U U' cu cu' RU SU e E₀ E₁ f₀ g₀ g₁ : M.Domain}
    (hw : M.IsOmega ω)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω ν Fₚ)
    (instruction : Rd_entry_d r₀ o Fₚ)
    (existsOp : Sop_d (kp_pair_l (ZF.modelsKP Z)) 3 o i s)
    (formula : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω a ν Fₚ s)
    (minimum : js_early_skolem_bounded_minimum_schema.toBinarySchema.denote
      (js_early_skolem_bounded_minimum_env A Cw L u a i) s x)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e U U')
    (src : Smdl_d (kp_pair_l (ZF.modelsKP Z)) cu U RU) (dst : Smdl_d (kp_pair_l (ZF.modelsKP Z)) cu' U' SU)
    (hE : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E₀ ω U) (hE' : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E₁ ω U')
    (hf : M.mem f₀ E₀) (hg : M.mem g₀ E₁)
    (assign : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f₀ g₀)
    (sourceMember : M.mem x U) (pair : Rd_entry_d x y e)
    (targetMember : M.mem y U')
    (targetUpdate : Senv_update_d (kp_pair_l (ZF.modelsKP Z)) g₀ i y g₁) :
    (∃ (w : M.Domain) (v : Fin 5 → M.Domain) (c E f g : M.Domain),
      M.mem w Cw ∧ M.mem x Cw ∧ M.mem s ν ∧
      Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A Cw u a i s w ∧
      Rt_tuple_d v w ∧ v 0 = x ∧
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) c (v 1) (v 3) ∧
      M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω (v 1) ∧
      M.mem g E ∧
      Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f i x g ∧
      Ssat_d (kp_pair_l (ZF.modelsKP Z)) (v 1) (v 3) E Fₚ ν s g) ∧
    (∃ f₁,
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) cu U RU ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) cu' U' SU ∧
      M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E₀ ω U ∧ M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E₁ ω U' ∧
      M.mem f₁ E₀ ∧ M.mem g₁ E₁ ∧
      Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f₀ i x f₁ ∧
      Senv_update_d (kp_pair_l (ZF.modelsKP Z)) g₀ i y g₁ ∧
      Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f₁ g₁) := by
  have micro := js_early_skolem_bounded_minimum_matrix_trace_l Z
    hw program instruction existsOp formula minimum
  obtain_dep ⟨slotMem, _matrixRef⟩ := (program.2.2 r₀ o instruction).refs_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) existsOp
  obtain_dep ⟨f₁, sourceUpdate, sourceFn⟩ :=
    senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ((hE f₀).mp hf) slotMem sourceMember
  have targetFn := targetUpdate.function_l (kp_pair_l (ZF.modelsKP Z)) ((hE' g₀).mp hg) slotMem targetMember
  have updatedAssign := assign.update_l (kp_pair_l (ZF.modelsKP Z)) bij.1.1.1 pair sourceUpdate targetUpdate
  exact ⟨micro, f₁, src, dst, hE, hE', (hE f₁).mpr sourceFn, (hE' g₁).mpr targetFn,
    sourceUpdate, targetUpdate, updatedAssign⟩

/-- 实际目标图行产出目标 Jensen 见证包，并保留目标有界最小性的精确初段条件。

图行先给出同一 `targetValue` 的规范 `Ra_sw_val_d`。展开该最小记录得到
真实五元组，并证明其头分量就是 `targetValue`。若该记录落入目标截口，
且截口对它的全部规范前驱闭合，则既有初段最小定理把目标有界最小式读回
同一规范值；这两个条件没有在本草稿中被假装消除。 -/
theoremₛ js_early_skolem_target_bounded_minimum_pack_of_graph_l
    {B Cw Y P u a i s x D g : M.Domain}
    (sub : M.MemberSubset Cw Y) (trCw : M.TransitiveSet Cw)
    (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) P Y)
    (predecessor_mem : ∀ t w, M.mem w Y → Rd_entry_d t w P → M.mem t Y)
    (graph : Js_early_skolem_graph_d (ZF.modelsKP Z) D B Y P u a i g)
    (entry : Rd_entry_d s x g) :
    ∃ (r : M.Domain) (v : Fin 5 → M.Domain),
      Js_early_skolem_witness_pack_d (ZF.modelsKP Z) B Y u a i s r ∧
      Rt_tuple_d v r ∧ v 0 = x ∧
      Ra_cut_d B (v 1) (v 2) ∧ Ra_swc_d (ZF.modelsKP Z) (v 0) (v 1) (v 2) (v 3) (v 4) u a i s ∧
      (M.mem r Cw →
        (∀ t, M.mem t Y → Rd_entry_d t r P → M.mem t Cw) →
        (js_early_skolem_bounded_minimum_schema.toBinarySchema.denote
          (js_early_skolem_bounded_minimum_env B Cw P u a i) s x ↔
        Ra_sw_val_d (ZF.modelsKP Z) B Y P u a i s x)) := by
  have value : Ra_sw_val_d (ZF.modelsKP Z) B Y P u a i s x :=
    ((graph.2 s x).mp entry).2.2
  obtain_dep ⟨r, _hrY, pack, _least, first⟩ := value
  obtain_dep ⟨v, hv, tag, cut, cert⟩ := pack
  have actualPack : Js_early_skolem_witness_pack_d (ZF.modelsKP Z) B Y u a i s r := ⟨v, hv, tag, cut, cert⟩
  obtain_dep ⟨_t, _ht, _q, _hq, pair⟩ := first
  have tagCopy := tag
  obtain_dep ⟨_tail, head, _tailTag⟩ := tagCopy
  have candidate : v 0 = x := (kpair_injective_l M head pair).1
  refine ⟨r, v, actualPack, tag, candidate, cut, cert, ?_⟩
  intro hrCw initial
  exact js_early_skolem_initial_order_bounded_minimum_read_l Z
    sub trCw order predecessor_mem hrCw
    (Js_early_skolem_witness_pack_d.of_mem_l trCw hrCw actualPack) initial

/-- 实际规范见证支撑上的源微层真值、复制赋值前缀与目标 Jensen 包读回。

`witness` 记录同一有限支撑上的实际源、目标代表。商值 `targetValue` 用于
更新商赋值。逐原测试输入 `t`，规范目标函数另给出该行的实际取值及微层
证书。目标记录属于 `Cw'` 且规范初段闭合时，有界最小式读回该行取值。 -/
theoremₛ js_cover_early_root_existential_bounded_minimum_target_prefix_l
    {ω κ κ' K K' K₀ K₁ X R Y S c d π N T N' T' b b' σ
      ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W
      J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W'
      A B α β γ δ L P c₀ d₀ R₀ S₁ ρ u₀ u₁ sourceValue knownTarget targetValue
      Cw Cw' U U' cu cu' RU SU e E₀ E₁ ν Fₚ r₀ o i s f₀ g₀ g₁ : M.Domain}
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
    (hw : M.IsOmega ω)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω ν Fₚ)
    (instruction : Rd_entry_d r₀ o Fₚ)
    (existsOp : Sop_d (kp_pair_l (ZF.modelsKP Z)) 3 o i s)
    (known : Js_early_skolem_match_d (ZF.modelsKP Z)
      ω κ ℓ X Y A B L P u₀ u₁ q q' π σ sourceValue knownTarget)
    (witness : Js_early_skolem_canonical_witness_support_d (ZF.modelsKP Z)
      ω κ ℓ ℓ' X Y A B L P u₀ u₁ q q' π σ sourceValue targetValue)
    (sourceSlot : witness.sourceSlot = i)
    (formula : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω witness.sourceDefault ν Fₚ s)
    (minimum : js_early_skolem_bounded_minimum_schema.toBinarySchema.denote
      (js_early_skolem_bounded_minimum_env A Cw L u₀ witness.sourceDefault i) s sourceValue)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e U U')
    (src : Smdl_d (kp_pair_l (ZF.modelsKP Z)) cu U RU) (dst : Smdl_d (kp_pair_l (ZF.modelsKP Z)) cu' U' SU)
    (hE : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E₀ ω U) (hE' : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E₁ ω U')
    (hf : M.mem f₀ E₀) (hg : M.mem g₀ E₁)
    (assign : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f₀ g₀)
    (named : ∀ H, M.mem H U ↔ Js_early_skolem_value_d (ZF.modelsKP Z) ω κ ℓ X A L u₀ q H)
    (rows : ∀ H H', Rd_entry_d H H' e ↔ M.mem H U ∧
      Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H H')
    (targetUpdate : Senv_update_d (kp_pair_l (ZF.modelsKP Z)) g₀ i targetValue g₁)
    (sub' : M.MemberSubset Cw' Y) (trCw' : M.TransitiveSet Cw')
    (predecessor_mem' : ∀ t w, M.mem w Y → Rd_entry_d t w P → M.mem t Y) :
    (∃ (w : M.Domain) (v : Fin 5 → M.Domain) (c E f g : M.Domain),
      M.mem w Cw ∧ M.mem sourceValue Cw ∧ M.mem s ν ∧
      Js_early_skolem_witness_pack_d (ZF.modelsKP Z) A Cw u₀ witness.sourceDefault i s w ∧
      Rt_tuple_d v w ∧ v 0 = sourceValue ∧
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) c (v 1) (v 3) ∧
      M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω (v 1) ∧
      M.mem g E ∧
      Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f i sourceValue g ∧
      Ssat_d (kp_pair_l (ZF.modelsKP Z)) (v 1) (v 3) E Fₚ ν s g) ∧
    (∃ f₁,
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) cu U RU ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) cu' U' SU ∧
      M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E₀ ω U ∧ M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E₁ ω U' ∧
      M.mem f₁ E₀ ∧ M.mem g₁ E₁ ∧
      Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f₀ i sourceValue f₁ ∧
      Senv_update_d (kp_pair_l (ZF.modelsKP Z)) g₀ i targetValue g₁ ∧
      Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f₁ g₁) ∧
    (∀ t, M.mem t witness.domain →
      ∃ (rowValue r : M.Domain) (v : Fin 5 → M.Domain),
        Rd_entry_d t rowValue witness.targetFunction ∧
        Js_early_skolem_witness_pack_d (ZF.modelsKP Z) B Y u₁ witness.sourceDefaultImage
          witness.sourceSlotImage t r ∧
        Rt_tuple_d v r ∧ v 0 = rowValue ∧
        (∀ ν' Fₚ',
          Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω witness.sourceDefaultImage ν' Fₚ' t →
          ∃ c' E' f' g', Smdl_d (kp_pair_l (ZF.modelsKP Z)) c' (v 1) (v 3) ∧
            M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E' ω (v 1) ∧ M.mem g' E' ∧
            Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f' witness.sourceSlotImage rowValue g' ∧
            Ssat_d (kp_pair_l (ZF.modelsKP Z)) (v 1) (v 3) E' Fₚ' ν' t g') ∧
        (M.mem r Cw' →
          (∀ t', M.mem t' Y → Rd_entry_d t' r P → M.mem t' Cw') →
          (js_early_skolem_bounded_minimum_schema.toBinarySchema.denote
            (js_early_skolem_bounded_minimum_env B Cw' P u₁
              witness.sourceDefaultImage witness.sourceSlotImage) t rowValue ↔
          Ra_sw_val_d (ZF.modelsKP Z) B Y P u₁ witness.sourceDefaultImage
            witness.sourceSlotImage t rowValue))) := by
  have sourceValueName : Js_early_skolem_value_d (ZF.modelsKP Z) ω κ ℓ X A L u₀ q sourceValue :=
    ⟨witness.length, witness.lengthMem, witness.domain, witness.support,
      witness.sourceFunction, witness.sourceDefault, witness.sourceDefaultMem,
      witness.sourceSlot, witness.sourceSlotMem, witness.supportFn,
      witness.finiteSpace, witness.sourceGraph, witness.sourceRep⟩
  have sourceMember := (named sourceValue).mpr sourceValueName
  obtain_dep ⟨_targetEq, matched⟩ :=
    js_early_skolem_target_value_of_canonical_witness_support_l Z
      source target mx my root crit owner owner' mn mn' map κfixed low agree agree'
      length fF family family' system limit system' limit'
      oa hx ob hy og hl od hp sx sy skolem projectum lt uu known witness
  have matchedPair := (rows sourceValue targetValue).mpr ⟨sourceMember, matched⟩
  have targetMember := bij.1.1.output_mem_of_pairMember matchedPair
  obtain_dep ⟨micro, updated⟩ :=
    js_early_skolem_bounded_minimum_copy_assignment_prefix_l Z
      hw program instruction existsOp formula minimum
      bij src dst hE hE' hf hg assign sourceMember matchedPair targetMember targetUpdate
  have targetOrder : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) P Y :=
    (ra_order_coherence_l (ZF.models_kpi_l Z) od hp).2.1
  refine ⟨micro, updated, ?_⟩
  intro t ht
  obtain_dep ⟨rowValue, _, targetEntry⟩ := witness.targetGraph.1.2.1 t ht
  obtain_dep ⟨r, v, targetPack, tag, candidate, targetCut, targetCert, readback⟩ :=
    js_early_skolem_target_bounded_minimum_pack_of_graph_l Z
      sub' trCw' targetOrder predecessor_mem' witness.targetGraph targetEntry
  obtain_dep ⟨hi, _⟩ := (program.2.2 r₀ o instruction).refs_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) existsOp
  have fixed : Rd_entry_d i i π :=
    root.natural_l Z hw source.transitive target.transitive mx my source.omega_mem i hi
  have slotEdge : Rd_entry_d i witness.sourceSlotImage π := sourceSlot ▸ witness.slotImage
  have actualSlot : witness.sourceSlotImage = i :=
    root.1.1.1.2 i witness.sourceSlotImage i slotEdge fixed
  have targetSlotMem : M.mem witness.sourceSlotImage ω := actualSlot.symm ▸ hi
  have targetMicro ν' Fₚ'
      (form : Sformula_d (kp_pair_l (ZF.modelsKP Z)) ω witness.sourceDefaultImage ν' Fₚ' t) :=
    js_early_skolem_matrix_pack_slot_trace_l Z v hw targetSlotMem form targetCut targetCert candidate
  exact ⟨rowValue, r, v, targetEntry, targetPack, tag, candidate, targetMicro, readback⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
