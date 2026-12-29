import Conjectures.YesMetaSetTheory.JensenSteelShortSourceUltrapowerHeight.CoverEarlyRootFirstJensenNameMatch
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootBoundedCanonicalChoice.CoverEarlyRootCanonicalRepresentativeRows

/-! # Claim 5.23：指定存在见证的规范代表

源商值与指定目标规范见证共用实际有限支撑。先构造源图的规范根复制，
再由目标侧规范选值的唯一性证明该复制等于目标见证已有的规范图。于是
原复制代表关系传递给给定目标代表，既有规范行消费者即可确定同一目标值。
最后的指令消费者只处理指定的规范见证，不把任意存在见证当作规范见证。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 指定规范存在见证的实际共同有限支撑。

`targetGraph` 是规范 Skolem 图，因此 `targetValue` 不是任意满足存在矩阵的
见证。证书不包含根复制关系、目标类相等或已经匹配的名字对；这些都由
后续定理从源图的实际根复制和规范选值唯一性推出。 -/
structure Js_early_skolem_canonical_witness_support_d
    (k : M.Models KP)
    (ω κ ℓ ℓ' X Y A B L P u₀ u₁ q q' π σ sourceValue targetValue : M.Domain) where
  length : M.Domain
  support : M.Domain
  targetSupport : M.Domain
  domain : M.Domain
  sourceDefault : M.Domain
  sourceDefaultImage : M.Domain
  sourceSlot : M.Domain
  sourceSlotImage : M.Domain
  sourceFunction : M.Domain
  targetFunction : M.Domain
  lengthMem : M.mem length ω
  supportFn : Fn0_d length ℓ support
  targetSupportFn : Fn0_d length ℓ' targetSupport
  finiteSpace : Ep_space_d κ length domain
  sourceDefaultMem : M.mem sourceDefault X
  sourceSlotMem : M.mem sourceSlot X
  sourceGraph : Js_early_skolem_graph_d k domain A X L u₀ sourceDefault sourceSlot sourceFunction
  sourceRep : Ep_repr_d q support sourceFunction sourceValue
  supportImage : Rd_entry_d support targetSupport σ
  defaultImage : Rd_entry_d sourceDefault sourceDefaultImage π
  slotImage : Rd_entry_d sourceSlot sourceSlotImage π
  targetGraph : Js_early_skolem_graph_d k domain B Y P u₁ sourceDefaultImage sourceSlotImage targetFunction
  targetRep : Ep_repr_d q' targetSupport targetFunction targetValue

private theoremₛ js_early_skolem_canonical_graph_ext_l
    {D B Y P u₁ a' i' copied given : M.Domain}
    (copiedGraph : Js_early_skolem_graph_d (ZF.modelsKP Z) D B Y P u₁ a' i' copied)
    (givenGraph : Js_early_skolem_graph_d (ZF.modelsKP Z) D B Y P u₁ a' i' given)
    (order : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) P Y) : copied = given := by
  apply copiedGraph.1.ext_l Z.1 givenGraph.1
  intro input inputMem
  obtain_dep ⟨copiedValue, _, copiedEntry⟩ := copiedGraph.1.2.1 input inputMem
  obtain_dep ⟨givenValue, _, givenEntry⟩ := givenGraph.1.2.1 input inputMem
  have copiedCanonical := ((copiedGraph.2 input copiedValue).mp copiedEntry).2.2
  have givenCanonical := ((givenGraph.2 input givenValue).mp givenEntry).2.2
  have same : givenValue = copiedValue := givenCanonical.unique_l copiedCanonical order
  exact ⟨copiedValue, copiedEntry, same ▸ givenEntry⟩

/-- 实际共同有限支撑把源商值与指定目标规范见证送入规范行消费者。

先由源图构造真实根复制 `copied`。它与给定目标规范图在同一有限支撑上
读取同一规范选值，故两图相等；根复制关系因此传递给给定目标图。最后
调用既有规范行定理，得到源商值与指定目标商值的匹配，而不要求预先给出
该匹配或目标类相等。 -/
theoremₛ js_early_skolem_match_of_canonical_witness_support_l
    {ω κ κ' K K' K₀ K₁ X R Y S c d π N T N' T' b b' σ
      ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W
      J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W'
      A B α β γ δ L P c₀ d₀ R₀ S₁ ρ u₀ u₁ sourceValue targetValue : M.Domain}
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
      ω κ ℓ ℓ' X Y A B L P u₀ u₁ q q' π σ sourceValue targetValue) :
    Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ sourceValue targetValue := by
  have sourceFunctionMem := (witness.sourceRep.source_l Z family system limit).1
  obtain_dep ⟨copied, _, copiedGraph, copiedRoot, _⟩ :=
    js_early_skolem_internal_jensen_graph_copy_l Z
      source target mx my root crit oa hx ob hy og hl od hp sx sy skolem uu
      witness.defaultImage witness.slotImage witness.lengthMem witness.finiteSpace
      sourceFunctionMem witness.sourceGraph
  have targetOrder : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) P Y :=
    (ra_order_coherence_l (ZF.models_kpi_l Z) od hp).2.1
  have sameGraph := js_early_skolem_canonical_graph_ext_l Z
    copiedGraph witness.targetGraph targetOrder
  have givenRoot : Js_early_root_rep_d π witness.domain Y witness.sourceFunction witness.targetFunction := by
    simpa only [sameGraph] using copiedRoot
  exact js_early_skolem_match_of_canonical_rows_l Z
    source target mx my root crit owner owner' mn mn' map κfixed low agree agree'
    length fF family family' system limit system' limit'
    oa hx og hl sx projectum lt uu
    witness.lengthMem witness.supportFn witness.finiteSpace
    witness.sourceDefaultMem witness.sourceSlotMem witness.sourceGraph witness.sourceRep
    witness.supportImage witness.defaultImage witness.slotImage
    copiedGraph copiedRoot witness.targetGraph givenRoot witness.targetRep

/-- 第一份规范匹配的目标值就是指定规范存在见证的目标值。

新得到的匹配与第一份匹配在同一对实际极限上，因此既有跨支撑原子消费者
把目标侧的等号反映回源侧恒等，给出 `knownTarget = targetValue`。 -/
theoremₛ js_early_skolem_target_value_of_canonical_witness_support_l
    {ω κ κ' K K' K₀ K₁ X R Y S c d π N T N' T' b b' σ
      ℓ ℓ' F F' J O Z₀ A₀ p₀ T₀ S₀ q C W
      J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W'
      A B α β γ δ L P c₀ d₀ R₀ S₁ ρ u₀ u₁ sourceValue knownTarget targetValue : M.Domain}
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
    (known : Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ sourceValue knownTarget)
    (witness : Js_early_skolem_canonical_witness_support_d (ZF.modelsKP Z)
      ω κ ℓ ℓ' X Y A B L P u₀ u₁ q q' π σ sourceValue targetValue) :
    knownTarget = targetValue ∧
      Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ sourceValue targetValue := by
  have matched := js_early_skolem_match_of_canonical_witness_support_l Z
    source target mx my root crit owner owner' mn mn' map κfixed low agree agree'
    length fF family family' system limit system' limit'
    oa hx ob hy og hl od hp sx sy skolem projectum lt uu witness
  have atoms := js_early_skolem_match_atoms_l Z
    source target mx my root crit owner owner' mn mn' map κfixed low agree agree'
    length fF family family' system limit system' limit'
    oa hx og hl sx projectum lt uu known matched
  exact ⟨atoms.1.mp rfl, matched⟩

/-- 指定存在指令的规范见证消费者。

与从目标真值任意选取存在见证的使用方式不同，这里固定已经给出规范图与
商代表的 `targetValue`，并读取它更新的目标赋值及矩阵真值。双射、赋值更新
和两侧真值转移沿用既有内部模型引理。 -/
theoremₛ js_cover_early_root_existential_canonical_witness_l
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
    (known : Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ sourceValue knownTarget)
    (witness : Js_early_skolem_canonical_witness_support_d (ZF.modelsKP Z)
      ω κ ℓ ℓ' X Y A B L P u₀ u₁ q q' π σ sourceValue targetValue)
    (src : Smdl_d (kp_pair_l (ZF.modelsKP Z)) cu U RU) (dst : Smdl_d (kp_pair_l (ZF.modelsKP Z)) cu' U' SU)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e U U') (transfer : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cu cu' U U' e)
    (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω ν Fₚ) (instruction : Rd_entry_d r₀ o Fₚ)
    (existsOp : Sop_d (kp_pair_l (ZF.modelsKP Z)) 3 o i s)
    (hE : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E₀ ω U) (hE' : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E₁ ω U')
    (hf : M.mem f₀ E₀) (hg : M.mem g₀ E₁) (assign : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f₀ g₀)
    (sourceMember : M.mem sourceValue U) (targetMember : M.mem targetValue U')
    (sourcePair : Rd_entry_d sourceValue targetValue e)
    (targetUpdate : Senv_update_d (kp_pair_l (ZF.modelsKP Z)) g₀ i targetValue g₁)
    (targetTrace : Ssat_d (kp_pair_l (ZF.modelsKP Z)) U' SU E₁ Fₚ ν s g₁) :
    knownTarget = targetValue ∧
      ∃ f₁,
        Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ sourceValue targetValue ∧
        Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f₀ i sourceValue f₁ ∧
        Senv_update_d (kp_pair_l (ZF.modelsKP Z)) g₀ i targetValue g₁ ∧
        Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f₁ g₁ ∧
        Ssat_d (kp_pair_l (ZF.modelsKP Z)) U RU E₀ Fₚ ν s f₁ ∧ Ssat_d (kp_pair_l (ZF.modelsKP Z)) U' SU E₁ Fₚ ν s g₁ := by
  obtain_dep ⟨targetEq, matched⟩ :=
    js_early_skolem_target_value_of_canonical_witness_support_l Z
      source target mx my root crit owner owner' mn mn' map κfixed low agree agree'
      length fF family family' system limit system' limit'
      oa hx ob hy og hl od hp sx sy skolem projectum lt uu known witness
  obtain_dep ⟨slotMem, matrixRef⟩ := (program.2.2 r₀ o instruction).refs_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) existsOp
  have instructionMem := (program.2.1.2.2 r₀).mpr ⟨o, instruction⟩
  have matrixMem := program.2.1.1.transitive r₀ instructionMem s matrixRef
  obtain_dep ⟨f₁, sourceUpdate, sourceFn⟩ :=
    senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ((hE f₀).mp hf) slotMem sourceMember
  have targetFn := targetUpdate.function_l (kp_pair_l (ZF.modelsKP Z)) ((hE' g₀).mp hg) slotMem targetMember
  have updatedAssign := assign.update_l (kp_pair_l (ZF.modelsKP Z)) bij.1.1.1 sourcePair sourceUpdate targetUpdate
  have sourceTrace := (transfer.ssat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 src dst program matrixMem hE hE'
    ((hE f₁).mpr sourceFn) ((hE' g₁).mpr targetFn) updatedAssign).mpr targetTrace
  exact ⟨targetEq, f₁, matched, sourceUpdate, targetUpdate, updatedAssign, sourceTrace, targetTrace⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
