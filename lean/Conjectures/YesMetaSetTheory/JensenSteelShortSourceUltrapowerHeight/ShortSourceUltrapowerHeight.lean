import YesMetaZFC.SetTheory.LargeCardinal.Extender.ValueApply
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.SetTheory.Card.OrdinalImage
import Conjectures.YesMetaSetTheory.JensenSteelJensenUltrapowerLowHeight.PredicateHeightCardinal

/-! # 短源实际超幂的序数部分高度

Claim 5.12 的短源一支。有限支撑与源函数组成同一个实际子集，原商及坍塌图
给出它到目标序数部分的满射。支撑与函数值的唯一性使该对应成为函数，ZF 的
序数值域计数随后排除目标序数部分达到背景基数。

短 Jensen 层的大小使用现有的 `ja_cardinal_bound_by_height_l`：在已有精确
短高度 `Ra_height_d δ X` 且 `δ < Ω` 时，不需要额外使用可接受性。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_short_ordinal_rep_value_d / js_short_ordinal_rep_value_m
    (q e δ u y) in M :=
  ⟪y ∈ δ ∧ ∃ a f, kpair0_sat_l(u, a, f) ∧ Ep_value_d(q, e, a, f, y)⟫

/-- 同一个有限支撑与源函数池实际满射到目标的序数部分，故该序数部分不超过
    控制支撑与源载体的环境基数。 -/
theoremₛ js_short_ultrapower_ordinal_part_size_l
    {ω μ L X R F J O B A p maps rel q C W e Y δ χ : M.Domain}
    (hw : M.IsOmega ω) (family : Em_source_d ω μ L X F)
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X R F J O B A p maps rel)
    (limit : Di_limit_d A p maps rel q C W)
    (bijection : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y)
    (ordinalPart : ∀ x, M.mem x δ ↔ M.mem x Y ∧ M.IsOrdinal x)
    (infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω χ)
    (supports : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) L χ)
    (source : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) X χ) :
    M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) δ χ := by
  obtain ⟨S, finite⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z hw L
  have smallSupports := ZF.fseq_bound_l (kp_pair_l (ZF.modelsKP Z)) Z hw infinite supports finite
  obtainₛ P, product := ⟪S × X⟫ using (kp_pair_l (ZF.modelsKP Z))
  have smallProduct := ZF.infinite_product_l (kp_pair_l (ZF.modelsKP Z)) Z hw infinite smallSupports source product
  obtainₛ Q, read := ⟪u ∈ P | ∃ y ∈ δ, Js_short_ordinal_rep_value_d(q, e, δ, u, y)⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ h, fn, graph := ⟪u ∈ Q ↦ y ∈ δ | Js_short_ordinal_rep_value_d(q, e, δ, u, y)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro u hu
    obtain ⟨_, y, _, value⟩ := (read u).mp hu
    exact ⟨y, value⟩
  case unique =>
    intro u _ y z hy hz
    obtain ⟨_, a₁, f₁, left, hy⟩ := hy
    obtain ⟨_, a₂, f₂, right, hz⟩ := hz
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M left right
    exact Ep_value_d.unique_l Z family system limit (fn0_of_function_l (ZF.modelsKP Z) bijection.1.1) hy hz
  case bound => exact fun _ _ _ value => value.1
  have onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) h Q δ := by
    intro y hy
    have yY := ((ordinalPart y).mp hy).1
    obtain ⟨E, hE, Ey⟩ := bijection.2 y yY
    obtain ⟨n, a, D, f, hn, _, ha, _, hf, _, repr⟩ :=
      ep_repr_surjective_l Z family system limit hE
    obtain ⟨u, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total a f
    have inProduct := (product u).mpr
      ⟨a, (finite a).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) ha⟩, f, hf, pair⟩
    have value : Js_short_ordinal_rep_value_d q e δ u y := ⟨hy, a, f, pair, E, repr, Ey⟩
    have inDomain := (read u).mpr ⟨inProduct, y, hy, value⟩
    exact ⟨u, inDomain, (graph u y).mpr ⟨inDomain, value⟩⟩
  obtainₛ g, inclusion := ⟪Q ↪ P⟫ using (kp_pair_l (ZF.modelsKP Z)) via (fun u hu => ((read u).mp hu).1)
  obtain ⟨t, injection⟩ := smallProduct
  exact ZF.ordinal_image_bound_l (kp_pair_l (ZF.modelsKP Z)) Z infinite.1.1
    (ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) inclusion injection) fn onto

/-- 支撑与源载体有共同环境基数界时，实际坍塌超幂的序数部分严格低于背景。 -/
theoremₛ js_short_source_ultrapower_height_l
    {ω μ L X R F c d Y S j Ω χ : M.Domain}
    (hw : M.IsOmega ω) (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d j) (family : Em_source_d ω μ L X F)
    (card : M.IsCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (χΩ : M.mem χ Ω)
    (infinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω χ)
    (supports : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) L χ)
    (source : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) X χ) :
    ∃ height, M.IsOrdinal height ∧ M.mem height Ω ∧
      ∀ a, M.mem a height ↔ M.mem a Y ∧ M.IsOrdinal a := by
  obtain ⟨height, ord, read⟩ := KP.ordinal_part_l (ZF.modelsKP Z) (actual.transitive_l Z targetCode.1)
  obtain ⟨X', R', Y', S', _, _, _, _, _, _, _, _, _, _, _, _, _,
    codeX, codeY, system, limit, _, _, bijection, _, _, _, _, _⟩ := actual
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) codeX.1 sourceCode.1
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) codeY.1 targetCode.1
  have small := js_short_ultrapower_ordinal_part_size_l Z hw family system limit bijection
    read infinite supports source
  refine ⟨height, ord, ?_, read⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ord card.1 with eq | lt | gt
  · exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z card χΩ (eq ▸ small)).elim
  · exact lt
  · obtainₛ k, restrict := ⟪Ω ↪ height⟫ using (kp_pair_l (ZF.modelsKP Z)) via (ord.transitive Ω gt)
    obtain ⟨t, graph⟩ := small
    exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z card χΩ
      (ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) restrict graph)).elim

/-- 精确短高度与序数支撑给出整个短 Jensen 层和支撑的共同环境基数界。 -/
theoremₛ js_short_jensen_source_cardinal_l
    {ω Ω A a X δ supportOrdinal L : M.Domain}
    (hw : M.IsOmega ω) (background : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω Ω)
    (oa : M.IsOrdinal a) (level : Ja_value_d A a X)
    (height : Ra_height_d δ X) (δΩ : M.mem δ Ω)
    (supportOrdinalΩ : M.mem supportOrdinal Ω)
    (supports : M.MemberSubset L supportOrdinal) :
    ∃ χ, M.mem χ Ω ∧ M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω χ ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) X χ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) L χ := by
  obtain ⟨χ, χΩ, infinite, heightBound, supportBound⟩ :=
    ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z background.1.1 background.2 δΩ supportOrdinalΩ
  obtainₛ g, inclusion := ⟪L ↪ supportOrdinal⟫ using (kp_pair_l (ZF.modelsKP Z)) via supports
  obtain ⟨k, supportInjection⟩ := supportBound
  have supportSize := ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) inclusion supportInjection
  have sourceSize := ja_cardinal_bound_by_height_l Z hw oa level height infinite heightBound
  exact ⟨χ, χΩ, infinite, sourceSize, supportSize⟩

/-- Claim 5.12 的短 Jensen 源一支：由现有环境大小定理取得统一 `χ`，再把
    同一实际超幂的序数部分严格压回 `Ω` 以下。 -/
theoremₛ js_short_jensen_source_ultrapower_height_l
    {ω μ L X R F c d Y S j Ω A a δ supportOrdinal : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal a) (level : Ja_value_d A a X)
    (height : Ra_height_d δ X) (δΩ : M.mem δ Ω)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d j) (family : Em_source_d ω μ L X F)
    (background : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω Ω)
    (supportOrdinalΩ : M.mem supportOrdinal Ω)
    (supports : M.MemberSubset L supportOrdinal) :
    ∃ height, M.IsOrdinal height ∧ M.mem height Ω ∧
      ∀ a, M.mem a height ↔ M.mem a Y ∧ M.IsOrdinal a := by
  obtain ⟨χ, χΩ, infinite, sourceSize, supportSize⟩ :=
    js_short_jensen_source_cardinal_l Z hw background oa level height δΩ
      supportOrdinalΩ supports
  exact js_short_source_ultrapower_height_l Z hw sourceCode targetCode actual family
    background.1 χΩ infinite supportSize sourceSize

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
