import Conjectures.YesMetaSetTheory.JensenSteelBadTreeQueryCoordinateGraph.CoveringPrototypeOrdinalBound
import Conjectures.YesMetaSetTheory.JensenSteelCoveringDegreeBound.CoveringPrototypeDegree
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorStability.PhalanxSuccessorFullHeight

/-! # 实际反射原型行的正度序数高度表

本文件只处理实际正度操作分支。行证书保存原 `Pβ` 模型行、反射 `Rβ`
模型行、两侧 `Smem` 码、同一最大许可度数、度数代表、实际直极限、坍塌
图和双射。高度不在这份操作证书中预先给出：先由实际度数的代表数界排除
背景基数属于目标载体，再对该实际载体作序数部分分离。

随后以真实反射模型表的函数性唯一化高度，并在背景模型内对实际 `Rβ`
表作有界替换。`definition_513_height_l` 是定义 5.13 的直接消费者：它为
每个实际反射模型行读回同一原模型行、同一反射模型行和精确序数高度。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 一个实际正度反射操作。源是严格低于背景的 Jensen 层；目标是同一
    度数代表的实际直极限经坍塌和双射读出的模型。证书不包含目标高度。 -/
structure Js_cover_reflected_positive_operation_d
    (ω P Q Ω β p d X R Y S κ ℓ F degree projecta projectum lam
      A N ix maps rel q C W e a sourceHeight : M.Domain) : Prop where
  source_row : Rd_entry_d β p P
  target_row : Rd_entry_d β d Q
  source_code : Smem_d (kp_pair_l (ZF.modelsKP Z)) p X R
  target_code : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S
  source_index : M.IsOrdinal a
  source_layer : Ja_value_d A a X
  source_height : Ra_height_d sourceHeight X
  source_short : M.mem sourceHeight Ω
  length_short : M.mem ℓ Ω
  degree_data : Js_cover_largest_degree_d ω projecta projectum lam degree
  positive_degree : ∃ x, M.mem x degree
  representatives : Js_degree_representatives_d (ZF.modelsKP Z) ω κ ℓ F X degree N
  limit : Di_limit_d N ix maps rel q C W
  collapse : Wc_graph_d C W e
  bijection : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y

/-- 每个实际反射模型行都配有一份上述正度操作证书。这里没有目标高度行，
    也没有把正度操作替换成普通 `It_ultra_d`。 -/
structure Js_cover_reflected_positive_operations_d
    (ω P Q Ω : M.Domain) : Prop where
  operation : ∀ β d, Rd_entry_d β d Q →
    ∃ p X R Y S κ ℓ F degree projecta projectum lam A N ix maps rel q C W e a sourceHeight,
      Js_cover_reflected_positive_operation_d Z ω P Q Ω β p d X R Y S κ ℓ F degree
        projecta projectum lam A N ix maps rel q C W e a sourceHeight

/-- 实际反射模型行的序数高度。模型码和载体来自真实 `Q` 行；高度由该
    载体的序数部分唯一确定，且至多为背景。 -/
set_predicate Js_cover_reflected_height_row_d / js_cover_reflected_height_row_m
    (ω Q Ω β δ) in M using Z, Z.1, (ZF.modelsKP Z), (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪∃ d Y S, rd_entry0_sat_l(β, d, Q) ∧ Smem_d(d, Y, S) ∧
      KP.ord0_sat_l(δ) ∧ Ra_height_d(δ, Y) ∧
      (js_cover_ordinal_eq(δ, Ω) ∨ δ ∈ Ω) ∧ Ω ∉ Y⟫

/-- 同一实际反射模型行的高度唯一。先由模型表的函数性统一模型码，再由
    `Smem` 码唯一性统一载体，最后用精确高度分离序数。 -/
theoremₛ Js_cover_reflected_height_row_d.unique_l
    {ω Q Ω β δ ε : M.Domain}
    (models : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q)
    (left : Js_cover_reflected_height_row_d Z ω Q Ω β δ)
    (right : Js_cover_reflected_height_row_d Z ω Q Ω β ε) : δ = ε := by
  obtain ⟨d, Y, S, targetRow, code, oδ, height, bound, excluded⟩ := left
  obtain ⟨d', Y', S', targetRow', code', oε, height', bound', excluded'⟩ := right
  have modelEq := models.2 β d d' targetRow targetRow'
  subst d'
  obtain ⟨carrierEq, relationEq⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) code.1 code'.1
  subst Y'
  subst S'
  exact Z.1.eq_of_same_members δ ε fun x => (height x).trans (height' x).symm

/-- 正度实际操作给出目标高度。代表数界排除 `Ω ∈ Y`；目标传递性来自
    实际坍塌图和双射，序数部分分离给出精确高度。若高度严格大于 `Ω`，
    则 `Ω ∈ Y`，与刚取得的排除条件矛盾。 -/
theoremₛ Js_cover_reflected_positive_operation_d.height_l
    {ω P Q Ω β p d X R Y S κ ℓ F degree projecta projectum lam
      A N ix maps rel q C W e a sourceHeight : M.Domain}
    (op : Js_cover_reflected_positive_operation_d Z ω P Q Ω β p d X R Y S κ ℓ F degree
      projecta projectum lam A N ix maps rel q C W e a sourceHeight)
    (hw : M.IsOmega ω) (background : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω Ω) :
    ∃ δ, M.IsOrdinal δ ∧ (δ = Ω ∨ M.mem δ Ω) ∧
      Ra_height_d δ Y ∧ ¬ M.mem Ω Y := by
  have noΩ := js_phalanx_small_source_successor_l Z hw background
    op.source_index op.source_layer op.source_height op.source_short op.length_short
    op.representatives op.limit op.collapse op.bijection
  have transY : M.TransitiveSet Y := by
    intro x hx y hy
    obtain_dep ⟨D, _, Dx⟩ := op.bijection.2 x hx
    obtain_dep ⟨v, _, _, vy⟩ := ((op.collapse.2 D x Dx).2.2 y).mp hy
    exact op.bijection.1.1.output_mem_of_pairMember vy
  obtain ⟨δ, oδ, height⟩ := KP.ordinal_part_l (ZF.modelsKP Z) transY
  refine ⟨δ, oδ, ?_, height, noΩ⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oδ background.1.1 with eq | lt | gt
  · exact Or.inl eq
  · exact Or.inr lt
  · exact (noΩ ((height Ω).mp gt).1).elim

/-- 把上述高度见证装入实际反射模型行谓词。 -/
theoremₛ Js_cover_reflected_positive_operation_d.height_row_exists_l
    {ω P Q Ω β p d X R Y S κ ℓ F degree projecta projectum lam
      A N ix maps rel q C W e a sourceHeight : M.Domain}
    (op : Js_cover_reflected_positive_operation_d Z ω P Q Ω β p d X R Y S κ ℓ F degree
      projecta projectum lam A N ix maps rel q C W e a sourceHeight)
    (hw : M.IsOmega ω) (background : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω Ω) :
    ∃ δ, Js_cover_reflected_height_row_d Z ω Q Ω β δ := by
  obtain ⟨δ, oδ, bound, height, noΩ⟩ := op.height_l Z hw background
  exact ⟨δ, d, Y, S, op.target_row, op.target_code, oδ, height, bound, noΩ⟩

/-- 正度反射高度表。`operations` 字段保证每个高度行都有实际正度操作证书，
    因而表不能由任意指定高度组装而成。 -/
structure Js_cover_reflected_positive_height_table_d
    (ω α P Q Ω H : M.Domain) : Prop where
  graph : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) H
  domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α H
  rows : ∀ β δ, Rd_entry_d β δ H ↔ M.mem β α ∧
    Js_cover_reflected_height_row_d Z ω Q Ω β δ
  operations : Js_cover_reflected_positive_operations_d Z ω P Q Ω

/-- 对实际反射模型表作有界替换。总性逐步调用实际正度操作的高度定理；
    唯一性只使用真实模型码和 `Smem` 码，不选择另一套高度。 -/
theoremₛ Js_cover_reflected_positive_operations_d.height_table_l
    {ω α P Q Ω : M.Domain}
    (operations : Js_cover_reflected_positive_operations_d Z ω P Q Ω)
    (models : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q) (modelDomain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α Q)
    (hw : M.IsOmega ω) (background : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω Ω) :
    ∃ H, Js_cover_reflected_positive_height_table_d Z ω α P Q Ω H := by
  obtainₛ _range, _values, H, graph, rows :=
    ⟪β ∈ α ↦ δ | Js_cover_reflected_height_row_d(ω, Q, Ω, β, δ)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro β βα
    obtain ⟨d, targetRow⟩ := (modelDomain β).mp βα
    obtain ⟨p, X, R, Y, S, κ, ℓ, F, degree, projecta, projectum, lam,
      A, N, ix, maps, rel, q, C, W, e, a, sourceHeight, op⟩ :=
      operations.operation β d targetRow
    exact op.height_row_exists_l Z hw background
  case unique =>
    intro β _ δ ε left right
    exact Js_cover_reflected_height_row_d.unique_l Z models left right
  exact ⟨H, graph.1, graph.2.1, rows, operations⟩

/-- 定义 5.13 的直接消费者。每个实际 `Rβ` 行都读回同一原 `Pβ` 行、
    同一反射模型码、两侧 `Smem` 码、实际正度操作和至多 `Ω` 的精确高度。
    这正是稳定性证明中 `o(Rβ) ≤ Ω` 所需的逐行对象级事实。 -/
theoremₛ Js_cover_reflected_positive_height_table_d.definition_513_height_l
    {ω α P Q Ω H β : M.Domain}
    (table : Js_cover_reflected_positive_height_table_d Z ω α P Q Ω H)
    (βα : M.mem β α) :
    ∃ p d δ X R Y S κ ℓ F degree projecta projectum lam A N ix maps rel q C W e a sourceHeight,
      Rd_entry_d β p P ∧ Rd_entry_d β d Q ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) p X R ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
      Js_cover_reflected_positive_operation_d Z ω P Q Ω β p d X R Y S κ ℓ F degree
        projecta projectum lam A N ix maps rel q C W e a sourceHeight ∧
      M.IsOrdinal δ ∧ (δ = Ω ∨ M.mem δ Ω) ∧ Ra_height_d δ Y ∧ ¬ M.mem Ω Y := by
  obtain ⟨δ, heightRow⟩ := (table.domain β).mp βα
  obtain ⟨_, d, Y, S, targetRow, code, oδ, height, bound, excluded⟩ :=
    (table.rows β δ).mp heightRow
  obtain ⟨p, X, R, Y₀, S₀, κ, ℓ, F, degree, projecta, projectum, lam,
    A, N, ix, maps, rel, q, C, W, e, a, sourceHeight, op⟩ :=
    table.operations.operation β d targetRow
  obtain ⟨carrierEq, relationEq⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) code.1 op.target_code.1
  subst Y₀
  subst S₀
  exact ⟨p, d, δ, X, R, Y, S, κ, ℓ, F, degree, projecta, projectum, lam,
    A, N, ix, maps, rel, q, C, W, e, a, sourceHeight, op.source_row, op.target_row,
    op.source_code, op.target_code, op, oδ, bound, height, excluded⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
