import Conjectures.YesMetaSetTheory.JensenSteelCoveringPrototypeAndDegree.CoveringPrototypeProjectum
import Conjectures.YesMetaSetTheory.JensenSteelShortSourceUltrapowerHeight.ShortSourceUltrapowerHeight
import YesMetaZFC.SetTheory.CumulativeComparison

/-! # 原型模型表的内部序数高度

`Pβ` 的每一行都在实际原型模型表中读取。真截点行恢复为一个谓词 Jensen
层，终端行恢复为原模型。原模型表的背景排除条件 `Ω ∉ X` 因此传递给
每一行，并由该行的精确序数高度给出 `δ = Ω ∨ δ < Ω`。

随后在背景模型内对实际 `P` 表作有界替换，取得内部序数高度表。最后使用
Jensen 层的秩包含定理比较 `Vδ` 与固定的 `VΩ`；这里严格区分序数高度、
`VΩ` 中的子集包含，以及严格低高度时的成员关系。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate_rule js_cover_ordinal_eq := Formula.satisfies_extensionalEq_iff_eq
set_predicate_rule js_cover_ordinal_mul := Formula.satisfies_isOrdinalMultiplication_iff

/-- 原型模型表的一行及其实际载体、Jensen 指标和精确序数高度。 -/
set_predicate Js_cover_prototype_ordinal_row_d / js_cover_prototype_ordinal_row_m
    (ω P Ω β δ) in M using Z, Z.1, (ZF.modelsKP Z), (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪∃ p Y S A a, rd_entry0_sat_l(β, p, P) ∧ Smem_d(p, Y, S) ∧
      KP.ord0_sat_l(a) ∧ Ja_value_d(A, a, Y) ∧
      js_cover_ordinal_mul(δ, ω, a) ∧
      KP.ord0_sat_l(δ) ∧ Ra_height_d(δ, Y) ∧
      (js_cover_ordinal_eq(δ, Ω) ∨ δ ∈ Ω) ∧ Ω ∉ Y⟫

/-- 同一原型模型行的序数高度唯一；模型码与载体也由实际表唯一恢复。 -/
theoremₛ Js_cover_prototype_ordinal_row_d.unique_l
    {ω α B A Heights L J P Ω β δ ε : M.Domain}
    (tables : Js_cover_prototype_tables_d Z ω α B A Heights L J P)
    (left : Js_cover_prototype_ordinal_row_d Z ω P Ω β δ)
    (right : Js_cover_prototype_ordinal_row_d Z ω P Ω β ε) : δ = ε := by
  obtain ⟨p, Y, S, A, a, modelRow, code, oa, level, mul, oδ, height, bound, excluded⟩ := left
  obtain ⟨q, Y', S', B, b, modelRow', code', ob, level', mul', oε, height', bound', excluded'⟩ := right
  have modelEq := tables.model_graph.2 β p q modelRow modelRow'
  subst q
  obtain ⟨carrierEq, relationEq⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) code.1 code'.1
  subst Y'
  subst S'
  exact Z.1.eq_of_same_members δ ε fun x => (height x).trans (height' x).symm

/-- 从实际 `Pβ` 行恢复带类型的高度行。原 `Q` 表的背景排除条件经
    `B` 表传给原型源；真初段与终端行分别使用 `J_j` 和原 `J_h` 的精确高度。 -/
theoremₛ Js_cover_prototype_tables_d.ordinal_row_exists_l
    {ω α s t C E N Q H A B Heights L J P Ω β p : M.Domain}
    (tables : Js_cover_prototype_tables_d Z ω α B A Heights L J P)
    (cuts : Js_cover_cut_tables_d Z α s t C E N Q H A B)
    (data : Js_cover_prototype_data_d Z ω B Heights L)
    (hw : M.IsOmega ω) (oΩ : M.IsOrdinal Ω)
    (sourceExcludes : ∀ i c X R, Rd_entry_d i c Q → Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → ¬ M.mem Ω X)
    (row : Rd_entry_d β p P) :
    ∃ δ, Js_cover_prototype_ordinal_row_d Z ω P Ω β δ := by
  obtain ⟨_, j, c, h, indexRow, sourceRow, heightRow, read⟩ := (tables.model β p).mp row
  obtain ⟨A, h₀, X, R, oh, oldHeightRow, sourceCode, sourceLevel⟩ := data.source β c sourceRow
  have heightEq := data.heights.2 c h h₀ heightRow oldHeightRow
  subst h₀
  obtain ⟨i, crossingRow, originalRow⟩ := (cuts.model β c).mp sourceRow
  have noΩSource := sourceExcludes i c X R originalRow sourceCode
  rcases read with ⟨jh, F, initial⟩ | ⟨endIndex, endCode⟩
  · obtain ⟨q, Y, S, G, actualInitial, modelCode, level, finite⟩ :=
      data.initials c A h X R heightRow sourceCode sourceLevel j jh
    obtain ⟨key, value, keyPair, keyRow, valuePair⟩ := initial
    obtain ⟨key', value', keyPair', keyRow', valuePair'⟩ := actualInitial
    have sameKey := kpair_unique_l M Z.1 keyPair keyPair'
    subst key'
    have sameValue := data.levels.2 key value value' keyRow keyRow'
    subst value'
    obtain ⟨modelEq, _⟩ := kpair_injective_l M valuePair valuePair'
    subst q
    have inside : M.MemberSubset Y X :=
      ja_value_mono_l (ZF.models_kpi_l Z) (oh.transitive j jh) level sourceLevel
    have noΩCarrier : ¬ M.mem Ω Y := fun ΩY => noΩSource (inside Ω ΩY)
    have oj := oh.mem jh
    obtain ⟨δ, mul, unique⟩ := ZF.ordinalMultiplication_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) ω oj
    have oδ := ZF.ordinalMultiplication_isOrdinal Z (kp_pair_l (ZF.modelsKP Z)) (hw.isOrdinal (ZF.modelsKP Z)) oj mul
    have height := ja_height_l Z hw oj mul level
    have bound : δ = Ω ∨ M.mem δ Ω := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oδ oΩ with eq | lt | gt
      · exact Or.inl eq
      · exact Or.inr lt
      · exact (noΩCarrier ((height Ω).mp gt).1).elim
    exact ⟨δ, p, Y, S, A, j, row, modelCode, oj, level, mul, oδ, height, bound, noΩCarrier⟩
  · subst j
    subst p
    obtain ⟨δ, mul, unique⟩ := ZF.ordinalMultiplication_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) ω oh
    have oδ := ZF.ordinalMultiplication_isOrdinal Z (kp_pair_l (ZF.modelsKP Z)) (hw.isOrdinal (ZF.modelsKP Z)) oh mul
    have height := ja_height_l Z hw oh mul sourceLevel
    have bound : δ = Ω ∨ M.mem δ Ω := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oδ oΩ with eq | lt | gt
      · exact Or.inl eq
      · exact Or.inr lt
      · exact (noΩSource ((height Ω).mp gt).1).elim
    exact ⟨δ, c, X, R, A, h, row, sourceCode, oh, sourceLevel, mul, oδ, height, bound, noΩSource⟩

/-- 在背景模型内由实际原型模型表取得内部序数高度表。 -/
structure Js_cover_prototype_ordinal_table_d (ω α P Ω D : M.Domain) : Prop where
  graph : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) D
  domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α D
  rows : ∀ β δ, Rd_entry_d β δ D ↔ M.mem β α ∧
    Js_cover_prototype_ordinal_row_d Z ω P Ω β δ

/-- 有界替换实际 `P` 表，得到域为 `α` 的内部高度表 `D`。 -/
theoremₛ Js_cover_prototype_tables_d.ordinal_table_l
    {ω α s t C E N Q H A B Heights L J P Ω : M.Domain}
    (tables : Js_cover_prototype_tables_d Z ω α B A Heights L J P)
    (cuts : Js_cover_cut_tables_d Z α s t C E N Q H A B)
    (data : Js_cover_prototype_data_d Z ω B Heights L)
    (hw : M.IsOmega ω) (oΩ : M.IsOrdinal Ω)
    (sourceExcludes : ∀ i c X R, Rd_entry_d i c Q → Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → ¬ M.mem Ω X) :
    ∃ D, Js_cover_prototype_ordinal_table_d Z ω α P Ω D := by
  obtainₛ _range, _values, D, graph, rows :=
    ⟪β ∈ α ↦ δ | Js_cover_prototype_ordinal_row_d(ω, P, Ω, β, δ)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro β βα
    obtain ⟨p, row⟩ := (tables.model_domain β).mp βα
    exact tables.ordinal_row_exists_l Z cuts data hw oΩ sourceExcludes row
  case unique =>
    intro β _ δ ε left right
    exact Js_cover_prototype_ordinal_row_d.unique_l Z tables left right
  exact ⟨D, graph.1, graph.2.1, rows⟩

/-- 高度表的直接消费者：每条实际 `Pβ` 模型行都有精确序数高度至多 `Ω`。 -/
theoremₛ Js_cover_prototype_tables_d.model_height_le_l
    {ω α s t C E N Q H A B Heights L J P Ω : M.Domain}
    (tables : Js_cover_prototype_tables_d Z ω α B A Heights L J P)
    (cuts : Js_cover_cut_tables_d Z α s t C E N Q H A B)
    (data : Js_cover_prototype_data_d Z ω B Heights L)
    (hw : M.IsOmega ω) (oΩ : M.IsOrdinal Ω)
    (sourceExcludes : ∀ i c X R, Rd_entry_d i c Q → Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → ¬ M.mem Ω X)
    (β p : M.Domain) (row : Rd_entry_d β p P) :
    ∃ δ Y S A a, Smem_d (kp_pair_l (ZF.modelsKP Z)) p Y S ∧ Ja_value_d A a Y ∧ M.IsOrdinal δ ∧
      M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) δ ω a ∧ Ra_height_d δ Y ∧
      (δ = Ω ∨ M.mem δ Ω) := by
  obtain ⟨D, table⟩ := tables.ordinal_table_l Z cuts data hw oΩ sourceExcludes
  have βα := (tables.model_domain β).mpr ⟨p, row⟩
  obtain ⟨δ, heightRow⟩ := (table.domain β).mp βα
  obtain ⟨_, q, Y, S, A, a, modelRow, code, oa, level, mul, oδ, height, bound, excluded⟩ :=
    (table.rows β δ).mp heightRow
  have modelEq := tables.model_graph.2 β q p modelRow row
  subst q
  exact ⟨δ, Y, S, A, a, code, level, oδ, mul, height, bound⟩

/-- 固定 `VΩ` 中的秩包含消费者。严格低高度时还取得载体是 `VΩ` 的成员；
    高度恰为 `Ω` 时只断言子集包含，不把秩包含误写成序数高度或成员关系。 -/
theoremₛ Js_cover_prototype_ordinal_table_d.carrier_rank_l
    {ω α P Ω D V β δ : M.Domain}
    (table : Js_cover_prototype_ordinal_table_d Z ω α P Ω D)
    (hw : M.IsOmega ω) (rankΩ : V_d (kp_pair_l (ZF.modelsKP Z)) Ω V)
    (row : Rd_entry_d β δ D) :
    ∃ p Y S A a W, Rd_entry_d β p P ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) p Y S ∧ Ja_value_d A a Y ∧
      M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) δ ω a ∧ M.IsOrdinal δ ∧ Ra_height_d δ Y ∧
      (δ = Ω ∨ M.mem δ Ω) ∧ V_d (kp_pair_l (ZF.modelsKP Z)) δ W ∧ M.MemberSubset Y W ∧
      M.MemberSubset Y V ∧ (M.mem δ Ω → M.mem Y V) := by
  obtain ⟨_, p, Y, S, A, a, modelRow, code, oa, level, mul, oδ, height, bound, excluded⟩ :=
    (table.rows β δ).mp row
  obtain ⟨W, rankδ⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP Z)) Z oδ
  have jensenRank := ja_rank_bound_l Z hw oa mul level rankδ
  have below : M.MemberSubset δ Ω := by
    intro x hx
    rcases bound with eq | lt
    · exact eq ▸ hx
    · exact (v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) rankΩ).transitive δ lt x hx
  have compare := KP.v_compare_l (ZF.modelsKP Z) rankδ rankΩ below
  refine ⟨p, Y, S, A, a, W, modelRow, code, level, mul, oδ, height, bound, rankδ, jensenRank.1,
    fun x hx => compare.1 x (jensenRank.1 x hx), ?_⟩
  intro δΩ
  exact v_subset_mem_l (kp_pair_l (ZF.modelsKP Z)) rankΩ (compare.2 δΩ) jensenRank.1

/-- 实际原型模型表的每个载体都包含在同一个固定 `VΩ` 中。 -/
theoremₛ Js_cover_prototype_tables_d.model_carrier_rank_l
    {ω α s t C E N Q H A B Heights L J P Ω V : M.Domain}
    (tables : Js_cover_prototype_tables_d Z ω α B A Heights L J P)
    (cuts : Js_cover_cut_tables_d Z α s t C E N Q H A B)
    (data : Js_cover_prototype_data_d Z ω B Heights L)
    (hw : M.IsOmega ω) (oΩ : M.IsOrdinal Ω)
    (sourceExcludes : ∀ i c X R, Rd_entry_d i c Q → Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R → ¬ M.mem Ω X)
    (rankΩ : V_d (kp_pair_l (ZF.modelsKP Z)) Ω V) (β p : M.Domain) (row : Rd_entry_d β p P) :
    ∃ δ Y S, Smem_d (kp_pair_l (ZF.modelsKP Z)) p Y S ∧ M.IsOrdinal δ ∧ Ra_height_d δ Y ∧
      (δ = Ω ∨ M.mem δ Ω) ∧ M.MemberSubset Y V ∧ (M.mem δ Ω → M.mem Y V) := by
  obtain ⟨D, table⟩ := tables.ordinal_table_l Z cuts data hw oΩ sourceExcludes
  have βα := (tables.model_domain β).mpr ⟨p, row⟩
  obtain ⟨δ, heightRow⟩ := (table.domain β).mp βα
  obtain ⟨q, Y, S, A, a, W, modelRow, code, level, mul, oδ, height, bound, rankδ, subW, subV, memV⟩ :=
    table.carrier_rank_l Z hw rankΩ heightRow
  have modelEq := tables.model_graph.2 β q p modelRow row
  subst q
  exact ⟨δ, Y, S, code, oδ, height, bound, subV, memV⟩


/-- 对实际原型表的一个短源行，读出同一模型的精确高度，供坍塌超幂的
    严格高度界使用。 -/
theoremₛ Js_cover_prototype_ordinal_table_d.short_ultrapower_height_l
    {ω α P Ω D β δ p X R μ L F d Y S j supportOrdinal : M.Domain}
    {B A Heights Levels J : M.Domain}
    (tables : Js_cover_prototype_tables_d Z ω α B A Heights Levels J P)
    (heights : Js_cover_prototype_ordinal_table_d Z ω α P Ω D)
    (heightRow : Rd_entry_d β δ D) (sourceRow : Rd_entry_d β p P)
    (short : M.mem δ Ω)
    (hw : M.IsOmega ω) (background : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω Ω)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) p X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F p d j) (family : Em_source_d ω μ L X F)
    (supportInΩ : M.mem supportOrdinal Ω)
    (supports : M.MemberSubset L supportOrdinal) :
    ∃ height, M.IsOrdinal height ∧ M.mem height Ω ∧
      ∀ x, M.mem x height ↔ M.mem x Y ∧ M.IsOrdinal x := by
  obtain_dep ⟨_, q, X', R', U, a, qRow, code, oa, layer, _, _, height, _, _⟩ :=
    (heights.rows β δ).mp heightRow
  have sameModel := tables.model_graph.2 β q p qRow sourceRow
  subst q
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) code.1 source.1
  exact js_short_jensen_source_ultrapower_height_l Z hw oa layer height short source target
    actual family background supportInΩ supports

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
