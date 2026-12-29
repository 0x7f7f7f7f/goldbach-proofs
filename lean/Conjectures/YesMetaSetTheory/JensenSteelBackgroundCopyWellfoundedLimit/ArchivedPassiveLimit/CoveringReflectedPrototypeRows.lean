import Conjectures.YesMetaSetTheory.JensenSteelBackgroundCopyWellfoundedLimit.ArchivedPassiveLimit.CoveringPrototypeOrdinalBound
import Conjectures.YesMetaSetTheory.JensenSteelCoveringDegreeBound.CoveringPrototypeDegree
import Conjectures.YesMetaSetTheory.JensenSteelComparisonCommonExtenderRestriction.CoverComparisonRestriction
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Limit

/-! # 反射原型行的实际支撑限制与短高度

从实际 `Pβ` 行读回同一原基数编号 `κβ`，再把该行沿反射图的像
`π(κβ)` 用作真实扩张子族的有限支撑截点。限制族保留原测试集在源载体
中的迹、源内测度与协调律，不把限制族或目标高度写进原型行。

度零分支从该限制族的实际良基极限与坍塌证书取得普通超幂证书，并接入
已有的短 Jensen 源高度定理。正度分支不能使用这里的普通超幂证书。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 实际 `Pβ` 行与原基数表给出 `κβ` 的反射像；真实源扩张子族在该像上
    限制为保留源测试集迹的实际有限支撑族。 -/
theoremₛ Js_cover_prototype_tables_d.reflected_support_restriction_l
    {ω α s t C E N Q Hcut A B Heights L J P Ω β p μ K X R F π N₀ V₀ : M.Domain}
    (tables : Js_cover_prototype_tables_d Z ω α B A Heights L J P)
    (cuts : Js_cover_cut_tables_d Z α s t C E N Q Hcut A B)
    (row : Rd_entry_d β p P)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) p X R)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (family : Em_source_d ω μ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (reflection : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N₀ V₀)
    (cardinalInHull : ∀ κ, Rd_entry_d β κ C → M.mem κ N₀)
    (imageBounds : ∀ κ θ, Rd_entry_d β κ C → Rd_entry_d κ θ π →
      M.MemberSubset θ L ∧ M.mem θ Ω) :
    ∃ i κ θ slots G,
      Smem_d (kp_pair_l (ZF.modelsKP Z)) p X R ∧ Rd_entry_d β i Hcut ∧ Rd_entry_d β κ C ∧
      Rd_entry_d κ θ π ∧ M.mem θ Ω ∧
      Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω θ slots ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G ∧
      Em_source_d ω μ θ X G ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ θ X G ∧
      ∀ a V, Rd_entry_d a V G ↔ M.mem a slots ∧ ∃ U, Rd_entry_d a U F ∧
        ∀ T, M.mem T V ↔ M.mem T X ∧ M.mem T U := by
  have βα : M.mem β α := (tables.model_domain β).mpr ⟨p, row⟩
  obtain ⟨i, crossingRow⟩ := (cuts.crossing_table.2.1 β).mp βα
  obtain ⟨_, κ, cardinalRow, _⟩ := (cuts.crossing β i).mp crossingRow
  obtain_dep ⟨θ, _, image⟩ := reflection.2.2 κ (cardinalInHull κ cardinalRow)
  obtain ⟨below, θΩ⟩ := imageBounds κ θ cardinalRow image
  obtain ⟨slots, supports⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega θ
  obtain ⟨G, graph, restricted, restrictedCoherent, rows⟩ :=
    js_cover_source_extender_restrict_l Z source supports below family coherent
  exact ⟨i, κ, θ, slots, G, sourceCode, crossingRow, cardinalRow, image, θΩ,
    supports, graph, restricted, restrictedCoherent, rows⟩

/-- 度零短源分支在原基数像处构造相对扩张子，产生其规范直极限和坍塌。
    良基性针对同一个限制族的直极限。目标码、迭代图及其高度由构造给出。 -/
theoremₛ Js_cover_prototype_ordinal_table_d.short_degree_zero_height_l
    {ω α s t C E N Q Hcut A B Heights L J P Ω D β δ p μ K X R F π N₀ V₀
      projecta projectum lam degree : M.Domain}
    (tables : Js_cover_prototype_tables_d Z ω α B A Heights L J P)
    (cuts : Js_cover_cut_tables_d Z α s t C E N Q Hcut A B)
    (heights : Js_cover_prototype_ordinal_table_d Z ω α P Ω D)
    (heightRow : Rd_entry_d β δ D) (sourceRow : Rd_entry_d β p P)
    (_nextCardinalRow : Rd_entry_d β lam A)
    (short : M.mem δ Ω) (background : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω Ω)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) p X R) (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (family : Em_source_d ω μ L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (reflection : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N₀ V₀)
    (cardinalInHull : ∀ κ, Rd_entry_d β κ C → M.mem κ N₀)
    (imageBounds : ∀ κ θ, Rd_entry_d β κ C → Rd_entry_d κ θ π →
      M.MemberSubset θ L ∧ M.mem θ Ω)
    (_degreeEmpty : ∀ x, ¬ M.mem x degree)
    (_zeroDegree : Js_cover_largest_degree_d ω projecta projectum lam degree)
    (wellFounded : ∀ κ θ slots G, Rd_entry_d β κ C → Rd_entry_d κ θ π →
      (∀ a U, Rd_entry_d a U G ↔ M.mem a slots ∧ ∃ U₀, Rd_entry_d a U₀ F ∧
        ∀ T, M.mem T U ↔ M.mem T X ∧ M.mem T U₀) →
      ∀ J₀ O Z₀ A₀ p₀ T₀ S₀ q Y₀ V,
        Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ θ X R G J₀ O Z₀ A₀ p₀ T₀ S₀ →
        Di_limit_d A₀ p₀ T₀ S₀ q Y₀ V → Wf_rel_d Y₀ V) :
    ∃ κ θ slots G d Y S j height,
      Rd_entry_d β κ C ∧ Rd_entry_d κ θ π ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω θ slots ∧
      (∀ a U, Rd_entry_d a U G ↔ M.mem a slots ∧ ∃ U₀, Rd_entry_d a U₀ F ∧
        ∀ T, M.mem T U ↔ M.mem T X ∧ M.mem T U₀) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ θ G p d j ∧
      M.IsOrdinal height ∧ M.mem height Ω ∧
      ∀ x, M.mem x height ↔ M.mem x Y ∧ M.IsOrdinal x := by
  obtain_dep ⟨_, κ, θ, slots, G, _, _, cardinal, image, θΩ, supports, _, restricted,
      restrictedCoherent, rows⟩ := tables.reflected_support_restriction_l Z cuts sourceRow
    sourceCode source family coherent reflection cardinalInHull imageBounds
  obtain_dep ⟨J₀, O, Z₀, A₀, p₀, T₀, S₀, q, c₀, Y₀, V, system, limit, model, elementary⟩ :=
    ep_ultrapower_l Z source restricted restrictedCoherent
  have wf := wellFounded κ θ slots G cardinal image rows J₀ O Z₀ A₀ p₀ T₀ S₀ q Y₀ V system limit
  have collapse := ep_collapse_l Z source restricted system limit model elementary wf
  have built : Ep_limit_d Z ω μ θ X R G :=
    ⟨J₀, O, Z₀, A₀, p₀, T₀, S₀, q, c₀, Y₀, V, system, limit, model, wf, elementary, collapse⟩
  obtain_dep ⟨d, j, actual, _⟩ := it_ultra_exists_l Z sourceCode built
  have certificate := actual
  obtain_dep ⟨_, _, Y, S, _, _, _, _, _, _, _, _, _, _, _, _, _, _, targetCode,
      _, _, _, _, _, _, _, _, _⟩ := certificate
  obtain_dep ⟨height, ordinal, heightΩ, read⟩ :=
    Js_cover_prototype_ordinal_table_d.short_ultrapower_height_l Z tables heights
      heightRow sourceRow short source.omega background
      sourceCode targetCode actual restricted θΩ (fun _ h => h)
  exact ⟨κ, θ, slots, G, d, Y, S, j, height, cardinal, image, supports, rows,
    targetCode, actual, ordinal, heightΩ, read⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
