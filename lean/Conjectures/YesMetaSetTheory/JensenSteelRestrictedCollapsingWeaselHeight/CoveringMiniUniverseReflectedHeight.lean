import Conjectures.YesMetaSetTheory.JensenSteelRestrictedCollapsingWeaselHeight.CoveringReflectedPrototypeRows
import Conjectures.YesMetaSetTheory.JensenSteelCardinalsAndCandidateMeasures.RelativeUltrapowerInternalCardinalLimit

/-! # Claim 5.12 的实际反射 mini-universe 高度

实际 `Pβ` 行在原基数 `κβ` 的反射像处给出保留源测试集迹的有限支撑族。
本文件先构造该限制族的规范直极限、坍塌和实际比较证书，再把源内无界基数
读成无界无限极限内部基数，送入已有的 mini-universe 超幂高度定理。

这里不使用短载体高度定理，也不把 `Rβ` 的高度写入任何行证书。源的高度
为 `Ω`，可接受性和 mini-universe 的无界内部基数性是显式前提；目标高度
由实际超幂证书上的超幂像论证得出。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从实际 `Pβ` 行构造普通反射超幂的实际比较证书及其序数高度见证。
    良基性精确针对同一个限制族的直极限。 -/
theoremₛ Js_cover_prototype_tables_d.reflected_mini_universe_height_l
    {ω α s t C E N Q Hcut A B Heights L J P Ω β p μ K X R F π N₀ V₀ A₀ a δ : M.Domain}
    (tables : Js_cover_prototype_tables_d Z ω α B A Heights L J P)
    (cuts : Js_cover_cut_tables_d Z α s t C E N Q Hcut A B)
    (sourceRow : Rd_entry_d β p P)
    (sourceOrdinalRow : Js_cover_prototype_ordinal_row_d Z ω P Ω β δ)
    (sourceHeightEq : δ = Ω)
    (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) p X R) (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (family : Em_source_d ω μ L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (reflection : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N₀ V₀)
    (cardinalInHull : ∀ κ, Rd_entry_d β κ C → M.mem κ N₀)
    (imageBounds : ∀ κ θ, Rd_entry_d β κ C → Rd_entry_d κ θ π →
      M.MemberSubset θ L ∧ M.mem θ Ω)
    (oa : M.IsOrdinal a) (level : Ja_value_d A₀ a X)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) A₀ a)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (ωΩ : M.mem ω Ω)
    (unbounded : ∀ ξ, M.mem ξ Ω →
      ∃ η, M.mem η Ω ∧ Js_internal_cardinal_d Z source η ∧ M.mem ξ η)
    (wellFounded : ∀ κ θ slots G, Rd_entry_d β κ C → Rd_entry_d κ θ π →
      (∀ a U, Rd_entry_d a U G ↔ M.mem a slots ∧ ∃ U₀, Rd_entry_d a U₀ F ∧
        ∀ T, M.mem T U ↔ M.mem T X ∧ M.mem T U₀) →
      ∀ J₀ O Z₀ A₁ p₀ T₀ S₀ q Y₀ V,
        Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω μ θ X R G J₀ O Z₀ A₁ p₀ T₀ S₀ →
        Di_limit_d A₁ p₀ T₀ S₀ q Y₀ V → Wf_rel_d Y₀ V) :
    ∃ κ θ slots G d Y S j ordinalHeight,
      Rd_entry_d β κ C ∧ Rd_entry_d κ θ π ∧
      Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω θ slots ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G ∧
      Em_source_d ω μ θ X G ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ θ X G ∧
      (∀ a V, Rd_entry_d a V G ↔ M.mem a slots ∧ ∃ U, Rd_entry_d a U F ∧
        ∀ T, M.mem T V ↔ M.mem T X ∧ M.mem T U) ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) p X R ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧
      It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ θ G p d j ∧ M.mem θ Ω ∧
      M.IsOrdinal ordinalHeight ∧ (M.mem ordinalHeight Ω ∨ ordinalHeight = Ω) ∧
      ∀ x, M.mem x ordinalHeight ↔ M.mem x Y ∧ M.IsOrdinal x := by
  obtain_dep ⟨p₀, Y₀, S₀, Aᵣ, aᵣ, modelRow, code, _, _, _, _, sourceHeightRow, _, _⟩ :=
    sourceOrdinalRow
  have modelEq := tables.model_graph.2 β p₀ p modelRow sourceRow
  subst p₀
  have sourceHeight : Ra_height_d Ω X := by
    have carrierEq := (smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) code.1 sourceCode.1).1
    exact carrierEq ▸ (sourceHeightEq ▸ sourceHeightRow)
  obtain_dep ⟨_, κ, θ, slots, G, _, _, cardinal, image, θΩ, supports, graph,
      restricted, restrictedCoherent, rows⟩ :=
    tables.reflected_support_restriction_l Z cuts sourceRow sourceCode source family coherent
      reflection cardinalInHull imageBounds
  obtain_dep ⟨J₀, O, Z₀, A₁, p₀, T₀, S₀, q, c₀, Y₀, V, system, limit, model, elementary⟩ :=
    ep_ultrapower_l Z source restricted restrictedCoherent
  have wf := wellFounded κ θ slots G cardinal image rows
    J₀ O Z₀ A₁ p₀ T₀ S₀ q Y₀ V system limit
  have collapse := ep_collapse_l Z source restricted system limit model elementary wf
  have built : Ep_limit_d Z ω μ θ X R G :=
    ⟨J₀, O, Z₀, A₁, p₀, T₀, S₀, q, c₀, Y₀, V, system, limit, model, wf, elementary, collapse⟩
  obtain_dep ⟨d, j, actual, _⟩ := it_ultra_exists_l Z sourceCode built
  obtain_dep ⟨Y, S, targetCode, _⟩ := actual.target_mem_l Z
  obtain_dep ⟨ordinalHeight, ordinal, bound, read⟩ :=
    js_mini_universe_internal_cardinals_ultrapower_height_le_of_unbounded_l
      Z source sourceCode targetCode actual restricted regular ωΩ θΩ oa level sourceHeight acceptable unbounded
  exact ⟨κ, θ, slots, G, d, Y, S, j, ordinalHeight, cardinal, image, supports,
    graph, restricted, restrictedCoherent, rows, sourceCode, targetCode, actual,
    θΩ, ordinal, bound, read⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
