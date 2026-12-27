import Conjectures.YesMetaSetTheory.JensenSteelWeaselThickRangeCollapse.CoverWeaselFiniteParameter
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison.ThickIterationHull
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison.ThickIterationRange
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step

/-! # 厚参数壳的坍塌给出短超幂中的幂集

所用厚壳性质量化厚种子与参数的逐个成员。取同一个短因子的整个实际
值域为厚种子。实际求值表的逐行相容性使值域已经是闭壳，而短因子的逆图
正是该壳的传递坍塌。覆盖基数以下的全部子集因而可以在这里读取。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 定义 4.26 的带参数形式，应用于定理 3.1 的首后继。 -/
noncomputable def Js_weasel_parameter_hull_d
    (ω Y θ τ allowed labels eval μ z : M.Domain) : Prop :=
  ∀ Γ A H, Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y θ τ allowed Γ →
    (∀ x, M.mem x A ↔ M.mem x Γ ∨ M.mem x μ ∨ M.mem x z) →
    Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y labels eval A H →
    ∃ C f, M.TransitiveSet C ∧ Mc_iso_d H C f ∧
      ∀ B, M.mem B Y → M.MemberSubset B μ → M.mem B C

/-- 计算同一短因子值域的厚见证和闭性所需的序数图及实际求值表。 -/
noncomputable def Js_weasel_factor_hull_data_d
    (ω N Y σ θ τ targetAllowed labels targetEval : M.Domain) : Prop :=
  ∃ i δ sourceAllowed C keys tuples eval,
    M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) i δ θ ∧
    (∀ a b, M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i → Rd_entry_d a b σ) ∧
    Js_strong_thick_d (kp_pair_l (ZF.modelsKP Z)) δ τ sourceAllowed C ∧
    (∀ a b, M.mem a C → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ a → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) x z i ∧ M.mem y z) ∧
    (∀ a b, M.mem a C → M.mem a sourceAllowed → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b i →
      M.mem b targetAllowed) ∧
    M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) eval keys N ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω N tuples ∧
    M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) keys labels tuples ∧
    Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω N Y labels eval targetEval σ

/-- 实际值域上反转同一原图，得到到短超幂的隶属同构。 -/
private theoremₛ js_weasel_range_collapse_l
    {ω b d N R Y S σ ran : M.Domain}
    (hω : M.IsOmega ω) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b d N Y σ) (range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) ran σ) :
    ∃ F, Mc_iso_d ran N F := by
  have fn := arrow.1.1
  have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) σ N ran := by
    refine ⟨⟨⟨fn.1, fn.2.1, ?_⟩, arrow.1.2⟩, ?_⟩
    · intro x hx
      obtain_dep ⟨y, _, xy⟩ := fn.2.2 x hx
      exact ⟨y, (range y).mpr ⟨x, xy⟩, xy⟩
    · intro y hy
      obtain_dep ⟨x, xy⟩ := (range y).mp hy
      exact ⟨x, fn.input_mem_of_pairMember xy, xy⟩
  obtain_dep ⟨F, inv, entries⟩ := ZF.exists_inverseBijectionWithPairs Z (kp_pair_l (ZF.modelsKP Z)) bij
  refine ⟨F, ⟨⟨fn0_of_function_l (ZF.modelsKP Z) inv.1.1, ?_, ?_⟩, inv.1.2⟩⟩
  · intro x hx
    obtain_dep ⟨y, _, yx⟩ := inv.2 x hx
    exact ⟨y, yx⟩
  · intro a b x y ax by'
    exact (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω source target arrow
      ((entries a x).mp ax) ((entries b y).mp by')).symm

/-- 在原首后继的同一厚参数壳中计算短超幂的覆盖段幂集。 -/
theoremₛ js_cover_weasel_parameter_hull_range_l
    {ω b d N R Y S K σ v z μ θ τ targetAllowed labels targetKeys targetEval : M.Domain}
    (tN : M.TransitiveSet N) (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (targetSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b d N Y σ) (parameter : Rd_entry_d v z σ)
    (fixed : ∀ x, M.mem x μ → Rd_entry_d x x σ) (atμ : Rd_entry_d μ μ σ)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω z)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) targetEval targetKeys Y)
    (data : Js_weasel_factor_hull_data_d Z ω N Y σ θ τ targetAllowed labels targetEval)
    (hullAt : Js_weasel_parameter_hull_d Z ω Y θ τ targetAllowed labels targetEval μ z) :
    ∃ ran F, M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) ran σ ∧ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y θ τ targetAllowed ran ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω Y labels targetEval ran ran ∧ Mc_iso_d ran N F ∧
      ∀ A, M.MemberSubset A μ → (M.mem A N ↔ M.mem A Y) := by
  obtain_dep ⟨i, δ, _, C, _, _, eval, ordMap, agrees, strong, continuous, allowed,
    sourceGraph, tuples, domain, rows⟩ := data
  have fn := arrow.1.1
  obtain_dep ⟨ran, range, thick⟩ :=
    js_iteration_range_thick_l (kp_pair_l (ZF.modelsKP Z)) Z ordMap fn agrees strong continuous allowed
  have sourceHull : Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω N labels eval N N := by
    refine ⟨fun _ hx => hx, fun _ hx => hx, ?_, fun _ sub _ => sub⟩
    rintro x ⟨_, _, _, k, _, _, _, _, kx⟩
    exact sourceGraph.output_mem_of_pairMember kx
  have seedImage : Ev_image_d (kp_pair_l (ZF.modelsKP Z)) σ N ran := by
    intro y
    exact (range y).trans ⟨fun ⟨x, xy⟩ => ⟨x, fn.input_mem_of_pairMember xy, xy⟩,
      fun ⟨x, _, xy⟩ => ⟨x, xy⟩⟩
  obtain_dep ⟨H, imageHull, hull⟩ :=
    js_finitary_hull_iteration_image_l (kp_pair_l (ZF.modelsKP Z)) Z arrow.1 sourceGraph targetGraph tuples domain rows seedImage sourceHull
  have eqHull := Z.1.eq_of_same_members H ran fun x => (imageHull x).trans (seedImage x).symm
  subst H
  have shortCtx := (it_source_mem_l Z target targetSource).pull_l Z source.1 target.1 arrow
  obtain_dep ⟨N', R', _, shortModel, shortSource⟩ := shortCtx.mem_l Z ⟨N, R, source, tN⟩
  obtain ⟨sameN, sameR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) shortModel.1 source.1
  subst N' R'
  have hw := targetSource.omega
  have tY := targetSource.transitive
  have natural := arrow.natural_l Z hw tN tY source target shortSource.omega_mem
  have algebra := targetSource.algebra_l (ZF.modelsKP Z)
  have elements := js_weasel_finite_parameter_range_l Z hw tN tY source target arrow
    targetSource.omega_mem algebra.pair algebra.union natural parameter finite
  have seed x : M.mem x ran ↔ M.mem x ran ∨ M.mem x μ ∨ M.mem x z := by
    refine ⟨Or.inl, ?_⟩
    rintro (hx | hx | hx)
    · exact hx
    · exact (range x).mpr ⟨x, fixed x hx⟩
    · exact (range x).mpr (elements x hx)
  obtain_dep ⟨_, _, tC, isoC, capture⟩ := hullAt ran ran ran thick seed hull
  obtain_dep ⟨F, iso⟩ := js_weasel_range_collapse_l Z hw source target arrow range
  have collapseEq := (mc_map_unique_l (ZF.models_kpi_l Z) isoC.toMc_map_d iso.toMc_map_d tC tN).1
  refine ⟨ran, F, range, thick, hull, iso, fun A subset => ⟨?_, ?_⟩⟩
  · intro hA
    obtain_dep ⟨A', hA', edge⟩ := fn.2.2 A hA
    have subset' := (arrow.subset_l Z hw tN tY source target edge atμ).mp subset
    have equal : A' = A := Z.1.eq_of_same_members A' A fun x =>
      ⟨fun hx => (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw source target arrow (fixed x (subset' x hx)) edge).mpr hx,
        fun hx => (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw source target arrow (fixed x (subset x hx)) edge).mp hx⟩
    exact equal ▸ hA'
  · intro hA
    exact collapseEq ▸ capture A hA subset

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
