import Conjectures.YesMetaSetTheory.JensenSteelLastRootLocalCoreCommonTrace.LocalCoreComparisonFixedTrace
import Conjectures.YesMetaSetTheory.JensenSteelLocalCoreFixedComparisonTrace.LocalCoreDifferentParameterTrace
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison.ThickIterationSeeds
import Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison.ThickIterationRange
import Conjectures.YesMetaSetTheory.JensenSteelThickHullIntersectionCollapse.ThickFilter

/-! # 无下降比较腿的厚种子细化与局部前缀迹

实际的共尾限制给出一列短的 τ-闭无界集。先在允许集中取它们的强厚交，
再把交上的连续性用于实际无下降比较腿。这样既得到原文 4.23(3) 的厚像分支，
也得到局部前缀迹 forward/reverse 所需要的两个方向的实际种子细化。

本文件不假设待产生的细化函数、前缀相容性或最终类 K。它把剩余的迭代策略
输入压缩为实际比较腿上的共尾限制俱乐部族；完整产生该族仍是外层比较证明的义务。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从实际无下降比较腿的短共尾限制族构造公共强厚连续性见证、厚像以及
源端和目标端的实际厚种子细化。 -/
theoremₛ js_local_core_nodrop_thick_refinement_l
    {ω c d R S j e X Y δ θ τ sourceAllowed targetAllowed
      κ length family G U V : M.Domain}
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) κ δ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) τ)
    (ωκ : M.mem ω κ) (τκ : M.mem τ κ) (small : M.mem length κ)
    (fn : Fn0_d length family G) (nonempty : ∃ idx, M.mem idx length)
    (clubs : ∀ idx C, Rd_entry_d idx C G → Js_tau_club_d (kp_pair_l (ZF.modelsKP Z)) δ τ C)
    (clubAllowed : ∀ idx C, Rd_entry_d idx C G → M.MemberSubset C sourceAllowed)
    (continuousRows : ∀ idx C, Rd_entry_d idx C G →
      ∀ a b, M.mem a C → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ a → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b j →
        ∀ y, M.mem y b → ∃ x z, M.mem x a ∧
          M.PairMember (kp_pair_l (ZF.modelsKP Z)) x z j ∧ M.mem y z)
    (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (ordinalMap : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) j δ θ)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (agrees : ∀ a b, M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b j → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b e)
    (δX : M.MemberSubset δ X) (θY : M.MemberSubset θ Y)
    (sourceSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) X δ τ sourceAllowed A)
    (targetSpec : ∀ A, M.mem A V ↔ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y θ τ targetAllowed A)
    (sourceFilter : FilterZF.IsFilter_d (ℳ := M) X U)
    (targetFilter : FilterZF.IsFilter_d (ℳ := M) Y V)
    (allowed : ∀ a b, M.mem a sourceAllowed → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b j →
      M.mem b targetAllowed) :
    ∃ C ran,
      Js_strong_thick_d (kp_pair_l (ZF.modelsKP Z)) δ τ sourceAllowed C ∧
      (∀ a b, M.mem a C → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ a → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b j →
        ∀ y, M.mem y b → ∃ x z, M.mem x a ∧
          M.PairMember (kp_pair_l (ZF.modelsKP Z)) x z j ∧ M.mem y z) ∧
      M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) ran e ∧
      Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y θ τ targetAllowed ran ∧
      (∀ A, M.mem A U → ∃ A' B, M.mem A' U ∧
        M.MemberSubset A' A ∧ M.mem B V ∧ Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A' B) ∧
      (∀ B, M.mem B V → ∃ A B', M.mem A U ∧
        M.MemberSubset B' B ∧ M.mem B' V ∧ Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A B') := by
  obtain ⟨C, strongC, readC⟩ :=
    js_strong_thick_intersection_l (kp_pair_l (ZF.modelsKP Z)) Z hω hcf regular ωκ τκ small fn nonempty
      (fun idx D edge => ⟨clubs idx D edge, clubAllowed idx D edge⟩)
  have continuous : ∀ a b, M.mem a C → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ a →
      M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b j →
      ∀ y, M.mem y b → ∃ x z, M.mem x a ∧
        M.PairMember (kp_pair_l (ZF.modelsKP Z)) x z j ∧ M.mem y z := by
    intro a b ha hτ ab
    obtain ⟨idx, hidx⟩ := nonempty
    obtain ⟨D, _, edge⟩ := fn.2.1 idx hidx
    exact continuousRows idx D edge a b (((readC a).mp ha).2 idx D edge) hτ ab
  have allowedC : ∀ a b, M.mem a C → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b j →
      M.mem b targetAllowed :=
    fun a b ha ab => allowed a b (strongC.2 a ha) ab
  obtain ⟨ran, ranRange, ranThick⟩ :=
    js_iteration_range_thick_l (kp_pair_l (ZF.modelsKP Z)) Z ordinalMap arrow.1.1 agrees strongC continuous
      (fun a b _ ha ab => allowed a b ha ab)
  have refinements := js_thick_iteration_comparison_refinement_l Z hω tX tY
    source target ordinalMap arrow agrees δX θY sourceSpec targetSpec sourceFilter
    targetFilter strongC continuous allowedC
  exact ⟨C, ran, strongC, continuous, ranRange, ranThick, refinements.1, refinements.2⟩

/-- 将上述无下降比较腿的厚像与双向细化接入第 45 轮局部前缀迹。
结论在比较图逐点固定的截点以下成立，并且显式带有实际厚像分支。 -/
theoremₛ js_local_core_nodrop_range_prefix_trace_l
    {ω c d R S j e X Y δ θ τ sourceAllowed targetAllowed
      κ length family G U V T D F K D' K' cutoff P Q : M.Domain}
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) κ δ)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) τ)
    (ωκ : M.mem ω κ) (τκ : M.mem τ κ) (small : M.mem length κ)
    (fn : Fn0_d length family G) (nonempty : ∃ idx, M.mem idx length)
    (clubs : ∀ idx C, Rd_entry_d idx C G → Js_tau_club_d (kp_pair_l (ZF.modelsKP Z)) δ τ C)
    (clubAllowed : ∀ idx C, Rd_entry_d idx C G → M.MemberSubset C sourceAllowed)
    (continuousRows : ∀ idx C, Rd_entry_d idx C G →
      ∀ a b, M.mem a C → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ a → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b j →
        ∀ y, M.mem y b → ∃ x z, M.mem x a ∧
          M.PairMember (kp_pair_l (ZF.modelsKP Z)) x z j ∧ M.mem y z)
    (tX : M.TransitiveSet X) (tY : M.TransitiveSet Y)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (ordinalMap : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) j δ θ)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (agrees : ∀ a b, M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b j → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b e)
    (δX : M.MemberSubset δ X) (θY : M.MemberSubset θ Y)
    (sourceSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) X δ τ sourceAllowed A)
    (targetSpec : ∀ A, M.mem A V ↔ Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y θ τ targetAllowed A)
    (sourceFilter : FilterZF.IsFilter_d (ℳ := M) X U)
    (targetFilter : FilterZF.IsFilter_d (ℳ := M) Y V)
    (allowed : ∀ a b, M.mem a sourceAllowed → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b j →
      M.mem b targetAllowed)
    (oCut : M.IsOrdinal cutoff)
    (fixesCut : ∀ x, M.mem x cutoff → M.PairMember (kp_pair_l (ZF.modelsKP Z)) x x e)
    (sourceSeeds : ∀ A, M.mem A U → M.MemberSubset A X)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K D X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K' D' Y)
    (tuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F)
    (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D T F)
    (rows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y T K K' e)
    (sourcePrefix : Js_local_core_prefix_spec_d Z ω X T K U P)
    (targetPrefix : Js_local_core_prefix_spec_d Z ω Y T K' V Q) :
    ∃ C ran,
      Js_strong_thick_d (kp_pair_l (ZF.modelsKP Z)) δ τ sourceAllowed C ∧
      (∀ a b, M.mem a C → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ a → M.PairMember (kp_pair_l (ZF.modelsKP Z)) a b j →
        ∀ y, M.mem y b → ∃ x z, M.mem x a ∧
          M.PairMember (kp_pair_l (ZF.modelsKP Z)) x z j ∧ M.mem y z) ∧
      M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) ran e ∧
      Js_thick_d (kp_pair_l (ZF.modelsKP Z)) Y θ τ targetAllowed ran ∧
      (∀ μ, M.mem μ cutoff → (M.mem μ P ↔ M.mem μ Q)) := by
  obtain ⟨C, ran, strongC, continuous, ranRange, ranThick,
      sourceRefine, targetRefine⟩ :=
    js_local_core_nodrop_thick_refinement_l Z
      (κ := κ) hω hcf regular ωκ τκ small fn nonempty clubs clubAllowed
      continuousRows tX tY source target ordinalMap arrow agrees δX θY
      sourceSpec targetSpec sourceFilter targetFilter allowed
  have targetImage : ∀ B, M.mem B V → ∃ A B', M.mem A U ∧
      M.MemberSubset B' B ∧ Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A B' := by
    intro B thickB
    obtain ⟨A, B', thickA, sub, _, image⟩ := targetRefine B thickB
    exact ⟨A, B', thickA, sub, image⟩
  have trace := js_local_core_prefix_fixed_trace_l Z hω tX oCut source target
    arrow fixesCut sourceSeeds targetImage sourceRefine sourceGraph targetGraph
    tuples tableDomain rows sourcePrefix targetPrefix
  exact ⟨C, ran, strongC, continuous, ranRange, ranThick, trace⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
