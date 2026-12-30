import Conjectures.YesMetaSetTheory.JensenSteelCollapsedOwnerPowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCorePrefixRepresentation

/-! # 固定截点以下的局部可定义迹

比较图固定截点以下的参数时，原参数壳的像与目标参数壳相同。
源端的厚细化具有目标厚像时，可沿这同一张图反射可定义性。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在固定点以下逐点固定参数，便可从目标的全部厚壳回拉到源的每个厚壳。 -/
theoremₛ js_weasel_def_iteration_reflect_fixed_l
    {ω c d R S e X Y U V T D F K D' K' μ : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e) (point : M.PairMember (kp_pair_l (ZF.modelsKP Z)) μ μ e)
    (fixed : ∀ x, M.mem x μ → M.PairMember (kp_pair_l (ZF.modelsKP Z)) x x e)
    (sourceSeeds : ∀ A, M.mem A U → M.MemberSubset A X)
    (refine : ∀ A, M.mem A U → ∃ A' B, M.mem A' U ∧
      M.MemberSubset A' A ∧ M.mem B V ∧ Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A' B)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K D X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K' D' Y)
    (tuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F) (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D T F)
    (rows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y T K K' e)
    (definable : Js_weasel_def_at_d (kp_pair_l (ZF.modelsKP Z)) ω Y T K' V μ) :
    Js_weasel_def_at_d (kp_pair_l (ZF.modelsKP Z)) ω X T K U μ := by
  have μX := tX μ (arrow.1.1.input_mem_of_pairMember point)
  refine ⟨arrow.1.1.input_mem_of_pairMember point, ?_⟩
  intro A hA P H union hull
  obtain_dep ⟨A', B, hA', sub, hB, seedImage⟩ := refine A hA
  obtainₛ Q, read := ⟪x ∈ X | x ∈ A' ∨ x ∈ μ⟫
  have QX : M.MemberSubset Q X := fun x hx => ((read x).mp hx).1
  have unionQ x : M.mem x Q ↔ M.mem x A' ∨ M.mem x μ :=
    (read x).trans ⟨And.right, fun h => ⟨h.elim (sourceSeeds A' hA' x) (μX x), h⟩⟩
  obtain_dep ⟨J, parameterImage⟩ := ev_image_l (kp_pair_l (ZF.modelsKP Z)) Z arrow.1.1 QX
  have unionJ y : M.mem y J ↔ M.mem y B ∨ M.mem y μ := by
    constructor
    · intro hy
      obtain_dep ⟨x, hx, xy⟩ := (parameterImage y).mp hy
      rcases (unionQ x).mp hx with hA' | below
      · exact Or.inl ((seedImage y).mpr ⟨x, hA', xy⟩)
      · exact Or.inr ((Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hω source target arrow xy point).mp below)
    · intro hy
      rcases hy with hB | below
      · obtain_dep ⟨x, hx, xy⟩ := (seedImage y).mp hB
        exact (parameterImage y).mpr ⟨x, (unionQ x).mpr (Or.inl hx), xy⟩
      · exact (parameterImage y).mpr ⟨y, (unionQ y).mpr (Or.inr below), fixed y below⟩
  obtain_dep ⟨_, _, H', _, _, _, _, _, hull'⟩ :=
    ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP Z)) Z hω (T := T) sourceGraph QX
  obtain_dep ⟨L, hullImage, hullL⟩ := js_finitary_hull_iteration_image_l (kp_pair_l (ZF.modelsKP Z)) Z arrow.1
    sourceGraph targetGraph tuples tableDomain rows parameterImage hull'
  obtain_dep ⟨x, hx, xμ⟩ := (hullImage μ).mp (definable.2 B hB J L unionJ hullL)
  have same := arrow.1.2 x μ μ xμ point
  have QP : M.MemberSubset Q P := by
    intro a ha
    rcases (unionQ a).mp ha with hA' | hμ
    · exact (union a).mpr (Or.inl (sub a hA'))
    · exact (union a).mpr (Or.inr hμ)
  exact hull'.2.2.2 H (fun a ha => hull.1 a (QP a ha)) hull.2.2.1 μ (same ▸ hx)

/-- 两个参数分离出来的实际前缀，在比较图逐点固定的截点下有相同的迹。两种厚细化
分别供原像方向和反射方向使用。 -/
theoremₛ js_local_core_prefix_fixed_trace_l
    {ω c d R S e X Y U V T D F K D' K' cutoff P Q : M.Domain}
    (hω : M.IsOmega ω) (tX : M.TransitiveSet X) (oCut : M.IsOrdinal cutoff)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (arrow : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y e)
    (fixesCut : ∀ x, M.mem x cutoff → M.PairMember (kp_pair_l (ZF.modelsKP Z)) x x e)
    (sourceSeeds : ∀ A, M.mem A U → M.MemberSubset A X)
    (targetRefine : ∀ B, M.mem B V → ∃ A B', M.mem A U ∧
      M.MemberSubset B' B ∧ Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A B')
    (sourceRefine : ∀ A, M.mem A U → ∃ A' B, M.mem A' U ∧
      M.MemberSubset A' A ∧ M.mem B V ∧ Ev_image_d (kp_pair_l (ZF.modelsKP Z)) e A' B)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K D X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) K' D' Y)
    (tuples : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X F) (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D T F)
    (rows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y T K K' e)
    (sourcePrefix : Js_local_core_prefix_spec_d Z ω X T K U P)
    (targetPrefix : Js_local_core_prefix_spec_d Z ω Y T K' V Q) :
    ∀ μ, M.mem μ cutoff → (M.mem μ P ↔ M.mem μ Q) := by
  intro μ hμ
  have point := fixesCut μ hμ
  have fixed x (hx : M.mem x μ) := fixesCut x (oCut.transitive μ hμ x hx)
  refine (sourcePrefix.member_iff μ).trans (Iff.trans ?_ (targetPrefix.member_iff μ).symm)
  exact ⟨js_weasel_def_iteration_image_l Z hω tX source target arrow point sourceSeeds
      targetRefine sourceGraph targetGraph tuples tableDomain rows,
    js_weasel_def_iteration_reflect_fixed_l Z hω tX source target arrow point fixed sourceSeeds
      sourceRefine sourceGraph targetGraph tuples tableDomain rows⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
