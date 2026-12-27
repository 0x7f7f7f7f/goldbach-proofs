import Conjectures.YesMetaSetTheory.JensenSteelThickHullCommonComparison.ThickIterationHull

/-! # 共同值域在两条比较腿上的司寇伦壳

Jensen–Steel 5.6。由共同值域中的厚种子和两图固定的低段取实际逆像。
两个源壳沿各自比较图的像都是同一原目标表生成的最小壳。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_cover_hull_seed_pull_l
    {X Y j Γ C B : M.Domain} (map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y)
    (ran : ∀ y, M.mem y Γ → ∃ x, M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y j)
    (fixed : ∀ x, M.mem x C → M.PairMember (kp_pair_l (ZF.modelsKP Z)) x x j)
    (seed : ∀ y, M.mem y B ↔ M.mem y Γ ∨ M.mem y C) :
    ∃ A, M.MemberSubset A X ∧ M.MemberSubset C A ∧ Ev_image_d (kp_pair_l (ZF.modelsKP Z)) j A B ∧
      ∀ x, M.mem x A ↔ ∃ y, (M.mem y Γ ∨ M.mem y C) ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y j := by
  obtainₛ A, read := ⟪x ∈ X | ∃ y ∈ B, ⟨x, y⟩[_] ∈ j⟫ using (kp_pair_l (ZF.modelsKP Z))
  refine ⟨A, fun x hx => ((read x).mp hx).1, ?_, ?_, ?_⟩
  · intro x hx
    have edge := fixed x hx
    exact (read x).mpr ⟨map.input_mem_of_pairMember edge, x, (seed x).mpr (Or.inr hx), edge⟩
  · intro y
    constructor
    · intro hy
      obtain_dep ⟨x, xy⟩ : ∃ x, M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y j := ((seed y).mp hy).elim
        (ran y) (fun h => ⟨y, fixed y h⟩)
      exact ⟨x, (read x).mpr ⟨map.input_mem_of_pairMember xy, y, hy, xy⟩, xy⟩
    · rintro ⟨x, hx, xy⟩
      obtain_dep ⟨_, z, hz, xz⟩ := (read x).mp hx
      exact map.1.2 x z y xz xy ▸ hz
  · intro x
    exact ⟨fun hx => ((read x).mp hx).2.imp fun y h => ⟨(seed y).mp h.1, h.2⟩,
      fun ⟨y, hy, xy⟩ => (read x).mpr ⟨map.input_mem_of_pairMember xy, y, (seed y).mpr hy, xy⟩⟩

/-- 构造左腿原种子的壳。壳中任何对象的实际左像同时也来自右腿。 -/
theoremₛ js_cover_common_hull_l
    {ω X Y f g Γ C labels keys eval tuples targetKeys targetEval : M.Domain}
    (hω : M.IsOmega ω) (left : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f X Y)
    (right : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) g X Y)
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) eval keys X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) targetEval targetKeys Y)
    (tupleSpace : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X tuples) (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) keys labels tuples)
    (leftRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y labels eval targetEval f)
    (rightRows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y labels eval targetEval g)
    (common : ∀ y, M.mem y Γ → (∃ x, M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y f) ∧ (∃ x, M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y g))
    (leftFixed : ∀ x, M.mem x C → M.PairMember (kp_pair_l (ZF.modelsKP Z)) x x f)
    (rightFixed : ∀ x, M.mem x C → M.PairMember (kp_pair_l (ZF.modelsKP Z)) x x g) :
    ∃ A H, (∀ x, M.mem x A ↔ ∃ y, (M.mem y Γ ∨ M.mem y C) ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) x y f) ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP Z)) ω X labels eval A H ∧ M.MemberSubset C H ∧
      ∀ a, M.mem a H → ∃ b q, M.PairMember (kp_pair_l (ZF.modelsKP Z)) a q f ∧ M.PairMember (kp_pair_l (ZF.modelsKP Z)) b q g := by
  obtainₛ B, readB := ⟪y ∈ Y | y ∈ Γ ∨ y ∈ C⟫
  have seed y : M.mem y B ↔ M.mem y Γ ∨ M.mem y C := by
    refine ⟨fun hy => ((readB y).mp hy).2, fun hy => (readB y).mpr ⟨?_, hy⟩⟩
    rcases hy with inΓ | inC
    · obtain_dep ⟨_, xy⟩ := (common y inΓ).1
      exact left.1.output_mem_of_pairMember xy
    · exact left.1.output_mem_of_pairMember (leftFixed y inC)
  obtain_dep ⟨A, subA, CA, imageA, readA⟩ := js_cover_hull_seed_pull_l Z left.1
    (fun y hy => (common y hy).1) leftFixed seed
  obtain_dep ⟨A', subA', _, imageA', _⟩ := js_cover_hull_seed_pull_l Z right.1
    (fun y hy => (common y hy).2) rightFixed seed
  obtain_dep ⟨_, _, H, _, _, _, _, _, hull⟩ := ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP Z)) Z hω (T := labels) sourceGraph subA
  obtain_dep ⟨_, _, H', _, _, _, _, _, hull'⟩ := ZF.fc_hull_chain_l (kp_pair_l (ZF.modelsKP Z)) Z hω (T := labels) sourceGraph subA'
  obtain_dep ⟨J, leftImage, targetHull⟩ := js_finitary_hull_iteration_image_l (kp_pair_l (ZF.modelsKP Z)) Z left
    sourceGraph targetGraph tupleSpace tableDomain leftRows imageA hull
  obtain_dep ⟨J', rightImage, targetHull'⟩ := js_finitary_hull_iteration_image_l (kp_pair_l (ZF.modelsKP Z)) Z right
    sourceGraph targetGraph tupleSpace tableDomain rightRows imageA' hull'
  have sameTarget := fc_hull_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 targetHull targetHull'
  refine ⟨A, H, readA, hull, fun x hx => hull.1 x (CA x hx), ?_⟩
  intro a ha
  obtain_dep ⟨q, _, aq⟩ := left.1.2.2 a (hull.2.1 a ha)
  have qJ := (leftImage q).mpr ⟨a, ha, aq⟩
  obtain_dep ⟨b, _, bq⟩ := (rightImage q).mp (sameTarget ▸ qJ)
  exact ⟨b, q, aq, bq⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
