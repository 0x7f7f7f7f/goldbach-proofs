import Conjectures.YesMetaSetTheory.JensenSteelOriginalPrefixRank.Support.RegularCoveringSkolemRange

/-! # Stacking 3.4 的局部壳与原转移序数截面

在两张实际坍塌固定的 α 参数上生成凝聚行局部壳。其每个低于 λβ 的
元素都有低于 λα 的实际原像。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 对实际选出的两个原壳阶段，局部凝聚行的规范壳在 λβ 以下进入
    同一转移的序数截面。种子的序数坐标由两次原坍塌的固定性取得。 -/
theoremₛ stacking_covering_local_hull_ordinal_image_l
    {ω γ T c R seed B Q towerGraph a b X Y P N f g : M.Domain}
    {Stack StackA StackB lamA lamB A E C D L O v seeds H : M.Domain}
    (hw : M.IsOmega ω) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) c T R)
    (tower : Stacking_regular_covering_tower_d (kp_pair_l (ZF.modelsKP Z)) ω γ c T R seed B Q towerGraph)
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (ab : M.mem a b)
    (aX : Rd_entry_d a X towerGraph) (bY : Rd_entry_d b Y towerGraph)
    (γX : M.mem γ X) (γY : M.mem γ Y)
    (traceA : ∀ x, M.mem x a ↔ M.mem x γ ∧ M.mem x X)
    (traceB : ∀ x, M.mem x b ↔ M.mem x γ ∧ M.mem x Y)
    (trP : M.TransitiveSet P) (trN : M.TransitiveSet N)
    (fIso : Mc_iso_d X P f) (gIso : Mc_iso_d Y N g) (ωP : M.mem ω P)
    (stackA : Rd_entry_d Stack StackA f) (stackB : Rd_entry_d Stack StackB g)
    (heightA : Ra_height_d lamA StackA) (heightB : Ra_height_d lamB StackB)
    (pred : ∃ t, Rd_entry_d t A f ∧ Rd_entry_d t E g)
    (row : ∃ t, Rd_entry_d t C f ∧ Rd_entry_d t D g)
    (order : ∃ t, Rd_entry_d t L f ∧ Rd_entry_d t O g)
    (param : ∃ u t, Rd_entry_d t u f ∧ Rd_entry_d t v g)
    (closed : Rd_closed_d C) (wo : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) O D)
    (codes : ∀ q m F r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω q m F r → ∃ x t, Rd_entry_d t x f ∧ Rd_entry_d t q g)
    (seedRead : ∀ y, M.mem y seeds ↔ M.mem y a ∨ y = v)
    (hull : Ra_sw_hull_d (ZF.modelsKP Z) ω E D O seeds H) :
    ∃ j cut part inv, Rd_entry_d a b j ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) part lamA cut ∧
      Mc_iso_d cut lamA inv ∧
      (∀ x y, Rd_entry_d x y j ↔ ∃ t, Rd_entry_d t x f ∧ Rd_entry_d t y g) ∧
      (∀ x y, Rd_entry_d x y part ↔ M.mem x lamA ∧ Rd_entry_d x y j) ∧
      (∀ y, M.mem y cut ↔ M.mem y lamB ∧ ∃ x, Rd_entry_d x y j) ∧
      (∀ x y, Rd_entry_d y x inv ↔ Rd_entry_d x y part) ∧
      ∀ y, M.mem y H → M.mem y lamB → ∃ x, M.mem x lamA ∧ Rd_entry_d y x inv := by
  obtain_dep ⟨p, Rp, n, Rn, j, src, mid, map, edges⟩ :=
    stacking_covering_transition_map_l Z hw dst tower ab aX bY fIso gIso
  obtain ⟨move, fixed⟩ := stacking_covering_transition_coordinates_l Z oa ob ab γX γY traceA traceB
    trP trN fIso gIso edges
  have stack : Rd_entry_d StackA StackB j := (edges StackA StackB).mpr ⟨Stack, stackA, stackB⟩
  obtain_dep ⟨cut, part, inv, bij, iso, restrict, memCut, inverse⟩ :=
    stacking_covering_transition_ordinal_section_l Z hw trP trN src mid map stack heightA heightB
  have seedRange y (hy : M.mem y seeds) : ∃ x, Rd_entry_d x y j := by
    rcases (seedRead y).mp hy with ya | eq
    · exact ⟨y, fixed y ya⟩
    · subst y
      exact param.imp fun u h => (edges u v).mpr h
  have codeRange q m F r (code : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω q m F r) : ∃ x, Rd_entry_d x q j :=
    (codes q m F r code).imp fun x h => (edges x q).mpr h
  have hullRange := stacking_covering_local_hull_range_l Z hw trP trN src mid map ωP
    ((edges A E).mpr pred) ((edges C D).mpr row) ((edges L O).mpr order) closed wo codeRange hull seedRange
  refine ⟨j, cut, part, inv, move, bij, iso, edges, restrict, memCut, inverse, fun y yH yLam => ?_⟩
  obtain ⟨x, xLam, xy⟩ := bij.2 y ((memCut y).mpr ⟨yLam, hullRange y yH⟩)
  exact ⟨x, xLam, (inverse x y).mpr xy⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
