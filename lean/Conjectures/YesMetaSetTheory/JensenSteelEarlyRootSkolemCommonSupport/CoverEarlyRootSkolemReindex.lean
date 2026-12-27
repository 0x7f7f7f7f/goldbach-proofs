import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemAtoms.CoverEarlyRootSkolem
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Ultrapower

/-! # 提前根复制的 Skolem 代表拉回

原支撑和共同支撑之间的索引图给出实际坐标投影。两侧用同一投影
构造函数图，原代表逐点沿根图搬运的方程随复合保持。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在共用的有限 κ 幂上同时拉回一份原代表和它的复制代表。 -/
theoremₛ js_cover_early_root_skolem_pull_l
    {ω κ K X R Y π m n r D E f f' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (hm : M.mem m ω) (hn : M.mem n ω) (hr : Fn0_d m n r)
    (ds : Ep_space_d κ m D) (es : Ep_space_d κ n E)
    (ff : Fn0_d D X f) (ff' : Fn0_d D Y f')
    (move : ∀ s x y, M.mem s D → Rd_entry_d s x f → Rd_entry_d x y π → Rd_entry_d s y f') :
    ∃ p g g', M.mem p X ∧ Fn0_d E D p ∧
      Cp0_d E D X p f g ∧ Cp0_d E D Y p f' g' ∧
      Ep_pull_d κ X m n r f g ∧ Ep_pull_d κ Y m n r f' g' ∧
      ∀ s x y, M.mem s E → Rd_entry_d s x g → Rd_entry_d x y π → Rd_entry_d s y g' := by
  obtain_dep ⟨p, pX, fp, rows⟩ := source.projection_l Z hm hn hr ds es
  obtain_dep ⟨g, comp⟩ := cp0_exists_l (ZF.modelsKP Z) fp ff
  obtain_dep ⟨g', comp'⟩ := cp0_exists_l (ZF.modelsKP Z) fp ff'
  refine ⟨p, g, g', pX, fp, comp, comp',
    ep_pull_of_comp_l ds es fp ff rows comp, ep_pull_of_comp_l ds es fp ff' rows comp', ?_⟩
  intro s x y hs sx xy
  obtain_dep ⟨v, hv, sv⟩ := fp.2.1 s hs
  exact (comp'.value_l fp ff' sv).mpr (move v x y hv ((comp.value_l fp ff sv).mp sx) xy)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
