import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootShift.CoverEarlyRootRepresentative
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemImage
import YesMetaZFC.Tactic.Witness.Maps

/-! # 提前根复制的 Skolem 代表

有限临界点列在根图下逐点固定。把源项在原坐标上的取值收成一张
函数图，再与根图复合。目标图仍定义在原有限幂上，并逐点读取
搬运后的代码、默认值与返回槽。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原有限幂上由一份规范 Skolem 名字给出的实际函数及其行方程。 -/
structure Js_early_root_skolem_graph_d (k : M.Models KP) (D A X L u₀ a i f : M.Domain) : Prop where
  function : Fn0_d D X f
  value : ∀ s x, Rd_entry_d s x f ↔ M.mem s D ∧ M.mem x X ∧ Ra_sw_val_d k A X L u₀ a i s x

private theoremₛ js_cover_skolem_graph_l {A X L γ u₀ a i D : M.Domain}
    (og : M.IsOrdinal γ) (hl : Ra_order_value_d A γ X L)
    (total : ∀ s, M.mem s D → ∃ x, M.mem x X ∧ Ra_sw_val_d (ZF.modelsKP Z) A X L u₀ a i s x) :
    ∃ f, Js_early_root_skolem_graph_d (ZF.modelsKP Z) D A X L u₀ a i f := by
  let k := ZF.modelsKP Z
  have order := (ra_order_coherence_l (ZF.models_kpi_l Z) og hl).2.1
  obtainₛ f, fn, rows := ⟪s ∈ D ↦ x ∈ X | x ∈ X ∧ Ra_sw_val_d(A, X, L, u₀, a, i, s, x)⟫ using (kp_pair_l (ZF.modelsKP Z))
  try (case total => exact total)
  case unique =>
    intro s _ x y hx hy
    exact hx.2.unique_l hy.2 order
  try (case bound => exact fun _ _ _ h => h.1)
  exact ⟨f, ⟨fn0_of_function_l (ZF.modelsKP Z) fn, rows⟩⟩

/-- 取值图在背景中存在。施加腿只搬运项参数及各点取值，
    其目标代表仍取原有限 κ 幂为定义域。 -/
theoremₛ js_cover_early_root_skolem_l
    {ω κ K K' X R Y S c d π A B α β γ δ L P c₀ d₀ R₀ S₀
      u₀ u₁ a a' i i' n D : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    {κ' : M.Domain} (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (oa : M.IsOrdinal α) (hx : Ja_value_d A α X) (ob : M.IsOrdinal β) (hy : Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (hl : Ra_order_value_d A γ X L)
    (od : M.IsOrdinal δ) (hp : Ra_order_value_d B δ Y P)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ X A R₀) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d₀ Y B S₀)
    (skolem : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d₀ S₀ π sx.1 sy.1)
    (uu : Rd_entry_d u₀ u₁ π) (aa : Rd_entry_d a a' π) (ii : Rd_entry_d i i' π)
    (hn : M.mem n ω) (space : Ep_space_d κ n D)
    (total : ∀ s, M.mem s D → ∃ x, M.mem x X ∧ Ra_sw_val_d (ZF.modelsKP Z) A X L u₀ a i s x) :
    ∃ f g, Js_early_root_skolem_graph_d (ZF.modelsKP Z) D A X L u₀ a i f ∧
      Js_early_root_skolem_graph_d (ZF.modelsKP Z) D B Y P u₁ a' i' g ∧
      ∀ s x y, M.mem s D → Rd_entry_d s x f → Rd_entry_d x y π → Rd_entry_d s y g := by
  obtain_dep ⟨f, ff⟩ := js_cover_skolem_graph_l Z og hl total
  have image := root.1.1
  obtainₛ g, gf, gRows := ⟪π ∘ f⟫ using (kp_pair_l (ZF.modelsKP Z)) via fn0_function_l (ZF.modelsKP Z) ff.function, image
  have move s (hs : M.mem s D) := skolem.sw_graph_l Z oa hx ob hy og hl od hp sx sy uu aa ii
    (js_cover_fixed_critical_tuple_l Z source target mx my root crit.image crit.fixed hn space hs)
  refine ⟨f, g, ff, ⟨fn0_of_function_l (ZF.modelsKP Z) gf, ?_⟩, fun s x y hs fx xy =>
    (gRows s y).mpr ⟨hs, x, fx, xy⟩⟩
  intro s y
  constructor
  · intro sy
    obtain_dep ⟨hs, x, fx, xy⟩ := (gRows s y).mp sy
    exact ⟨hs, gf.output_mem_of_pairMember sy, ((move s hs).1 x y xy).mp ((ff.value s x).mp fx).2.2⟩
  · rintro ⟨hs, yY, value⟩
    obtain_dep ⟨x, xy, val⟩ := (move s hs).2 y yY value
    exact (gRows s y).mpr ⟨hs, x, (ff.value s x).mpr ⟨hs, image.input_mem_of_pairMember xy, val⟩, xy⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
