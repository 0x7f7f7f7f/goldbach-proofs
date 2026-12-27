import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootShift.CoverEarlyRootAtoms
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemCommonSupport.CoverEarlyRootSkolemReindex
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemCommonSupport.CoverEarlyRootSkolemReindexTruth

/-! # 不同支撑的 Skolem 代表原子比较

沿两条投影复合实际函数图。用源第一投影下的一份真值集，判定两个
扩张子分量上的几乎处处相等与隶属。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private def Js_reindex_point_d (atom : Pr_name_atom) (A X f g s : M.Domain) : Prop :=
  ∃ x y, M.mem x X ∧ M.mem y X ∧ Rd_entry_d s x f ∧ Rd_entry_d s y g ∧ atom.read_d A x y

private theoremₛ js_reindex_point_image_l (atom : Pr_name_atom)
    {A B X Y D π f g f' g' : M.Domain}
    (map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π X Y)
    (ff : Fn0_d D X f) (gg : Fn0_d D X g) (ff' : Fn0_d D Y f') (gg' : Fn0_d D Y g')
    (fm : ∀ s x y, M.mem s D → Rd_entry_d s x f → Rd_entry_d x y π → Rd_entry_d s y f')
    (gm : ∀ s x y, M.mem s D → Rd_entry_d s x g → Rd_entry_d x y π → Rd_entry_d s y g')
    (preserved : ∀ x y x' y', Rd_entry_d x x' π → Rd_entry_d y y' π →
      (atom.read_d A x y ↔ atom.read_d B x' y')) :
    ∀ s, M.mem s D → (Js_reindex_point_d atom A X f g s ↔ Js_reindex_point_d atom B Y f' g' s) := by
  intro s hs
  obtain_dep ⟨x, xX, sx⟩ := ff.2.1 s hs
  obtain_dep ⟨y, yX, sy⟩ := gg.2.1 s hs
  obtain_dep ⟨x', xY, xx⟩ := map.2.2 x xX
  obtain_dep ⟨y', yY, yy⟩ := map.2.2 y yX
  have sx' := fm s x x' hs sx xx
  have sy' := gm s y y' hs sy yy
  constructor
  · rintro ⟨v, w, vX, wX, sv, sw, lit⟩
    have ev := ff.2.2 s hs v vX x xX sv sx
    have ew := gg.2.2 s hs w wX y yX sw sy
    exact ⟨x', y', xY, yY, sx', sy', (preserved x y x' y' xx yy).mp (ev ▸ ew ▸ lit)⟩
  · rintro ⟨v, w, vY, wY, sv, sw, lit⟩
    have ev := ff'.2.2 s hs v vY x' xY sv sx'
    have ew := gg'.2.2 s hs w wY y' yY sw sy'
    exact ⟨x, y, xX, yX, sx, sy, (preserved x y x' y' xx yy).mpr (ev ▸ ew ▸ lit)⟩

private theoremₛ js_reindex_filter_test_l {X D U T : M.Domain} {P : M.Domain → Prop}
    (ultra : Sf_ultra_d X D U) (tX : M.mem T X)
    (test : ∀ s, M.mem s T ↔ M.mem s D ∧ P s) :
    M.mem T U ↔ ∃ C, M.mem C U ∧ ∀ s, M.mem s C → P s := by
  refine ⟨fun yes => ⟨T, yes, fun s hs => ((test s).mp hs).2⟩, ?_⟩
  rintro ⟨C, hC, good⟩
  exact ultra.upward C T hC tX (fun s hs => ((test s).mp hs).1)
    (fun s hs => (test s).mpr ⟨ultra.base.bounds C hC s hs, good s hs⟩)

private theoremₛ js_reindex_eq_test_l {A X U f g : M.Domain} :
    (∃ C, M.mem C U ∧ ∀ s, M.mem s C → Js_reindex_point_d .eq A X f g s) ↔ Rp_eq_d X U f g := by
  refine exists_congr fun C => and_congr_right fun _ => forall_congr' fun s => imp_congr_right fun _ => ?_
  exact ⟨fun ⟨x, y, xX, _, sx, sy, eq⟩ => ⟨x, xX, sx, eq.symm ▸ sy⟩,
    fun ⟨x, xX, sx, sy⟩ => ⟨x, x, xX, xX, sx, sy, rfl⟩⟩

private theoremₛ js_reindex_rel_test_l {A X R c U f g : M.Domain} (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) :
    (∃ C, M.mem C U ∧ ∀ s, M.mem s C → Js_reindex_point_d .mem A X f g s) ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U R f g := by
  refine exists_congr fun C => and_congr_right fun _ => forall_congr' fun s => imp_congr_right fun _ => ?_
  exact ⟨fun ⟨x, y, xX, yX, sx, sy, xy⟩ => ⟨x, xX, y, yX, sx, sy, (mx.2 x y).mpr ⟨xX, yX, xy⟩⟩,
    fun ⟨x, xX, y, yX, sx, sy, xy⟩ => ⟨x, y, xX, yX, sx, sy, ((mx.2 x y).mp xy).2.2⟩⟩

/-- 分量测度取在同一共同支撑上。两份原 Skolem 图可在背景中给出，
    分离使用源内坐标投影和源内名字参数。 -/
theoremₛ js_cover_early_root_skolem_reindex_atoms_l
    {ω κ K K₀ K₁ X R Y S N T N' T' c d b b' π σ m n l D E Q r t
      L' F F' v v' U V A α γ L c₀ R₀ ρ u₀ a i h j f g f' g' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ N' T')
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T') (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (κfixed : Rd_entry_d κ κ σ) (low : ∀ x, M.mem x κ → Rd_entry_d x x σ)
    (agree : Ea_agree_d ω κ X N) (agree' : Ea_agree_d ω κ Y N')
    (hm : M.mem m ω) (hn : M.mem n ω) (hl : M.mem l ω)
    (ds : Ep_space_d κ m D) (es : Ep_space_d κ n E) (qs : Ep_space_d κ l Q)
    (rr : Fn0_d m l r) (tt : Fn0_d n l t)
    (fF : Rd_entry_d F F' σ) (vσ : Rd_entry_d v v' σ) (family' : Em_source_d ω κ L' N' F')
    (vU : Rd_entry_d v U F) (vV : Rd_entry_d v' V F')
    (ultra : Sf_ultra_d X Q U) (ultra' : Sf_ultra_d Y Q V)
    (oa : M.IsOrdinal α) (hx : Ja_value_d A α X) (og : M.IsOrdinal γ) (order : Ra_order_value_d A γ X L)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ X A R₀) (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c₀ X ρ) (lt : M.mem κ ρ)
    (uX : M.mem u₀ X) (aX : M.mem a X) (iX : M.mem i X) (hX : M.mem h X) (jX : M.mem j X)
    (ff : Js_early_root_skolem_graph_d (ZF.modelsKP Z) D A X L u₀ a i f)
    (gg : Js_early_root_skolem_graph_d (ZF.modelsKP Z) E A X L u₀ h j g)
    (ff' : Fn0_d D Y f') (gg' : Fn0_d E Y g')
    (fm : ∀ s x y, M.mem s D → Rd_entry_d s x f → Rd_entry_d x y π → Rd_entry_d s y f')
    (gm : ∀ s x y, M.mem s E → Rd_entry_d s x g → Rd_entry_d x y π → Rd_entry_d s y g') :
    ∃ k h₀ k' h₀', Ep_pull_d κ X m l r f k ∧ Ep_pull_d κ X n l t g h₀ ∧
      Ep_pull_d κ Y m l r f' k' ∧ Ep_pull_d κ Y n l t g' h₀' ∧
      (Rp_eq_d X U k h₀ ↔ Rp_eq_d Y V k' h₀') ∧ (Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U R k h₀ ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) Y V S k' h₀') := by
  obtain_dep ⟨p, k, k', pX, fp, c₁, c₁', pull₁, pull₁', move₁⟩ :=
    js_cover_early_root_skolem_pull_l Z source hm hl rr ds qs ff.function ff' fm
  obtain_dep ⟨q, h₀, h₀', qX, fq, c₂, c₂', pull₂, pull₂', move₂⟩ :=
    js_cover_early_root_skolem_pull_l Z source hn hl tt es qs gg.function gg' gm
  have compare (atom : Pr_name_atom)
      (preserved : ∀ x y x' y', Rd_entry_d x x' π → Rd_entry_d y y' π →
        (atom.read_d A x y ↔ atom.read_d A x' y')) :
      (∃ C, M.mem C U ∧ ∀ s, M.mem s C → Js_reindex_point_d atom A X k h₀ s) ↔
      ∃ C, M.mem C V ∧ ∀ s, M.mem s C → Js_reindex_point_d atom A Y k' h₀' s := by
    obtain_dep ⟨H, hHX, spec⟩ := js_cover_early_root_skolem_reindex_truth_l Z atom source mx sx projectum lt
      oa hx og order hl qs uX aX iX hX jX pX qX
    have test s : M.mem s H ↔ M.mem s Q ∧ Js_reindex_point_d atom A X k h₀ s := by
      refine (spec s).trans (and_congr_right fun hs => ⟨?_, ?_⟩)
      · rintro ⟨x₀, y₀, x, y, sx₀, sy₀, xX, yX, fx, gy, lit⟩
        have fx' := (ff.value x₀ x).mpr ⟨(fp.bound_l sx₀).2, xX, fx⟩
        have gy' := (gg.value y₀ y).mpr ⟨(fq.bound_l sy₀).2, yX, gy⟩
        exact ⟨x, y, xX, yX, (c₁.value_l fp ff.function sx₀).mpr fx',
          (c₂.value_l fq gg.function sy₀).mpr gy', lit⟩
      · rintro ⟨x, y, xX, yX, sx, sy, lit⟩
        obtain_dep ⟨x₀, _, sx₀⟩ := fp.2.1 s hs
        obtain_dep ⟨y₀, _, sy₀⟩ := fq.2.1 s hs
        have fx := (ff.value x₀ x).mp ((c₁.value_l fp ff.function sx₀).mp sx)
        have gy := (gg.value y₀ y).mp ((c₂.value_l fq gg.function sy₀).mp sy)
        exact ⟨x₀, y₀, x, y, sx₀, sy₀, xX, yX, fx.2.2, gy.2.2, lit⟩
    have sub : M.MemberSubset H Q := fun s hs => ((test s).mp hs).1
    have hN := (agree l Q H hl qs sub).mp hHX
    obtain_dep ⟨fixed, measure⟩ := js_cover_early_root_measure_l Z owner owner' mn mn' map κfixed low
      hl qs fF vσ family' vU vV hN sub
    have hY := (agree' l Q H hl qs sub).mpr (map.1.1.output_mem_of_pairMember fixed)
    have point := js_reindex_point_image_l Z atom root.1.1 c₁.1 c₂.1 c₁'.1 c₂'.1 move₁ move₂ preserved
    have test' s := (test s).trans (and_congr_right fun hs => point s hs)
    exact (js_reindex_filter_test_l ultra hHX test).symm.trans (measure.trans (js_reindex_filter_test_l ultra' hY test'))
  have eq := compare .eq fun x y x' y' xx yy =>
    ⟨fun e => root.1.1.1.2 x x' y' xx (e.symm ▸ yy), fun e => root.1.2 x y y' (e ▸ xx) yy⟩
  have mem := compare .mem fun _ _ _ _ xx yy => Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega mx my root xx yy
  exact ⟨k, h₀, k', h₀', pull₁, pull₂, pull₁', pull₂',
    js_reindex_eq_test_l.symm.trans (eq.trans js_reindex_eq_test_l),
    (js_reindex_rel_test_l Z mx).symm.trans (mem.trans (js_reindex_rel_test_l Z my))⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
