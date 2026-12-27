import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootShift.CoverEarlyRootAtoms
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemAtoms.CoverEarlyRootSkolem
import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemAtoms.CoverEarlyRootSkolemTruth

/-! # 提前根复制中 Skolem 代表的固定支撑原子

所属腿固定原有限幂及原模型内的真值集。施加腿逐点搬运规范项值。
用同一实际真值集判定两侧商中的相等和隶属。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private def Js_skolem_point_d (atom : Pr_name_atom) (A X f g s : M.Domain) : Prop :=
  ∃ x y, M.mem x X ∧ M.mem y X ∧ Rd_entry_d s x f ∧ Rd_entry_d s y g ∧ atom.read_d A x y

private theoremₛ js_skolem_atom_copy_l (atom : Pr_name_atom)
    {A B X Y π D f g f' g' : M.Domain} (map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π X Y)
    (f₀ : Fn0_d D X f) (g₀ : Fn0_d D X g) (f₁ : Fn0_d D Y f') (g₁ : Fn0_d D Y g')
    (fm : ∀ s x y, M.mem s D → Rd_entry_d s x f → Rd_entry_d x y π → Rd_entry_d s y f')
    (gm : ∀ s x y, M.mem s D → Rd_entry_d s x g → Rd_entry_d x y π → Rd_entry_d s y g')
    (preserved : ∀ x y x' y', Rd_entry_d x x' π → Rd_entry_d y y' π →
      (atom.read_d A x y ↔ atom.read_d B x' y')) :
    ∀ s, M.mem s D → (Js_skolem_point_d atom A X f g s ↔ Js_skolem_point_d atom B Y f' g' s) := by
  intro s hs
  obtain_dep ⟨x, xX, sx⟩ := f₀.2.1 s hs
  obtain_dep ⟨y, yX, sy⟩ := g₀.2.1 s hs
  obtain_dep ⟨x', xY, xx⟩ := map.2.2 x xX
  obtain_dep ⟨y', yY, yy⟩ := map.2.2 y yX
  have sx' := fm s x x' hs sx xx
  have sy' := gm s y y' hs sy yy
  constructor
  · rintro ⟨v, w, vX, wX, sv, sw, lit⟩
    have ev := f₀.2.2 s hs v vX x xX sv sx
    have ew := g₀.2.2 s hs w wX y yX sw sy
    exact ⟨x', y', xY, yY, sx', sy', (preserved x y x' y' xx yy).mp (ev ▸ ew ▸ lit)⟩
  · rintro ⟨v, w, vY, wY, sv, sw, lit⟩
    have ev := f₁.2.2 s hs v vY x' xY sv sx'
    have ew := g₁.2.2 s hs w wY y' yY sw sy'
    exact ⟨x, y, xX, yX, sx, sy, (preserved x y x' y' xx yy).mpr (ev ▸ ew ▸ lit)⟩

private theoremₛ js_skolem_filter_test_l {X D U T : M.Domain} {p : M.Domain → Prop}
    (ultra : Sf_ultra_d X D U) (tX : M.mem T X)
    (test : ∀ s, M.mem s T ↔ M.mem s D ∧ p s) :
    M.mem T U ↔ ∃ C, M.mem C U ∧ ∀ s, M.mem s C → p s := by
  refine ⟨fun yes => ⟨T, yes, fun s hs => ((test s).mp hs).2⟩, ?_⟩
  rintro ⟨C, hC, good⟩
  exact ultra.upward C T hC tX (fun s hs => ((test s).mp hs).1)
    (fun s hs => (test s).mpr ⟨ultra.base.bounds C hC s hs, good s hs⟩)

private theoremₛ js_skolem_eq_test_l {A X U f g : M.Domain} :
    (∃ C, M.mem C U ∧ ∀ s, M.mem s C → Js_skolem_point_d .eq A X f g s) ↔ Rp_eq_d X U f g := by
  refine exists_congr fun C => and_congr_right fun _ => forall_congr' fun s => imp_congr_right fun _ => ?_
  exact ⟨fun ⟨x, y, xX, _, sx, sy, eq⟩ => ⟨x, xX, sx, eq.symm ▸ sy⟩,
    fun ⟨x, xX, sx, sy⟩ => ⟨x, x, xX, xX, sx, sy, rfl⟩⟩

private theoremₛ js_skolem_rel_test_l {A X R c U f g : M.Domain} (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) :
    (∃ C, M.mem C U ∧ ∀ s, M.mem s C → Js_skolem_point_d .mem A X f g s) ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U R f g := by
  refine exists_congr fun C => and_congr_right fun _ => forall_congr' fun s => imp_congr_right fun _ => ?_
  exact ⟨fun ⟨x, y, xX, yX, sx, sy, xy⟩ => ⟨x, xX, y, yX, sx, sy, (mx.2 x y).mpr ⟨xX, yX, xy⟩⟩,
    fun ⟨x, xX, y, yX, sx, sy, xy⟩ => ⟨x, y, xX, yX, sx, sy, ((mx.2 x y).mp xy).2.2⟩⟩

/-- 固定同一支撑。两份 Skolem 代表在原施加模型第一投影以上取值也可参与
    复制，因为分离只使用坐标集在投影以下的 κ 编号。 -/
theoremₛ js_cover_early_root_skolem_atoms_l
    {ω κ κ' K K' K₀ K₁ X R Y S N T N' T' c d b b' π σ n D
      L' F F' t t' U V A B α β γ δ L P c₀ d₀ R₀ S₀ ρ
      u₀ u₁ a a' i i' q q' j j' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y π)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X π κ κ')
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ N T) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ N' T')
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T') (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (κfixed : Rd_entry_d κ κ σ) (low : ∀ x, M.mem x κ → Rd_entry_d x x σ)
    (agree : Ea_agree_d ω κ X N) (agree' : Ea_agree_d ω κ Y N')
    (hn : M.mem n ω) (space : Ep_space_d κ n D)
    (fF : Rd_entry_d F F' σ) (tσ : Rd_entry_d t t' σ) (family' : Em_source_d ω κ L' N' F')
    (tU : Rd_entry_d t U F) (tV : Rd_entry_d t' V F')
    (ultra : Sf_ultra_d X D U) (ultra' : Sf_ultra_d Y D V)
    (oa : M.IsOrdinal α) (hx : Ja_value_d A α X) (ob : M.IsOrdinal β) (hy : Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (hl : Ra_order_value_d A γ X L)
    (od : M.IsOrdinal δ) (hp : Ra_order_value_d B δ Y P)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ X A R₀) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d₀ Y B S₀)
    (skolem : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d₀ S₀ π sx.1 sy.1)
    (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c₀ X ρ) (lt : M.mem κ ρ)
    (uu : Rd_entry_d u₀ u₁ π) (aa : Rd_entry_d a a' π) (ii : Rd_entry_d i i' π)
    (qq : Rd_entry_d q q' π) (jj : Rd_entry_d j j' π)
    (ftotal : ∀ s, M.mem s D → ∃ x, M.mem x X ∧ Ra_sw_val_d (ZF.modelsKP Z) A X L u₀ a i s x)
    (gtotal : ∀ s, M.mem s D → ∃ y, M.mem y X ∧ Ra_sw_val_d (ZF.modelsKP Z) A X L u₀ q j s y) :
    ∃ f g f' g', Js_early_root_skolem_graph_d (ZF.modelsKP Z) D A X L u₀ a i f ∧
      Js_early_root_skolem_graph_d (ZF.modelsKP Z) D A X L u₀ q j g ∧
      Js_early_root_skolem_graph_d (ZF.modelsKP Z) D B Y P u₁ a' i' f' ∧
      Js_early_root_skolem_graph_d (ZF.modelsKP Z) D B Y P u₁ q' j' g' ∧
      (Rp_eq_d X U f g ↔ Rp_eq_d Y V f' g') ∧ (Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U R f g ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) Y V S f' g') := by
  obtain_dep ⟨f, f', ff, ff', fm⟩ := js_cover_early_root_skolem_l Z source target mx my root crit
    oa hx ob hy og hl od hp sx sy skolem uu aa ii hn space ftotal
  obtain_dep ⟨g, g', gg, gg', gm⟩ := js_cover_early_root_skolem_l Z source target mx my root crit
    oa hx ob hy og hl od hp sx sy skolem uu qq jj hn space gtotal
  have input {x y : M.Domain} (xy : Rd_entry_d x y π) := root.1.1.input_mem_of_pairMember xy
  have compare (atom : Pr_name_atom)
      (preserved : ∀ x y x' y', Rd_entry_d x x' π → Rd_entry_d y y' π →
        (atom.read_d A x y ↔ atom.read_d B x' y')) :
      (∃ C, M.mem C U ∧ ∀ s, M.mem s C → Js_skolem_point_d atom A X f g s) ↔
      ∃ C, M.mem C V ∧ ∀ s, M.mem s C → Js_skolem_point_d atom B Y f' g' s := by
    obtain_dep ⟨E, eX, spec⟩ := js_cover_early_root_skolem_truth_l Z atom source mx sx projectum lt
      oa hx og hl hn space (input uu) (input aa) (input ii) (input qq) (input jj)
    have test s : M.mem s E ↔ M.mem s D ∧ Js_skolem_point_d atom A X f g s := by
      refine (spec s).trans (and_congr_right fun hs => ⟨?_, ?_⟩)
      · rintro ⟨x, y, xX, yX, fx, gy, lit⟩
        exact ⟨x, y, xX, yX, (ff.value s x).mpr ⟨hs, xX, fx⟩, (gg.value s y).mpr ⟨hs, yX, gy⟩, lit⟩
      · rintro ⟨x, y, xX, yX, fx, gy, lit⟩
        exact ⟨x, y, xX, yX, ((ff.value s x).mp fx).2.2, ((gg.value s y).mp gy).2.2, lit⟩
    have sub : M.MemberSubset E D := fun s hs => ((test s).mp hs).1
    have eN := (agree n D E hn space sub).mp eX
    obtain_dep ⟨fixed, measure⟩ := js_cover_early_root_measure_l Z owner owner' mn mn' map κfixed low
      hn space fF tσ family' tU tV eN sub
    have eY := (agree' n D E hn space sub).mpr (map.1.1.output_mem_of_pairMember fixed)
    have point := js_skolem_atom_copy_l Z atom root.1.1 ff.function gg.function ff'.function gg'.function
      fm gm preserved
    have test' s := (test s).trans (and_congr_right fun hs => point s hs)
    exact (js_skolem_filter_test_l ultra eX test).symm.trans
      (measure.trans (js_skolem_filter_test_l ultra' eY test'))
  have eq := compare .eq fun x y x' y' xx yy =>
    ⟨fun e => root.1.1.1.2 x x' y' xx (e.symm ▸ yy), fun e => root.1.2 x y y' (e ▸ xx) yy⟩
  have mem := compare .mem fun _ _ _ _ xx yy => Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega mx my root xx yy
  exact ⟨f, g, f', g', ff, gg, ff', gg',
    js_skolem_eq_test_l.symm.trans (eq.trans js_skolem_eq_test_l),
    (js_skolem_rel_test_l Z mx).symm.trans (mem.trans (js_skolem_rel_test_l Z my))⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
