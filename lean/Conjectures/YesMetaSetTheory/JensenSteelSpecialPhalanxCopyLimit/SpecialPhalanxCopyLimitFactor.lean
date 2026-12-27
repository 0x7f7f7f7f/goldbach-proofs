import YesMetaZFC.SetTheory.LargeCardinal.Iteration.ReturnFactor

/-! # 原稀疏枝规范商的实际初等因子

原树只在所取清洁指标之间有过渡图。逐代表的复合用同一张原稀疏图，
再沿原有的定向极限泛性质下降。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 不要求源映射图在根间或落点之间有值，初等锥的值在实际商代表上确定。 -/
theoremₛ js_cover_labelled_factor_l
    {ω B J Q G A p H R q c C V d Y W P D F : M.Domain}
    (hω : M.IsOmega ω) (family : Fn0_d D F Q)
    (stageRows : ∀ i, M.mem i B → ∃ a X S, Rd_entry_d i a Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) a X S)
    (system : It_system_d B J Q G A p H R) (elementary : Di_elementary_d (kp_pair_l (ZF.modelsKP Z)) ω J A p H R)
    (limit : Di_limit_d A p H R q C V) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C V)
    (maps : It_embedding_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d Y W P) :
    ∃ e, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d C Y e ∧ ∀ a i x f z y, KPair_d M a i x → Rd_entry_d i f P →
      Rd_entry_d a z q → Rd_entry_d x y f → Rd_entry_d z y e := by
  have rowMap i f (hf : Rd_entry_d i f P) : ∃ b X S, Rd_entry_d i b Q ∧
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) b X S ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b d X Y f := by
    obtain_dep ⟨b, X, S, hb, mx⟩ := stageRows i ((maps.domain i).mpr ⟨f, hf⟩)
    exact ⟨b, X, S, hb, mx, maps.elementary i f b X S hf hb mx⟩
  obtainₛ v, hv, read := ⟪a ∈ A ↦ y ∈ Y | It_value_d(P, a, y)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro a ha
    obtain_dep ⟨i, x, hi, pair, hx⟩ := (system.tags.nodes a).mp ha
    obtain_dep ⟨f, hf⟩ := (maps.domain i).mp hi
    obtain_dep ⟨b, X, S, hb, mx, hfmap⟩ := rowMap i f hf
    obtain_dep ⟨y, _, xy⟩ := hfmap.1.1.2.2 x ((ep_at_read_l family hb mx.1).mp hx)
    exact ⟨y, i, x, f, pair, hf, xy⟩
  case unique =>
    intro a _ y z old new
    obtain_dep ⟨i, x, f, oldTag, hf, xy⟩ := old
    obtain_dep ⟨j, w, g, newTag, hg, wz⟩ := new
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M oldTag newTag
    have eq := maps.function.2 i g f hg hf
    obtain_dep ⟨_, _, _, _, _, map⟩ := rowMap i f hf
    exact map.1.1.1.2 x y z xy (eq ▸ wz)
  case bound =>
    intro a y _ hy
    obtain_dep ⟨i, x, f, _, hf, xy⟩ := hy
    obtain_dep ⟨_, _, _, _, _, map⟩ := rowMap i f hf
    exact map.1.1.output_mem_of_pairMember xy
  have comm a b y z (ab : Rd_entry_d a b H) (ay : Rd_entry_d a y v)
      (bz : Rd_entry_d b z v) : y = z := by
    obtain_dep ⟨i, x, f, pair, hf, xy⟩ := ((read a y).mp ay).2
    obtain_dep ⟨j, w, g, tag, hg, wz⟩ := ((read b z).mp bz).2
    obtain_dep ⟨k, hk, xw⟩ := ((system.arrows a b i j x w pair tag).mp ab).2.2
    obtain_dep ⟨_, _, _, _, _, map⟩ := rowMap i f hf
    exact map.1.1.1.2 x y z xy (maps.commute i j k f g hk hf hg x w z xw wz)
  have fibres i b X S (stage : Di_stage_d (kp_pair_l (ZF.modelsKP Z)) A p R i b X S) :
      ∃ f, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b d X Y f ∧
        ∀ a y, Rd_entry_d a y f ↔ M.mem a X ∧ Rd_entry_d a y v := by
    obtain_dep ⟨a, ha⟩ := stage.1.2.1
    have hi := (system.tags.projection.bound_l ((stage.2.1 a).mp ha).2).2
    obtain_dep ⟨f, hf⟩ := (maps.domain i).mp hi
    obtain_dep ⟨b₀, X₀, S₀, hb, mx, map⟩ := rowMap i f hf
    obtain_dep ⟨t, _, ht, _, ts, _⟩ := it_tag_iso_l Z hω system.tags family stage hb mx
    obtain_dep ⟨g, hg, readG⟩ := smap_comp_l (kp_pair_l (ZF.modelsKP Z)) Z ht map
    refine ⟨g, hg, fun a y => ⟨?_, ?_⟩⟩
    · intro ay
      obtain_dep ⟨ha, x, ax, xy⟩ := (readG a y).mp ay
      exact ⟨ha, (read a y).mpr ⟨((stage.2.1 a).mp ha).1, i, x, f, ((ts a x).mp ax).2, hf, xy⟩⟩
    · rintro ⟨ha, ay⟩
      obtain_dep ⟨_, j, x, g, pair, hg, xy⟩ := (read a y).mp ay
      obtain_dep ⟨x', pair', _⟩ := system.tags.label_l ((stage.2.1 a).mp ha).2
      obtain ⟨ej, ex⟩ := kpair_injective_l M pair pair'
      subst j x
      have eq := maps.function.2 i g f hg hf
      exact (readG a y).mpr ⟨ha, x', (ts a x').mpr ⟨ha, pair'⟩, eq ▸ xy⟩
  obtain_dep ⟨e, he, law, _⟩ :=
    di_factor_elementary_l Z hω system.system limit elementary model maps.model
      (fn0_of_function_l (ZF.modelsKP Z) hv) comm fibres
  exact ⟨e, he, fun a i x f z y pair hf az xy =>
    law a z y az ((read a y).mpr ⟨(limit.projection.bound_l az).1, i, x, f, pair, hf, xy⟩)⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
