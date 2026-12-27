import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail

/-! # 原稀疏枝的实际极限入腿

在对象模型中逐行取同一代表投影的去标签图，得到全部清洁指标的初等入腿
以及实际覆盖。跨根和跨下降的箭头仍由原稀疏表排除。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 给定原标签系统和同一极限投影，构造一条实际去标签入腿。 -/
theoremₛ js_cover_sparse_stage_project_l
    {ω B J Q G A p H R q c C V D F i b X S : M.Domain}
    (hω : M.IsOmega ω) (family : Fn0_d D F Q)
    (system : It_system_d B J Q G A p H R) (elementary : Di_elementary_d (kp_pair_l (ZF.modelsKP Z)) ω J A p H R)
    (limit : Di_limit_d A p H R q C V) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C V)
    (hi : M.mem i B) (hb : Rd_entry_d i b Q) (mx : Smdl_d (kp_pair_l (ZF.modelsKP Z)) b X S) :
    ∃ f, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b c X C f ∧ It_project_d q i f := by
  obtain_dep ⟨x, hx⟩ := mx.2.1
  obtain_dep ⟨a, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total i x
  have ha := (system.tags.nodes a).mpr ⟨i, x, hi, pair, b, X, S, hb, mx.1, hx⟩
  obtain_dep ⟨d, Y, W, stage⟩ :=
    di_stage_exists_l Z system.system ((system.tags.index a i x pair).mpr ha)
  obtain_dep ⟨_, t, _, ht, _, readT⟩ := it_tag_iso_l Z hω system.tags family stage hb mx
  obtain_dep ⟨v, hv, readV⟩ := di_elementary_limit_l Z hω system.system limit elementary stage model
  obtain_dep ⟨f, hf, readF⟩ := smap_comp_l (kp_pair_l (ZF.modelsKP Z)) Z ht hv
  refine ⟨f, hf, hf.1.1.1.1, fun z y => ⟨?_, ?_⟩⟩
  · intro zy
    obtain_dep ⟨_, a, za, ay⟩ := (readF z y).mp zy
    exact ⟨a, ((readT z a).mp za).2, ((readV a y).mp ay).2⟩
  · rintro ⟨a, pair, ay⟩
    have ha := (limit.projection.bound_l ay).1
    have haY := (stage.2.1 a).mpr ⟨ha, (system.tags.index a i z pair).mpr ha⟩
    have hz := (ep_at_read_l family hb mx.1).mp (system.tags.at_l ha pair)
    exact (readF z y).mpr ⟨hz, a, (readT z a).mpr ⟨haY, pair⟩, (readV a y).mpr ⟨haY, ay⟩⟩

/-- 原极限的投影表是集合，其交换和满覆盖均回读原代表。 -/
theoremₛ js_cover_sparse_limit_projections_l
    {ω B J Q G A p H R q c C V D F : M.Domain}
    (hω : M.IsOmega ω) (family : Fn0_d D F Q)
    (stageRows : ∀ i, M.mem i B → ∃ b X S, Rd_entry_d i b Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) b X S)
    (oldMaps : ∀ i j f b X S e W U, It_map_d G i j f → Rd_entry_d i b Q → Rd_entry_d j e Q →
      Smdl_d (kp_pair_l (ZF.modelsKP Z)) b X S → Smdl_d (kp_pair_l (ZF.modelsKP Z)) e W U → Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b e X W f)
    (system : It_system_d B J Q G A p H R) (elementary : Di_elementary_d (kp_pair_l (ZF.modelsKP Z)) ω J A p H R)
    (limit : Di_limit_d A p H R q C V) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C V) :
    ∃ P, It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G c C V P ∧
      ∀ i f, Rd_entry_d i f P ↔ M.mem i B ∧ It_project_d q i f := by
  obtain_dep ⟨P, pf, pd, read⟩ := it_projects_l Z (B := B) (r := q) (by
    intro i hi
    obtain_dep ⟨b, X, S, ib, mx⟩ := stageRows i hi
    obtain_dep ⟨f, _, proj⟩ :=
      js_cover_sparse_stage_project_l Z hω family system elementary limit model hi ib mx
    exact ⟨f, proj⟩)
  refine ⟨P, ⟨⟨model, pf, pd, ?_, ?_⟩, ?_⟩, read⟩
  · intro i f b X S hf ib mx
    obtain ⟨hi, project⟩ := (read i f).mp hf
    obtain_dep ⟨g, map, other⟩ :=
      js_cover_sparse_stage_project_l Z hω family system elementary limit model hi ib mx
    exact other.unique_l Z.1 project ▸ map
  · intro i j f u v edge hu hv x y z xy yz
    obtain ⟨hi, projI⟩ := (read i u).mp hu
    obtain ⟨hj, projJ⟩ := (read j v).mp hv
    obtain_dep ⟨b, X, S, ib, mx⟩ := stageRows i hi
    obtain_dep ⟨e, W, U, je, mw⟩ := stageRows j hj
    obtain_dep ⟨t, tag, tz⟩ := (projJ.2 y z).mp yz
    obtain_dep ⟨a, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total i x
    have hx := (oldMaps i j f b X S e W U edge ib je mx mw).1.1.input_mem_of_pairMember xy
    have ha := (system.tags.nodes a).mpr ⟨i, x, hi, pair, b, X, S, ib, mx.1, hx⟩
    have atTag := (system.arrows a t i j x y pair tag).mpr ⟨ha, (limit.projection.bound_l tz).1, f, edge, xy⟩
    obtain_dep ⟨z', _, az'⟩ := limit.projection.2.1 a ha
    have same := Di_limit_d.commute_l system.system limit atTag az' tz
    exact (projI.2 x z).mpr ⟨a, pair, same ▸ az'⟩
  · intro y hy
    obtain_dep ⟨a, ay⟩ := (limit.range y).mp hy
    obtain_dep ⟨i, x, hi, pair, _⟩ := (system.tags.nodes a).mp (limit.projection.bound_l ay).1
    obtain_dep ⟨f, hf⟩ := (pd i).mp hi
    exact ⟨i, f, x, hf, (((read i f).mp hf).2.2 x y).mpr ⟨a, pair, ay⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
