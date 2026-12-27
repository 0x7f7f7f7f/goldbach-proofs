import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxCleanBranch

/-! # 从原前缀映射得到的定向系统

原图只需在所选枝的可比指标之间有值。每条带标号箭头逐点读取同一张
原映射。完整一阶初等性通过标签同构搬运。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 旧图的稀疏性只影响转移图的定义域。这里既不扩充旧图，也不使用末端模型。 -/
theoremₛ js_phalanx_clean_labelled_system_l
    {ω a s T Q G E Applied Degree N L D B J : M.Domain}
    (tree : Js_phalanx_tables_d Z a s T Q G E Applied Degree N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (order : Di_order_d B J)
    (readJ : ∀ i j, Rd_entry_d i j J ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T)
    (available : ∀ i j, Rd_entry_d i j J → ∃ f, It_map_d G i j f) :
    ∃ U p H R, It_system_d B J Q G U p H R ∧ Di_elementary_d (kp_pair_l (ZF.modelsKP Z)) ω J U p H R := by
  have stage i (hi : M.mem i s) : ∃ c X S, Rd_entry_d i c Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X S := by
    obtain_dep ⟨c, ic⟩ := (tree.model_domain i).mp hi
    obtain_dep ⟨X, S, model, _⟩ := literal i c ic
    exact ⟨c, X, S, ic, model.1⟩
  have uniqueMap {i j f g : M.Domain} (hf : It_map_d G i j f) (hg : It_map_d G i j g) : f = g := by
    obtain_dep ⟨t, pair, tf⟩ := hf
    obtain_dep ⟨u, tag, ug⟩ := hg
    exact tree.maps.2 t f g tf (kpair_unique_l M Z.1 tag pair ▸ ug)
  have arrow i j x y f (hf : It_map_d G i j f) : It_arrow_d G i j x y ↔ Rd_entry_d x y f :=
    ⟨fun ⟨g, hg, xy⟩ => uniqueMap hg hf ▸ xy, fun xy => ⟨f, hf, xy⟩⟩
  have get {i j f : M.Domain} (hf : It_map_d G i j f) :
      ∃ c X S d Y V, Rd_entry_d i c Q ∧ Rd_entry_d j d Q ∧
        Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X S ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y V ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y f := by
    obtain ⟨hi, hj⟩ := tree.order.bound i j (tree.map_order i j f hf)
    obtain_dep ⟨c, X, S, ic, source⟩ := stage i hi
    obtain_dep ⟨d, Y, V, jd, target⟩ := stage j hj
    exact ⟨c, X, S, d, Y, V, ic, jd, source, target,
      maps.typed i j f c X S d Y V hf ic jd source target⟩
  obtain_dep ⟨Qrange, family⟩ := it_model_family_l (ZF.modelsKP Z) tree.models tree.model_domain
  obtain_dep ⟨U, p, R, tags⟩ := it_tags_l Z B Q
  obtainₛ H, _relation, readH := ⟪u, v ∈ U | ∃ i j x y, KPair_d(u, i, x) ∧ KPair_d(v, j, y) ∧
    It_arrow_d(G, i, j, x, y)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have read u v i j x y (pair : KPair_d M u i x) (tag : KPair_d M v j y) :
      Rd_entry_d u v H ↔ M.mem u U ∧ M.mem v U ∧ It_arrow_d G i j x y := by
    refine (readH u v).trans ⟨?_, fun ⟨hu, hv, xy⟩ => ⟨hu, hv, i, j, x, y, pair, tag, xy⟩⟩
    rintro ⟨hu, hv, i', j', x', y', pair', tag', xy⟩
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair pair'
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag tag'
    exact ⟨hu, hv, xy⟩
  have bound u v (uv : Rd_entry_d u v H) : M.mem u U ∧ M.mem v U :=
    ⟨((readH u v).mp uv).1, ((readH u v).mp uv).2.1⟩
  have forward u v i j (ui : Rd_entry_d u i p) (vj : Rd_entry_d v j p) (uv : Rd_entry_d u v H) :
      Rd_entry_d i j J := by
    obtain_dep ⟨x, pair, _⟩ := tags.label_l ui
    obtain_dep ⟨y, tag, _⟩ := tags.label_l vj
    obtain_dep ⟨f, hf, _⟩ := ((read u v i j x y pair tag).mp uv).2.2
    exact (readJ i j).mpr ⟨(tags.projection.bound_l ui).2, (tags.projection.bound_l vj).2,
      tree.map_order i j f hf⟩
  have system : Di_system_d B J U p H R := by
    refine ⟨order, tags.projection, bound, forward, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      obtain_dep ⟨i, x, hi, pair, hx⟩ := (tags.nodes u).mp hu
      obtain_dep ⟨f, hf⟩ := available i i (order.refl i hi)
      obtain_dep ⟨c, X, S, ic, source⟩ := stage i (tree.order.bound i i (tree.map_order i i f hf)).1
      have emb := maps.typed i i f c X S c X S hf ic ic source source
      obtain_dep ⟨y, hy, xy⟩ := emb.1.1.2.2 x ((ep_at_read_l family ic source.1).mp hx)
      obtain_dep ⟨z, _, yz⟩ := emb.1.1.2.2 y hy
      have fixed := emb.1.1.1.2 x z y (maps.commute i i i f f f hf hf hf x y z xy yz) xy
      have same := emb.1.2 x y y xy (fixed ▸ yz)
      exact (read u u i i x x pair pair).mpr ⟨hu, hu, f, hf, same.symm ▸ xy⟩
    · intro u v w uv vw
      obtain_dep ⟨i, x, hi, pu, _⟩ := (tags.nodes u).mp (bound u v uv).1
      obtain_dep ⟨j, y, _, pv, _⟩ := (tags.nodes v).mp (bound u v uv).2
      obtain_dep ⟨k, z, hk, pw, _⟩ := (tags.nodes w).mp (bound v w vw).2
      obtain_dep ⟨f, hf, xy⟩ := ((read u v i j x y pu pv).mp uv).2.2
      obtain_dep ⟨g, hg, yz⟩ := ((read v w j k y z pv pw).mp vw).2.2
      have ik := tree.order.trans i j k (tree.map_order i j f hf) (tree.map_order j k g hg)
      obtain_dep ⟨h, hh⟩ := available i k ((readJ i k).mpr ⟨hi, hk, ik⟩)
      exact (read u w i k x z pu pw).mpr ⟨(bound u v uv).1, (bound v w vw).2, h, hh,
        maps.commute i j k f g h hf hg hh x y z xy yz⟩
    · intro u i j ui ij
      obtain_dep ⟨x, pu, hx⟩ := tags.label_l ui
      obtain_dep ⟨f, hf⟩ := available i j ij
      obtain_dep ⟨c, X, S, d, Y, V, ic, jd, source, target, emb⟩ := get hf
      obtain_dep ⟨y, hy, xy⟩ := emb.1.1.2.2 x ((ep_at_read_l family ic source.1).mp hx)
      obtain_dep ⟨v, pv⟩ := (kp_pair_l (ZF.modelsKP Z)).total j y
      have hv := (tags.nodes v).mpr ⟨j, y, (order.bound i j ij).2, pv, d, Y, V, jd, target.1, hy⟩
      exact ⟨v, (tags.index v j y pv).mpr hv, (read u v i j x y pu pv).mpr
        ⟨(tags.projection.bound_l ui).1, hv, f, hf, xy⟩⟩
    · intro u v w j vj wj uv uw
      obtain_dep ⟨i, x, _, pu, _⟩ := (tags.nodes u).mp (bound u v uv).1
      obtain_dep ⟨y, pv, _⟩ := tags.label_l vj
      obtain_dep ⟨z, pw, _⟩ := tags.label_l wj
      obtain_dep ⟨f, hf, xy⟩ := ((read u v i j x y pu pv).mp uv).2.2
      obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, emb⟩ := get hf
      have xz := (arrow i j x z f hf).mp ((read u w i j x z pu pw).mp uw).2.2
      have same := emb.1.1.1.2 x y z xy xz
      exact (kp_pair_l (ZF.modelsKP Z)).unique (same ▸ pv) pw
    · intro u v w i ui vi uw vw
      obtain_dep ⟨x, pu, _⟩ := tags.label_l ui
      obtain_dep ⟨y, pv, _⟩ := tags.label_l vi
      obtain_dep ⟨j, z, _, pw, _⟩ := (tags.nodes w).mp (bound u w uw).2
      obtain_dep ⟨f, hf, xz⟩ := ((read u w i j x z pu pw).mp uw).2.2
      obtain_dep ⟨_, _, _, _, _, _, _, _, _, _, emb⟩ := get hf
      have yz := (arrow i j y z f hf).mp ((read v w i j y z pv pw).mp vw).2.2
      have same := emb.1.2 x y z xz yz
      exact (kp_pair_l (ZF.modelsKP Z)).unique (same ▸ pu) pv
    · intro u v uv
      obtain_dep ⟨hu, hv, i, x, y, pu, pv, _⟩ := (tags.relations u v).mp uv
      exact ⟨i, (tags.index u i x pu).mpr hu, (tags.index v i y pv).mpr hv⟩
    · intro u v i w t j ui vi wj tj uw vt
      obtain_dep ⟨x, pu, _⟩ := tags.label_l ui
      obtain_dep ⟨y, pv, _⟩ := tags.label_l vi
      obtain_dep ⟨z, pw, _⟩ := tags.label_l wj
      obtain_dep ⟨k, pt, _⟩ := tags.label_l tj
      obtain_dep ⟨f, hf, xz⟩ := ((read u w i j x z pu pw).mp uw).2.2
      obtain_dep ⟨c, X, S, d, Y, V, ic, jd, source, target, emb⟩ := get hf
      have yk := (arrow i j y k f hf).mp ((read v t i j y k pv pt).mp vt).2.2
      have old : Rd_entry_d u v R ↔ Rd_entry_d x y S := (tags.relation_l pu pv).trans
        ⟨fun h => (ep_rel_read_l family ic source.1).mp h.2.2, fun h =>
          ⟨(tags.projection.bound_l ui).1, (tags.projection.bound_l vi).1,
            (ep_rel_read_l family ic source.1).mpr h⟩⟩
      have next : Rd_entry_d w t R ↔ Rd_entry_d z k V := (tags.relation_l pw pt).trans
        ⟨fun h => (ep_rel_read_l family jd target.1).mp h.2.2, fun h =>
          ⟨(tags.projection.bound_l wj).1, (tags.projection.bound_l tj).1,
            (ep_rel_read_l family jd target.1).mpr h⟩⟩
      exact old.trans ((emb.relation_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega source target xz yk).trans next.symm)
  refine ⟨U, p, H, R, ⟨tags, system, read⟩, ?_⟩
  intro i j c X S d Y V si sj ij
  obtain_dep ⟨f, hf⟩ := available i j ij
  obtain_dep ⟨c₀, X₀, S₀, d₀, Y₀, V₀, ic, jd, source, target, emb⟩ := get hf
  obtain_dep ⟨e, _, he, _, es, _⟩ := it_tag_iso_l Z maps.omega tags family si ic source
  obtain_dep ⟨_, g, _, hg, _, gs⟩ := it_tag_iso_l Z maps.omega tags family sj jd target
  obtain_dep ⟨v, hv, vs⟩ := smap_comp_l (kp_pair_l (ZF.modelsKP Z)) Z he emb
  obtain_dep ⟨w, hw, ws⟩ := smap_comp_l (kp_pair_l (ZF.modelsKP Z)) Z hv hg
  refine ⟨w, hw, fun u t => ⟨?_, ?_⟩⟩
  · intro ut
    obtain_dep ⟨hu, y, huy, hyt⟩ := (ws u t).mp ut
    obtain_dep ⟨_, x, hux, hxy⟩ := (vs u y).mp huy
    obtain ⟨_, pu⟩ := (es u x).mp hux
    obtain ⟨ht, pt⟩ := (gs y t).mp hyt
    exact ⟨hu, ht, (read u t i j x y pu pt).mpr
      ⟨((si.2.1 u).mp hu).1, ((sj.2.1 t).mp ht).1, f, hf, hxy⟩⟩
  · rintro ⟨hu, ht, ut⟩
    obtain_dep ⟨x, pu, _⟩ := tags.label_l ((si.2.1 u).mp hu).2
    obtain_dep ⟨y, pt, _⟩ := tags.label_l ((sj.2.1 t).mp ht).2
    have xy := (arrow i j x y f hf).mp ((read u t i j x y pu pt).mp ut).2.2
    exact (ws u t).mpr ⟨hu, y, (vs u y).mpr ⟨hu, x, (es u x).mpr ⟨hu, pu⟩, xy⟩,
      (gs y t).mpr ⟨ht, pt⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
