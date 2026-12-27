import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxCleanBranchSystem
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxCopyLimit.SpecialPhalanxCopyLimitRows
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxCopyLimit.SpecialPhalanxCopyLimitFactor
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxCopyLimit.SpecialPhalanxCopyLimitProjection
import YesMetaZFC.Model.SetTheory.Relations.Collapse

/-! # 特殊复制树的良基枝回拉

Jensen–Steel 5.16、MSS 3.17。舍去根和有限下降造成的阻断后，从同一原枝
的稀疏图构造规范商。复制树的实际良基极限提供逐代表比较。坍塌后同时
取得原枝的传递极限、全体有效入腿、以及通往复制枝极限的初等嵌入。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 上方已选枝的实际锥覆盖原清洁指标时，原稀疏枝具有实际传递极限。
    每条原入腿与同指标的复制图和上方入腿交换。 -/
theoremₛ js_cover_special_copy_limit_l
    {ω a s T Q G E Applied Degree N L D b Δ
      B' Q' G' F d' Y' S' P' : M.Domain}
    (tree : Js_phalanx_tables_d Z a s T Q G E Applied Degree N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (limit : M.IsLimitOrdinal s) (branch : It_branch_d s T b)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ) (readDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i D)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (copy : Js_cover_copy_rows_d Z ω b Q G Q' G' F)
    (live : ∀ i, Js_phalanx_limit_index_d a b T D i → M.mem i B')
    (upperRows : ∀ i, M.mem i B' → ∃ c X R, Rd_entry_d i c Q' ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S') (upper : It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B' Q' G' d' Y' S' P') :
    ∃ B J A p H R q C V d Y S e r P j,
      (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b T D i) ∧
      (∀ i k, Rd_entry_d i k J ↔ M.mem i B ∧ M.mem k B ∧ Rd_entry_d i k T) ∧
      It_system_d B J Q G A p H R ∧ Di_limit_d A p H R q C V ∧ Di_classes_d A H q ∧
      Wf_rel_d C V ∧ Wc_graph_d C V e ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ M.TransitiveSet Y ∧ Di_limit_d A p H R r Y S ∧ It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d Y S P ∧
      (∀ t y, Rd_entry_d t y r ↔ M.mem t A ∧ ∃ z, Rd_entry_d t z q ∧ Rd_entry_d z y e) ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i B ∧ It_project_d r i f) ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d d' Y Y' j ∧
      ∀ i f u v x x' y y', Rd_entry_d i f P → Rd_entry_d i u F → Rd_entry_d i v P' →
        Rd_entry_d x y f → Rd_entry_d x x' u → Rd_entry_d x' y' v → Rd_entry_d y y' j := by
  obtain_dep ⟨B, J, readB, order, readJ, cofinal, available⟩ :=
    js_phalanx_clean_branch_l Z tree maps limit branch finite readDrop
  have inside i (hi : M.mem i B) : M.mem i b := ((readB i).mp hi).1
  have stages i (hi : M.mem i B) : ∃ c X S, Rd_entry_d i c Q ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) c X S ∧ M.TransitiveSet X := by
    obtain_dep ⟨c, ic⟩ := (tree.model_domain i).mp (branch.subset i (inside i hi))
    obtain_dep ⟨X, S, mx, tx⟩ := literal i c ic
    exact ⟨c, X, S, ic, mx, tx⟩
  have rows i (hi : M.mem i B) : ∃ c X S, Rd_entry_d i c Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X S := by
    obtain_dep ⟨c, X, S, ic, mx, _⟩ := stages i hi
    exact ⟨c, X, S, ic, mx.1⟩
  obtain_dep ⟨A, p, H, R, system, elementary⟩ :=
    js_phalanx_clean_labelled_system_l Z tree maps literal order readJ available
  obtain_dep ⟨U, family⟩ := it_model_family_l (ZF.modelsKP Z) tree.models tree.model_domain
  obtain_dep ⟨i, hi, _⟩ := cofinal a tree.last_root
  obtain_dep ⟨b₀, X, S₀, ib, mx, tx⟩ := stages i hi
  obtain_dep ⟨x, hx⟩ := mx.1.2.1
  obtain_dep ⟨t, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total i x
  have ht := (system.tags.nodes t).mpr ⟨i, x, hi, pair, b₀, X, S₀, ib, mx.1.1, hx⟩
  obtain_dep ⟨q, C, V, quotient, classes⟩ := di_canonical_limit_l (ZF.modelsKP Z) system.system
  obtain_dep ⟨z, hz, _⟩ := quotient.projection.2.1 t ht
  obtain_dep ⟨c, cc⟩ := (kp_pair_l (ZF.modelsKP Z)).total C V
  have model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C V := ⟨cc, ⟨z, hz⟩, quotient.graph, quotient.bounded⟩
  obtain_dep ⟨P₀, composed, readComposed⟩ := copy.limit_legs_l Z inside
    (fun i hi => live i ((readB i).mp hi)) rows upperRows maps.typed upper.toIt_embedding_d
  obtain_dep ⟨g, mapG, law⟩ :=
    js_cover_labelled_factor_l Z maps.omega family rows system elementary quotient model composed
  have upperWF := (it_wf_mem_l (ZF.modelsKP Z) target).read_l (kp_pair_l (ZF.modelsKP Z)) target.1
  have wf : Wf_rel_d C V :=
    wf_of_map_l Z upperWF (fn0_of_function_l (ZF.modelsKP Z) mapG.1.1)
      (fun _ _ _ _ rel uu vv => (mapG.relation_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega model target.1 uu vv).mp rel)
  obtain_dep ⟨f₀, mf₀, _⟩ :=
    js_cover_sparse_stage_project_l Z maps.omega family system elementary quotient model hi ib mx.1
  have ext := mf₀.extensional_l Z maps.omega mx.1 model (rf_ext_mem_l (kp_pair_l (ZF.modelsKP Z)) Z.1 tx mx)
  obtain_dep ⟨Y, e, v, d, S, ty, collapse, bij, native, em, _, inverse, vm⟩ :=
    wc_smaps_l Z maps.omega model wf ext
  obtainₛ r, rf, readR := ⟪e ∘ q⟫ via (fn0_function_l (ZF.modelsKP Z) quotient.projection), em.1.1
  have lim := di_limit_iso_l (ZF.modelsKP Z) quotient bij (fn0_of_function_l (ZF.modelsKP Z) rf) readR native.1.2.2
    (fun _ _ _ _ uu vv => em.relation_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega model native.1 uu vv)
  obtain_dep ⟨P, cone, readP⟩ :=
    js_cover_sparse_limit_projections_l Z maps.omega family rows maps.typed system elementary lim native.1
  obtain_dep ⟨j, jm, readJ'⟩ := smap_comp_l (kp_pair_l (ZF.modelsKP Z)) Z vm mapG
  refine ⟨B, J, A, p, H, R, q, C, V, d, Y, S, e, r, P, j,
    readB, readJ, system, quotient, classes, wf, collapse, bij, native, ty, lim, cone, readR, readP, jm, ?_⟩
  intro i f u v x x' y y' fi ui vi xy xx' x'y'
  obtain ⟨hi, proj⟩ := (readP i f).mp fi
  obtain_dep ⟨t, pair, ty⟩ := (proj.2 x y).mp xy
  obtain_dep ⟨_, z, tz, zy⟩ := (readR t y).mp ty
  obtain_dep ⟨w, iw⟩ := (composed.domain i).mp hi
  obtain_dep ⟨_, u₀, v₀, iu₀, iv₀, comp⟩ := (readComposed i w).mp iw
  have uEq := copy.function.2 i u₀ u iu₀ ui
  have vEq := upper.function.2 i v₀ v iv₀ vi
  subst u₀ v₀
  have xy' := (comp.2 x y').mpr ⟨x', xx', x'y'⟩
  exact (readJ' y y').mpr ⟨em.1.1.output_mem_of_pairMember zy, z, (inverse z y).mpr zy,
    law t i x w z y' pair iw tz xy'⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
