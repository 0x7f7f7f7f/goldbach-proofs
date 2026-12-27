import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxCleanBranchSystem
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail
import YesMetaZFC.SetTheory.Collapse.RelationBounded
import YesMetaZFC.Model.SetTheory.Internal.Extensionality

/-! # 从原 phalanx 枝构造传递极限

Jensen–Steel 4.8 的非根极限步与 CMIP 6.6(4)。规范商对同一张稀疏
原图构造。商的外延性沿一条规范初等图搬运。坍塌与商投影复合后，
逐标签生成原入腿的整列，覆盖见证由商代表提供。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_phalanx_clean_stage_leg_l
    {ω B J Q G U p H R q c C V i d X S α F : M.Domain}
    (hω : M.IsOmega ω) (family : Fn0_d α F Q)
    (system : It_system_d B J Q G U p H R) (elementary : Di_elementary_d (kp_pair_l (ZF.modelsKP Z)) ω J U p H R)
    (quotient : Di_limit_d U p H R q C V) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C V)
    (hi : M.mem i B) (id : Rd_entry_d i d Q) (source : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d X S) :
    ∃ j, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d c X C j ∧
      ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ ∃ u, KPair_d M u i x ∧ Rd_entry_d u y q := by
  obtain_dep ⟨x, hx⟩ := source.2.1
  obtain_dep ⟨u, pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total i x
  have hu := (system.tags.nodes u).mpr ⟨i, x, hi, pair, d, X, S, id, source.1, hx⟩
  obtain_dep ⟨d', Y, W, tagged⟩ :=
    di_stage_exists_l Z system.system ((system.tags.index u i x pair).mpr hu)
  obtain_dep ⟨_, g, _, hg, _, gs⟩ := it_tag_iso_l Z hω system.tags family tagged id source
  obtain_dep ⟨e, he, es⟩ := di_elementary_limit_l Z hω system.system quotient elementary tagged model
  obtain_dep ⟨j, hj, js⟩ := smap_comp_l (kp_pair_l (ZF.modelsKP Z)) Z hg he
  refine ⟨j, hj, fun x y => (js x y).trans (and_congr_right fun hx => ?_)⟩
  apply exists_congr
  intro u
  refine ⟨fun ⟨xu, uy⟩ => ⟨((gs x u).mp xu).2, ((es u y).mp uy).2⟩, fun ⟨pair, uy⟩ => ?_⟩
  have hu := (system.tags.nodes u).mpr ⟨i, x, hi, pair, d, X, S, id, source.1, hx⟩
  have huY := (tagged.2.1 u).mpr ⟨hu, (system.tags.index u i x pair).mpr hu⟩
  exact ⟨(gs x u).mpr ⟨huY, pair⟩, (es u y).mpr ⟨huY, uy⟩⟩

private theoremₛ js_phalanx_literal_extensional_l {d X S : M.Domain}
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) d X S) (transitive : M.TransitiveSet X) :
    Wc_ext_d X S := by
  intro x hx y hy same
  apply Z.1.eq_of_same_members x y
  intro z
  constructor
  · intro zx
    have hz := transitive x hx z zx
    exact ((model.2 z y).mp ((same z hz).mp ((model.2 z x).mpr ⟨hz, hx, zx⟩))).2.2
  · intro zy
    have hz := transitive y hy z zy
    exact ((model.2 z x).mp ((same z hz).mpr ((model.2 z y).mpr ⟨hz, hy, zy⟩))).2.2

/-- 枝策略只负责给出实际规范商的良基性。原前缀和共尾枝给出新传递模型、
    全部允许的初等入腿、原过渡图交换律与极限代表。 -/
theoremₛ js_phalanx_construct_limit_l
    {ω a s T Q G E Applied Degree N L D b Δ : M.Domain}
    (tree : Js_phalanx_tables_d Z a s T Q G E Applied Degree N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (limit : M.IsLimitOrdinal s) (branch : It_branch_d s T b)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ) (readDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i D)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (wellFounded : ∀ B J U p H R q C V,
      (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b T D i) →
      (∀ i j, Rd_entry_d i j J ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T) →
      It_system_d B J Q G U p H R → Di_limit_d U p H R q C V → Di_classes_d U H q → Wf_rel_d C V) :
    ∃ B J U p H R q C V d Y S e r P,
      (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b T D i) ∧
      (∀ i j, Rd_entry_d i j J ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T) ∧
      It_system_d B J Q G U p H R ∧ Di_limit_d U p H R q C V ∧ Di_classes_d U H q ∧
      Wc_iso_d C V Y e ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d Y S P ∧ Fn0_d U Y r ∧
      (∀ u y, Rd_entry_d u y r ↔ M.mem u U ∧ ∃ v, Rd_entry_d u v q ∧ Rd_entry_d v y e) ∧
      ∀ i f, Rd_entry_d i f P ↔ M.mem i B ∧ It_project_d r i f := by
  obtain_dep ⟨B, J, readB, order, readJ, cofinal, available⟩ :=
    js_phalanx_clean_branch_l Z tree maps limit branch finite readDrop
  obtain_dep ⟨U, p, H, R, system, elementary⟩ :=
    js_phalanx_clean_labelled_system_l Z tree maps literal order readJ available
  obtain_dep ⟨q, C, V, quotient, classes⟩ := di_canonical_limit_l (ZF.modelsKP Z) system.system
  have inside i (hi : M.mem i B) : M.mem i s := branch.subset i ((readB i).mp hi).1
  have stage i (hi : M.mem i B) : ∃ c X W, Rd_entry_d i c Q ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) c X W ∧ M.TransitiveSet X := by
    obtain_dep ⟨c, ic⟩ := (tree.model_domain i).mp (inside i hi)
    obtain_dep ⟨X, W, source, transitive⟩ := literal i c ic
    exact ⟨c, X, W, ic, source, transitive⟩
  obtain_dep ⟨F, family⟩ := it_model_family_l (ZF.modelsKP Z) tree.models tree.model_domain
  obtain_dep ⟨i, hi, _⟩ := cofinal a tree.last_root
  obtain_dep ⟨d₀, X₀, S₀, id₀, source₀, transitive₀⟩ := stage i hi
  obtain_dep ⟨x₀, hx₀⟩ := source₀.1.2.1
  obtain_dep ⟨u₀, pu₀⟩ := (kp_pair_l (ZF.modelsKP Z)).total i x₀
  have hu₀ := (system.tags.nodes u₀).mpr ⟨i, x₀, hi, pu₀, d₀, X₀, S₀, id₀, source₀.1.1, hx₀⟩
  obtain_dep ⟨v₀, hv₀, _⟩ := quotient.projection.2.1 u₀ hu₀
  obtain_dep ⟨c, pc⟩ := (kp_pair_l (ZF.modelsKP Z)).total C V
  have quotientModel : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C V := ⟨pc, ⟨v₀, hv₀⟩, quotient.graph, quotient.bounded⟩
  obtain_dep ⟨j, hj, _⟩ := js_phalanx_clean_stage_leg_l Z maps.omega family system elementary
    quotient quotientModel hi id₀ source₀.1
  have ext := hj.extensional_l Z maps.omega source₀.1 quotientModel
    (js_phalanx_literal_extensional_l Z source₀ transitive₀)
  obtain_dep ⟨Y, e, collapse⟩ := wc_iso_exists_l (ZF.modelsKP Z) (ZF.separates_l Z)
    (wellFounded B J U p H R q C V readB readJ system quotient classes) ext
  obtain_dep ⟨y₀, hy₀, _⟩ := collapse.function.2.1 v₀ hv₀
  obtain_dep ⟨d, S, targetModel, readS⟩ := smdl_membership_l (kp_pair_l (ZF.modelsKP Z)) Z ⟨y₀, hy₀⟩
  have target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S := ⟨targetModel, readS⟩
  have collapseMap : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d C Y e := by
    apply smap_of_iso_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega quotientModel targetModel (collapse.bijection_l (ZF.modelsKP Z))
    intro v w y z vy wz
    obtain ⟨hv, hy⟩ := collapse.function.bound_l vy
    obtain ⟨hw, hz⟩ := collapse.function.bound_l wz
    exact (collapse.member v hv w hw y hy z hz vy wz).trans
      ⟨fun yz => (readS y z).mpr ⟨hy, hz, yz⟩, fun yz => ((readS y z).mp yz).2.2⟩
  obtainₛ r, rFunction, readr := ⟪e ∘ q⟫ via (fn0_function_l (ZF.modelsKP Z) quotient.projection), collapseMap.1.1
  have constructLeg k c' X W (hk : M.mem k B) (kc : Rd_entry_d k c' Q) (mx : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c' X W) :
      ∃ f, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c' d X Y f ∧ It_project_d r k f := by
    obtain_dep ⟨g, hg, gs⟩ := js_phalanx_clean_stage_leg_l Z maps.omega family system elementary
      quotient quotientModel hk kc mx
    obtain_dep ⟨f, hf, fs⟩ := smap_comp_l (kp_pair_l (ZF.modelsKP Z)) Z hg collapseMap
    refine ⟨f, hf, hf.1.1.1.1, fun x y => ⟨?_, ?_⟩⟩
    · intro xy
      obtain_dep ⟨_, z, xz, zy⟩ := (fs x y).mp xy
      obtain_dep ⟨_, u, pu, uz⟩ := (gs x z).mp xz
      exact ⟨u, pu, (readr u y).mpr ⟨(quotient.projection.bound_l uz).1, z, uz, zy⟩⟩
    · rintro ⟨u, pu, uy⟩
      obtain_dep ⟨hu, z, uz, zy⟩ := (readr u y).mp uy
      have hx := (ep_at_read_l family kc mx.1).mp (system.tags.at_l hu pu)
      exact (fs x y).mpr ⟨hx, z, (gs x z).mpr ⟨hx, u, pu, uz⟩, zy⟩
  obtain_dep ⟨P, pFunction, pDomain, readP⟩ := it_projects_l Z (B := B) (r := r) (by
    intro k hk
    obtain_dep ⟨c', X, W, kc, mx, _⟩ := stage k hk
    obtain_dep ⟨f, _, hf⟩ := constructLeg k c' X W hk kc mx.1
    exact ⟨f, hf⟩)
  have typed k f c' X W (kf : Rd_entry_d k f P) (kc : Rd_entry_d k c' Q) (mx : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c' X W) :
      Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c' d X Y f := by
    obtain ⟨hk, leg⟩ := (readP k f).mp kf
    obtain_dep ⟨g, hg, hgLeg⟩ := constructLeg k c' X W hk kc mx
    exact hgLeg.unique_l Z.1 leg ▸ hg
  have commute k l f u v (kl : It_map_d G k l f) (ku : Rd_entry_d k u P) (lv : Rd_entry_d l v P)
      x y z (xy : Rd_entry_d x y f) (yz : Rd_entry_d y z v) : Rd_entry_d x z u := by
    obtain ⟨hk, legK⟩ := (readP k u).mp ku
    obtain ⟨hl, legL⟩ := (readP l v).mp lv
    obtain_dep ⟨t, pt, tz⟩ := (legL.2 y z).mp yz
    obtain_dep ⟨ht, w, tw, wz⟩ := (readr t z).mp tz
    obtain_dep ⟨c', X, W, kc, mx, _⟩ := stage k hk
    obtain_dep ⟨d', X', W', ld, my, _⟩ := stage l hl
    have old := maps.typed k l f c' X W d' X' W' kl kc ld mx.1 my.1
    obtain_dep ⟨s', ps⟩ := (kp_pair_l (ZF.modelsKP Z)).total k x
    have hs := (system.tags.nodes s').mpr ⟨k, x, hk, ps, c', X, W, kc, mx.1.1,
      old.1.1.input_mem_of_pairMember xy⟩
    have st := (system.arrows s' t k l x y ps pt).mpr ⟨hs, ht, f, kl, xy⟩
    obtain_dep ⟨w', _, sw⟩ := quotient.projection.2.1 s' hs
    have same := Di_limit_d.commute_l system.system quotient st sw tw
    exact (legK.2 x z).mpr ⟨s', ps, (readr s' z).mpr ⟨hs, w, same ▸ sw, wz⟩⟩
  have cover y (hy : M.mem y Y) : ∃ i f x, Rd_entry_d i f P ∧ Rd_entry_d x y f := by
    obtain_dep ⟨v, hv, vy⟩ := collapse.onto y hy
    obtain_dep ⟨u, uv⟩ := (quotient.range v).mp hv
    have hu := (quotient.projection.bound_l uv).1
    obtain_dep ⟨i, x, hi, pu, _⟩ := (system.tags.nodes u).mp hu
    obtain_dep ⟨f, hf⟩ := (pDomain i).mp hi
    exact ⟨i, f, x, hf, (((readP i f).mp hf).2.2 x y).mpr
      ⟨u, pu, (readr u y).mpr ⟨hu, v, uv, vy⟩⟩⟩
  exact ⟨B, J, U, p, H, R, q, C, V, d, Y, S, e, r, P, readB, readJ, system, quotient, classes, collapse,
    target, ⟨⟨targetModel, pFunction, pDomain, typed, commute⟩, cover⟩,
    fn0_of_function_l (ZF.modelsKP Z) rFunction, readr, readP⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
