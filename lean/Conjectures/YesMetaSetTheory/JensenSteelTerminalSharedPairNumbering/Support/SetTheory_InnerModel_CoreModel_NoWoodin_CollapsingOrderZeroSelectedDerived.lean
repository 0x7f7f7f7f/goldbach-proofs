import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroCommonSeed
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingStabilizationWellFoundedStep
import YesMetaZFC.SetTheory.Collapse.RelationIso


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

structure Js_order_zero_selected_ultrapower_d
    (μ U X Y : M.Domain) : Type u where
  E : M.Domain
  c : M.Domain
  G : M.Domain
  p : M.Domain
  C : M.Domain
  T : M.Domain
  stage : Js_order_zero_stage_d Z μ U X E c G p C T
  ultra : Sf_ultra_d X μ U
  id : Js_order_zero_rep_m X μ
  identity : ∀ ξ, M.mem ξ μ → Rd_entry_d ξ ξ id.graph
  a : M.Domain
  F : M.Domain
  ida : Rd_entry_d id.graph a p
  transitive : M.TransitiveSet Y
  collapse_function : Fn0_d C Y F
  graph : Wc_graph_d C T F
  identity_value : Rd_entry_d a μ F

noncomputable def Js_order_zero_selected_realizer_d
    (μ X p F Y j : M.Domain) : Prop :=
  ∀ x z, Rd_entry_d x z j ↔ M.mem x X ∧
    ∃ b, Js_order_zero_constant_at_d μ p x b ∧ Rd_entry_d b z F

theoremₛ js_collapsing_selected_order_zero_ultrapower_certificate_l
    {ω ν δ X rows rowIndex point row extenderCode measureCode A : M.Domain}
    (selected : Js_collapsing_selected_order_zero_row_d Z ω ν δ X rows rowIndex
      point row extenderCode measureCode)
    (fullSource : ∃ K P R, Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω point K X R ∧ M.mem P X ∧
      Source_d X point P ∧ M.IsLimitOrdinal point)
    (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) ω) (filter : IsFilter_d (ℳ := M) point A)
    (complete : Cc_d ω point A) (extension : M.MemberSubset measureCode A) :
    ∃ Y, Nonempty (Js_order_zero_selected_ultrapower_d Z point measureCode X Y) := by
  have sourceData := fullSource
  obtain_dep ⟨K, P, R, owner, hP, power, lim⟩ := sourceData
  have selectionData := selected
  obtain_dep ⟨_, _, _, _, _, measure, _⟩ := selectionData
  obtain_dep ⟨ultra, _, _, _, _⟩ :=
    js_collapsing_order_zero_ultrapower_map_l Z owner lim hP power measure
  obtain_dep ⟨E, c, G, p, C, T, id, a, Y, F, stage, identity, ida, trans, fn, graph, aPoint⟩ :=
    js_collapsing_selected_order_zero_seed_collapse_l Z selected fullSource dc filter
      complete extension
  exact ⟨Y, ⟨{
    E := E
    c := c
    G := G
    p := p
    C := C
    T := T
    stage := stage
    ultra := ultra
    id := id
    identity := identity
    a := a
    F := F
    ida := ida
    transitive := trans
    collapse_function := fn
    graph := graph
    identity_value := aPoint }⟩⟩

theoremₛ js_order_zero_selected_derived_filter_l
    {ω μ K X R U A Y B j : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (hU : M.mem U X)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X A Y B j)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j) :
    Ed_filter_d (kp_pair_l (ZF.modelsKP Z)) j μ μ U := by
  have hjFrom : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y := by
    obtain_dep ⟨_, _, _, _, _, _, e⟩ := emb
    exact e.1.1
  have hj : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) j := hjFrom.1
  have hμ : M.mem μ X := owner.cardinal_mem
  have ext := js_order_zero_stage_extensional_l Z owner hμ cert.stage cert.ultra
  have inj a b y (ha : Rd_entry_d a y cert.F) (hb : Rd_entry_d b y cert.F) : a = b :=
    wc_value_injective_l (ZF.modelsKP Z) (ZF.separates_l Z) cert.stage.wellFounded ext
      (cert.collapse_function.bound_l ha).1 (cert.collapse_function.bound_l hb).1
      ⟨cert.F, cert.graph, ha⟩ ⟨cert.F, cert.graph, hb⟩
  have evaluate (s : M.Domain) (hsX : M.mem s X) (hsSub : M.MemberSubset s μ) (s' : M.Domain)
      (hjs : M.PairMember (kp_pair_l (ZF.modelsKP Z)) s s' j) : M.mem s U ↔ M.mem μ s' := by
    obtain ⟨constant, hconstant⟩ := js_order_zero_const_exists_l Z owner hμ hsX
    obtain ⟨b, hb, hcb⟩ := cert.stage.model.map.projection.2.2 constant.graph
      ((cert.stage.functions constant.graph).mpr ⟨constant.member, constant.function⟩)
    obtain ⟨y, hy, hby⟩ := cert.collapse_function.2.1 b hb
    have hatom : Js_order_zero_mem_d X μ U cert.id constant ↔ M.mem s U := by
      constructor
      · rintro ⟨V, hV, point⟩
        apply cert.ultra.upward V s hV hsX hsSub
        intro ξ hξ
        have hξμ := cert.ultra.base.bounds V hV ξ hξ
        obtain ⟨x, z, hix, hcz, hxz⟩ := point ξ hξ
        have hx : x = ξ :=
          (fn0_function_l (ZF.modelsKP Z) cert.id.function).1.2 ξ x ξ hix (cert.identity ξ hξμ)
        have hz : z = s :=
          (fn0_function_l (ZF.modelsKP Z) constant.function).1.2 ξ z s hcz (hconstant ξ hξμ)
        exact hx ▸ hz ▸ hxz
      · intro hsU
        refine ⟨s, hsU, fun ξ hξ => ?_⟩
        have hξμ := cert.ultra.base.bounds s hsU ξ hξ
        exact ⟨ξ, s, cert.identity ξ hξμ, hconstant ξ hξμ, hξ⟩
    have hentry := cert.stage.entry_mem_l Z
      (f := cert.id) (g := constant) cert.ida hcb
    have hmem := cert.graph.member_l cert.collapse_function inj cert.identity_value hby
    have hreal : M.PairMember (kp_pair_l (ZF.modelsKP Z)) s y j :=
      (realizer s y).mpr ⟨hsX, b, ⟨constant.graph, hcb, hconstant⟩, hby⟩
    have hy : y = s' := hj.2 s y s' hreal hjs
    exact (hentry.trans hatom).symm.trans (hmem.trans (by rw [hy]))
  intro s
  constructor
  · intro hs
    have hsX := owner.transitive U hU s hs
    obtain ⟨s', _, hjs⟩ := hjFrom.2.2 s hsX
    exact ⟨cert.ultra.base.bounds s hs, s', hjs, (evaluate s hsX (cert.ultra.base.bounds s hs) s' hjs).mp hs⟩
  · rintro ⟨hsSub, s', hjs, hμs⟩
    have hsX := hjFrom.input_mem_of_pairMember hjs
    exact (evaluate s hsX hsSub s' hjs).mpr hμs

theoremₛ js_collapsing_selected_order_zero_singleton_support_stage_selected_derived_l
    {ω ν δ X R rows row μ F₀ F U K P L c d f S A₀ Y B₀ j k : M.Domain}
    (selected : Js_collapsing_selected_order_zero_row_d Z ω ν δ X rows μ μ row F₀ U)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (hP : M.mem P X)
    (power : Source_d X μ P) (lim : M.IsLimitOrdinal μ)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (family : Em_source_d ω μ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d f)
    (data : Js_order_zero_singleton_coordinate_data_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (hV : M.mem data.V X)
    (cert : Js_order_zero_selected_ultrapower_d Z μ U X Y)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω X A₀ Y B₀ j)
    (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) X j μ k)
    (hL : M.MemberSubset L k) (hSY : M.MemberSubset S Y)
    (hF : Es_family_d (kp_pair_l (ZF.modelsKP Z)) j μ L S F)
    (realizer : Js_order_zero_selected_realizer_d μ X cert.p cert.F Y j)
    (hcompX : ∀ A, M.mem A X → M.MemberSubset A μ →
      ∃ B, M.mem B X ∧ ∀ x, M.mem x B ↔ M.mem x μ ∧ ¬ M.mem x A) :
    ∃ b G p B S₁ Y₁ e,
      Js_order_zero_stage_d Z μ U X R b G p B S₁ ∧ Wc_iso_d B S₁ Y₁ e := by
  have normal : Js_phalanx_normal_measure_d X μ U := by
    obtain_dep ⟨_, _, _, _, _, h, _⟩ := selected
    exact h
  have hU := normal.2.1
  have derived := js_order_zero_selected_derived_filter_l Z owner cert hU emb realizer
  exact js_collapsing_selected_order_zero_singleton_support_stage_common_seed_l
    Z selected owner hP power lim source family coherent actual data hV
    cert.transitive emb crit hL hSY hF derived hcompX

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
