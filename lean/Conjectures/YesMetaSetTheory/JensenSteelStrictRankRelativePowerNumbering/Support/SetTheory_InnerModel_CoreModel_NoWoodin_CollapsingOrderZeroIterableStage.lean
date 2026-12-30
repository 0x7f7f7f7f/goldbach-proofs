import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingOrderZeroExtensionality
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step

/-! # An iterable extender step supplies well-founded component ultrapowers

A supported component is read from the step's own system. Its actual map into
the direct limit preserves membership by elementarity, and the recorded
collapse makes that limit internally well-founded. Reindexing the source
measure into a component then transfers well-foundedness to the order-zero
stage. The reindexing premises refer to the source representative functions.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- Read the actual component at the specified support and pull well-foundedness
back along its canonical map. -/
theoremₛ js_iterable_component_wf_l
    {ω μ K L X R F c d f a n D V : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (family : Em_source_d ω μ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d f)
    (index : Ei_d ω L a) (support : Fn0_d n L a)
    (space : Ep_space_d μ n D) (measure : Rd_entry_d a V F) :
    ∃ b G p B S, (∀ g, M.mem g G ↔ M.mem g X ∧ Fn0_d D X g) ∧
      Rp_model_d (kp_pair_l (ZF.modelsKP Z)) D X V R b G p B S ∧ Wf_rel_d B S := by
  obtain_dep ⟨X', R', Y, S, J, O, N, A, proj, T, W, q, b₀, C, U, i, e,
    mx, _, system, limit, model, collapse, bij, _⟩ := actual
  obtain_dep ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx.1 source.1
  obtain_dep ⟨Q, codes⟩ := system.codes
  obtain_dep ⟨b, _, hb⟩ := codes.2.1 a ((system.indices a).mpr index)
  obtain_dep ⟨m, D', V', G, p, B, S', _, hm, hD', hV', hG, stage⟩ :=
    system.components a b hb
  have sameArity := hm.domain_eq_l Z.1 support
  subst m
  have sameSpace := Z.1.eq_of_same_members D' D (fun s => (hD' s).trans (space s).symm)
  subst D'
  have sameMeasure := family.function a V' V hV' measure
  subst V'
  have elementary := system.toEp_graph_d.elementary_l Z owner family coherent
  obtain_dep ⟨j, hj, _⟩ :=
    ep_stage_embedding_l Z owner.omega system.toEg_graph_d system.diagram
      limit elementary model hb stage.code
  have wf := wf_of_collapse_l Z (fn0_of_function_l (ZF.modelsKP Z) bij.1.1) collapse
  refine ⟨b, G, p, B, S', hG, stage, wf_of_map_l Z wf (fn0_of_function_l (ZF.modelsKP Z) hj.1.1) ?_⟩
  intro x y x' y' edge hx hy
  exact (hj.relation_l (kp_pair_l (ZF.modelsKP Z)) Z owner.omega stage.code model hx hy).mp edge

/-- Transfer the actual component's well-foundedness through a source-owned
reindexing of representatives. The reindexing must preserve the two measured
atomic relations for the selected row. -/
theoremₛ js_collapsing_selected_order_zero_iterable_stage_l
    {ω ν δ X R rows row μ F U K P L c d f a n D V : M.Domain}
    (selected : Js_collapsing_selected_order_zero_row_d Z ω ν δ X rows μ μ row F U)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (hP : M.mem P X)
    (power : Source_d X μ P) (lim : M.IsLimitOrdinal μ)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (family : Em_source_d ω μ L X F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ L X F)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d f)
    (index : Ei_d ω L a) (support : Fn0_d n L a)
    (space : Ep_space_d μ n D) (measure : Rd_entry_d a V F)
    (reindex : ∀ G H,
      (∀ g, M.mem g G ↔ M.mem g X ∧ Fn0_d μ X g) →
      (∀ h, M.mem h H ↔ M.mem h X ∧ Fn0_d D X h) →
      ∃ k, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) k G H ∧
        ∀ g g' h h', Rd_entry_d g h k → Rd_entry_d g' h' k →
          (Rp_eq_d X U g g' ↔ Rp_eq_d X V h h') ∧
          (Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X U R g g' ↔ Rp_rel_d (kp_pair_l (ZF.modelsKP Z)) X V R h h')) :
    ∃ b G p B S Y e,
      Js_order_zero_stage_d Z μ U X R b G p B S ∧ Wc_iso_d B S Y e := by
  obtain_dep ⟨_, _, _, _, _, normal, _⟩ := selected
  obtain_dep ⟨ultra, seed, _, _, _⟩ :=
    js_collapsing_order_zero_ultrapower_map_l Z owner lim hP power normal
  obtain_dep ⟨b, G, p, B, S, functions, component, wf⟩ :=
    js_iterable_component_wf_l Z owner source family coherent actual index support space measure
  obtain_dep ⟨H, b₁, p₁, B₁, S₁, sourceFunctions, quotient⟩ :=
    rp_family_model_l (kp_pair_l (ZF.modelsKP Z)) Z ultra.base seed.member seed.function R
  obtain_dep ⟨k, hk, atoms⟩ := reindex H G sourceFunctions functions
  have supportMeasure := family.at_l Z.1 measure support space
  obtain_dep ⟨j, hj, lift⟩ := rp_lift_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ultra.base supportMeasure.base
    quotient.map component.map hk (fun g g' h h' gh g'h' => (atoms g g' h h' gh g'h').1)
  have relation : ∀ x y x' y', Rd_entry_d x y S₁ → Rd_entry_d x x' j →
      Rd_entry_d y y' j → Rd_entry_d x' y' S := by
    intro x y x' y' xy xx' yy'
    obtain_dep ⟨g, gx⟩ := (quotient.map.range x).mp (hj.1.input_mem_of_pairMember xx')
    obtain_dep ⟨g', g'y⟩ := (quotient.map.range y).mp (hj.1.input_mem_of_pairMember yy')
    obtain_dep ⟨h, hH, gh⟩ := hk.2.2 g (quotient.map.projection.input_mem_of_pairMember gx)
    obtain_dep ⟨h', h'H, g'h'⟩ := hk.2.2 g' (quotient.map.projection.input_mem_of_pairMember g'y)
    obtain_dep ⟨u, _, hu⟩ := component.map.projection.2.2 h hH
    obtain_dep ⟨v, _, hv⟩ := component.map.projection.2.2 h' h'H
    have ex := hj.1.1.2 x u x' (lift g h x u gh gx hu) xx'
    have ey := hj.1.1.2 y v y' (lift g' h' y v g'h' g'y hv) yy'
    subst u v
    exact (component.relation h h' x' y' hu hv).mpr
      ((atoms g g' h h' gh g'h').2.mp ((quotient.relation g g' x y gx g'y).mp xy))
  have stage : Js_order_zero_stage_d Z μ U X R b₁ H p₁ B₁ S₁ :=
    ⟨sourceFunctions, source.2, quotient, wf_of_map_l Z wf (fn0_of_function_l (ZF.modelsKP Z) hj.1) relation⟩
  obtain_dep ⟨Y, e, iso⟩ := js_order_zero_stage_collapse_iso_l Z owner normal.1 stage ultra
  exact ⟨b₁, H, p₁, B₁, S₁, Y, e, stage, iso⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
