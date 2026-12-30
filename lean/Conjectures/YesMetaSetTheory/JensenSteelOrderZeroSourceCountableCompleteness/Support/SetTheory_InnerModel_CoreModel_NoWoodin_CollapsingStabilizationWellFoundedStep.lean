import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CollapsingStabilizationUltrapowerStep
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinExtender

/-! # The selected order-zero measure and its internally well-founded quotient

The quotient uses exactly the representatives owned by the old source.
Ambient countable completeness applies to a filter extending the source
measure, so the proof does not identify relative normality with completeness.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

structure Js_order_zero_stage_d (μ U X E c G p C T : M.Domain) : Prop where
  functions : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d μ X f
  membership : ∀ x y, Rd_entry_d x y E ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y
  model : Rp_model_d (kp_pair_l (ZF.modelsKP Z)) μ X U E c G p C T
  wellFounded : Wf_rel_d C T

theoremₛ js_order_zero_stage_wf_l
    {ω μ K X R U A : M.Domain} (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R)
    (hμ : M.mem μ X) (ultra : Sf_ultra_d X μ U)
    (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) ω) (filter : IsFilter_d (ℳ := M) μ A)
    (complete : Cc_d ω μ A) (extension : M.MemberSubset U A) :
    ∃ E c G p C T, Js_order_zero_stage_d Z μ U X E c G p C T := by
  obtain_dep ⟨seed, _⟩ := js_order_zero_const_exists_l Z owner hμ hμ
  obtain_dep ⟨E, wf, relation⟩ := wf_membership_l Z X
  obtain_dep ⟨G, c, p, C, T, family, model⟩ :=
    rp_family_model_l (kp_pair_l (ZF.modelsKP Z)) Z ultra.base seed.member seed.function E
  exact ⟨E, c, G, p, C, T, family, relation, model,
    rp_wf_l Z owner.omega dc filter complete extension wf model⟩

theoremₛ Js_order_zero_stage_d.entry_eq_l
    {μ U X E c G p C T b d : M.Domain}
    (stage : Js_order_zero_stage_d Z μ U X E c G p C T)
    (ultra : Sf_ultra_d X μ U) {f g : Js_order_zero_rep_m X μ}
    (fb : Rd_entry_d f.graph b p) (gd : Rd_entry_d g.graph d p) :
    b = d ↔ js_order_zero_class_l Z ultra f = js_order_zero_class_l Z ultra g := by
  refine (rp_kernel_l (kp_pair_l (ZF.modelsKP Z)) Z.1 ultra.base stage.model.map fb gd).trans
    ((show Rp_eq_d X U f.graph g.graph ↔ Js_order_zero_eq_d X μ U f g from ?_).trans
      (js_order_zero_class_eq_l Z ultra f g).symm)
  constructor
  · rintro ⟨A, hA, agree⟩
    refine ⟨A, hA, fun ξ hξ => ?_⟩
    obtain_dep ⟨x, _, fx, gx⟩ := agree ξ hξ
    exact ⟨x, x, fx, gx, rfl⟩
  · rintro ⟨A, hA, agree⟩
    refine ⟨A, hA, fun ξ hξ => ?_⟩
    obtain_dep ⟨x, _, fx, gx, rfl⟩ := agree ξ hξ
    exact ⟨x, (f.function.bound_l fx).2, fx, gx⟩

theoremₛ Js_order_zero_stage_d.entry_mem_l
    {μ U X E c G p C T b d : M.Domain}
    (stage : Js_order_zero_stage_d Z μ U X E c G p C T)
    {f g : Js_order_zero_rep_m X μ}
    (fb : Rd_entry_d f.graph b p) (gd : Rd_entry_d g.graph d p) :
    Rd_entry_d b d T ↔ Js_order_zero_mem_d X μ U f g := by
  refine (stage.model.relation f.graph g.graph b d fb gd).trans ?_
  constructor
  · rintro ⟨A, hA, rel⟩
    refine ⟨A, hA, fun ξ hξ => ?_⟩
    obtain_dep ⟨x, _, y, _, fx, gy, xy⟩ := rel ξ hξ
    exact ⟨x, y, fx, gy, ((stage.membership x y).mp xy).2.2⟩
  · rintro ⟨A, hA, rel⟩
    refine ⟨A, hA, fun ξ hξ => ?_⟩
    obtain_dep ⟨x, y, fx, gy, xy⟩ := rel ξ hξ
    have hx := (f.function.bound_l fx).2
    have hy := (g.function.bound_l gy).2
    exact ⟨x, hx, y, hy, fx, gy, (stage.membership x y).mpr ⟨hx, hy, xy⟩⟩

theoremₛ js_order_zero_stage_seed_predecessors_l
    {μ X U E c G p C T : M.Domain}
    (stage : Js_order_zero_stage_d Z μ U X E c G p C T)
    (ultra : Sf_ultra_d X μ U)
    (id : Js_order_zero_rep_m X μ)
    (seed : ∀ f : Js_order_zero_rep_m X μ, Js_order_zero_mem_d X μ U f id ↔
      ∃ x, M.mem x μ ∧ ∃ g : Js_order_zero_rep_m X μ,
        (∀ ξ, M.mem ξ μ → Rd_entry_d ξ x g.graph) ∧
        js_order_zero_class_l Z ultra f = js_order_zero_class_l Z ultra g) :
    ∃ a, M.mem a C ∧ Rd_entry_d id.graph a p ∧
      ∀ b, M.mem b C →
        (Rd_entry_d b a T ↔ ∃ x, M.mem x μ ∧
          ∃ g : Js_order_zero_rep_m X μ,
            (∀ ξ, M.mem ξ μ → Rd_entry_d ξ x g.graph) ∧ Rd_entry_d g.graph b p) := by
  obtain_dep ⟨a, ha, ida⟩ := stage.model.map.projection.2.2 id.graph
    ((stage.functions id.graph).mpr ⟨id.member, id.function⟩)
  refine ⟨a, ha, ida, fun b hb => ?_⟩
  constructor
  · intro edge
    obtain_dep ⟨f, fb⟩ := (stage.model.map.range b).mp hb
    obtain_dep ⟨hf, ff⟩ := (stage.functions f).mp
      (stage.model.map.projection.input_mem_of_pairMember fb)
    let rep : Js_order_zero_rep_m X μ := ⟨f, hf, ff⟩
    obtain_dep ⟨x, hx, g, const, eq⟩ :=
      (seed rep).mp (stage.entry_mem_l Z (f := rep) fb ida |>.mp edge)
    obtain_dep ⟨d, _, gd⟩ := stage.model.map.projection.2.2 g.graph
      ((stage.functions g.graph).mpr ⟨g.member, g.function⟩)
    have bd := (stage.entry_eq_l Z ultra (f := rep) fb gd).mpr eq
    exact ⟨x, hx, g, const, bd.symm ▸ gd⟩
  · rintro ⟨x, hx, g, const, gb⟩
    apply (stage.entry_mem_l Z gb ida).mpr
    exact (seed g).mpr ⟨x, hx, g, const, rfl⟩

set_predicate Js_order_zero_constant_at_d / js_order_zero_constant_at_m (μ p x b) in M :=
  ⟪∃ f, rd_entry0_sat_l(f, b, p) ∧ ∀ ξ ∈ μ, rd_entry0_sat_l(ξ, x, f)⟫

theoremₛ js_order_zero_collapse_seed_value_l
    {ω μ K X R U E c G p C T : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (hμ : M.mem μ X) (ord : M.IsOrdinal μ)
    (stage : Js_order_zero_stage_d Z μ U X E c G p C T)
    (ultra : Sf_ultra_d X μ U)
    (id : Js_order_zero_rep_m X μ) (hid : ∀ ξ, M.mem ξ μ → Rd_entry_d ξ ξ id.graph)
    (seed : ∀ f : Js_order_zero_rep_m X μ, Js_order_zero_mem_d X μ U f id ↔
      ∃ x, M.mem x μ ∧ ∃ g : Js_order_zero_rep_m X μ,
        (∀ ξ, M.mem ξ μ → Rd_entry_d ξ x g.graph) ∧
        js_order_zero_class_l Z ultra f = js_order_zero_class_l Z ultra g)
    (tails : ∀ x, M.mem x μ → ∃ V, M.mem V U ∧ ∀ ξ, M.mem ξ V → M.mem x ξ) :
    ∃ a Y F, Rd_entry_d id.graph a p ∧ M.TransitiveSet Y ∧
      Fn0_d C Y F ∧ Wc_graph_d C T F ∧ Rd_entry_d a μ F := by
  obtain_dep ⟨a, ha, ida, pred⟩ := js_order_zero_stage_seed_predecessors_l Z stage ultra id seed
  obtain_dep ⟨Y, F, fn, graph, _, trans⟩ :=
    wc_collapse_l (ZF.modelsKP Z) (ZF.separates_l Z) stage.wellFounded
  have repOf {b} (hb : M.mem b C) :
      ∃ f : Js_order_zero_rep_m X μ, Rd_entry_d f.graph b p := by
    obtain_dep ⟨f, fb⟩ := (stage.model.map.range b).mp hb
    obtain_dep ⟨hf, ff⟩ := (stage.functions f).mp
      (stage.model.map.projection.input_mem_of_pairMember fb)
    exact ⟨⟨f, hf, ff⟩, fb⟩
  have represented {x b} (row : Js_order_zero_constant_at_d μ p x b) :
      ∃ f : Js_order_zero_rep_m X μ, Rd_entry_d f.graph b p ∧
        ∀ ξ, M.mem ξ μ → Rd_entry_d ξ x f.graph := by
    obtain_dep ⟨f, fb, cf⟩ := row
    obtain_dep ⟨hf, ff⟩ := (stage.functions f).mp
      (stage.model.map.projection.input_mem_of_pairMember fb)
    exact ⟨⟨f, hf, ff⟩, fb, cf⟩
  have constant {x} (hx : M.mem x μ) :
      ∃ b, M.mem b C ∧ Js_order_zero_constant_at_d μ p x b := by
    obtain_dep ⟨f, cf⟩ := js_order_zero_const_exists_l Z owner hμ (owner.transitive μ hμ x hx)
    obtain_dep ⟨b, hb, fb⟩ := stage.model.map.projection.2.2 f.graph
      ((stage.functions f.graph).mpr ⟨f.member, f.function⟩)
    exact ⟨b, hb, f.graph, fb, cf⟩
  have idPred {b} (hb : M.mem b C) :
      Rd_entry_d b a T ↔ ∃ x, M.mem x μ ∧ Js_order_zero_constant_at_d μ p x b := by
    constructor
    · intro edge
      obtain_dep ⟨x, hx, g, const, gb⟩ := (pred b hb).mp edge
      exact ⟨x, hx, g.graph, gb, const⟩
    · rintro ⟨x, hx, row⟩
      obtain_dep ⟨g, gb, const⟩ := represented row
      exact (pred b hb).mpr ⟨x, hx, g, const, gb⟩
  have constEdge {x y b d} (rx : Js_order_zero_constant_at_d μ p x b)
      (ry : Js_order_zero_constant_at_d μ p y d) :
      Rd_entry_d b d T ↔ M.mem x y := by
    obtain_dep ⟨f, fb, cf⟩ := represented rx
    obtain_dep ⟨g, gd, cg⟩ := represented ry
    refine (stage.entry_mem_l Z fb gd).trans ⟨?_, ?_⟩
    · rintro ⟨A, hA, hpoint⟩
      obtain_dep ⟨ξ, hξ⟩ := ultra.proper A hA
      have hξμ := ultra.base.bounds A hA ξ hξ
      obtain_dep ⟨u, v, fu, gv, huv⟩ := hpoint ξ hξ
      have ux := (fn0_function_l (ZF.modelsKP Z) f.function).1.2 ξ u x fu (cf ξ hξμ)
      have vy := (fn0_function_l (ZF.modelsKP Z) g.function).1.2 ξ v y gv (cg ξ hξμ)
      exact ux ▸ vy ▸ huv
    · intro hxy
      exact ⟨μ, ultra.base.top, fun ξ hξ => ⟨x, y, cf ξ hξ, cg ξ hξ, hxy⟩⟩
  have belowConst {x b d} (hx : M.mem x μ) (rx : Js_order_zero_constant_at_d μ p x b)
      (hd : M.mem d C) (db : Rd_entry_d d b T) :
      ∃ y, M.mem y x ∧ Js_order_zero_constant_at_d μ p y d := by
    obtain_dep ⟨f, fb, cf⟩ := represented rx
    obtain_dep ⟨g, gd⟩ := repOf hd
    obtain_dep ⟨A, hA, below⟩ := (stage.entry_mem_l Z gd fb).mp db
    obtain_dep ⟨D, hD, tail⟩ := tails x hx
    obtain_dep ⟨B, hB, BA, BD⟩ := ultra.base.meet A D hA hD
    have toId : Js_order_zero_mem_d X μ U g id := by
      refine ⟨B, hB, fun ξ hξ => ?_⟩
      have hξμ := ultra.base.bounds B hB ξ hξ
      obtain_dep ⟨u, v, gu, fv, uv⟩ := below ξ (BA ξ hξ)
      have vx := (fn0_function_l (ZF.modelsKP Z) f.function).1.2 ξ v x fv (cf ξ hξμ)
      exact ⟨u, ξ, gu, hid ξ hξμ, (ord.mem hξμ).transitive x (tail ξ (BD ξ hξ)) u (vx ▸ uv)⟩
    obtain_dep ⟨y, _, ry⟩ := (idPred hd).mp ((stage.entry_mem_l Z gd ida).mpr toId)
    exact ⟨y, (constEdge ry rx).mp db, ry⟩
  have values {x b y} (hx : M.mem x μ) (row : Js_order_zero_constant_at_d μ p x b)
      (by' : Rd_entry_d b y F) : y = x := by
    classical
    apply Classical.byContradiction
    intro hn
    obtainₛ bad, readBad := ⟪t ∈ μ | ∃ d z,
      Js_order_zero_constant_at_d(μ, p, t, d) ∧ rd_entry0_sat_l(d, z, F) ∧ ¬ (z = t)⟫ via Z
    obtain_dep ⟨t, ht, minimal⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
      ⟨x, (readBad x).mpr ⟨hx, b, y, row, by', hn⟩⟩
    obtain_dep ⟨htμ, d, z, rt, dz, ne⟩ := (readBad t).mp ht
    have prior s e v (hs : M.mem s t)
        (rs : Js_order_zero_constant_at_d μ p s e) (ev : Rd_entry_d e v F) : v = s := by
      apply Classical.byContradiction
      intro err
      exact minimal s ((readBad s).mpr ⟨ord.transitive t htμ s hs, e, v, rs, ev, err⟩) hs
    apply ne (Z.1.eq_of_same_members z t fun s => ?_)
    constructor
    · intro hs
      obtain_dep ⟨e, he, ed, es⟩ := ((graph.2 d z dz).2.2 s).mp hs
      obtain_dep ⟨u, hu, ru⟩ := belowConst htμ rt he ed
      exact prior u e s hu ru es ▸ hu
    · intro hs
      obtain_dep ⟨e, he, rs⟩ := constant (ord.transitive t htμ s hs)
      obtain_dep ⟨v, _, ev⟩ := fn.2.1 e he
      exact ((graph.2 d z dz).2.2 s).mpr
        ⟨e, he, (constEdge rs rt).mpr hs, prior s e v hs rs ev ▸ ev⟩
  obtain_dep ⟨y, _, ay⟩ := fn.2.1 a ha
  have yμ : y = μ := Z.1.eq_of_same_members y μ fun x => by
    constructor
    · intro hxy
      obtain_dep ⟨b, hb, ba, bx⟩ := ((graph.2 a y ay).2.2 x).mp hxy
      obtain_dep ⟨t, ht, rt⟩ := (idPred hb).mp ba
      exact (values ht rt bx).symm ▸ ht
    · intro hx
      obtain_dep ⟨b, hb, rx⟩ := constant hx
      obtain_dep ⟨v, _, bv⟩ := fn.2.1 b hb
      exact ((graph.2 a y ay).2.2 x).mpr
        ⟨b, hb, (idPred hb).mpr ⟨x, hx, rx⟩, values hx rx bv ▸ bv⟩
  exact ⟨a, Y, F, ida, trans, fn, graph, yμ ▸ ay⟩

theoremₛ js_collapsing_selected_order_zero_seed_collapse_l
    {ω ν δ X rows rowIndex point row extenderCode measureCode A : M.Domain}
    (selected : Js_collapsing_selected_order_zero_row_d Z ω ν δ X rows rowIndex
      point row extenderCode measureCode)
    (fullSource : ∃ K P R, Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω point K X R ∧ M.mem P X ∧
      Source_d X point P ∧ M.IsLimitOrdinal point)
    (dc : Dc_d (kp_pair_l (ZF.modelsKP Z)) ω) (filter : IsFilter_d (ℳ := M) point A)
    (complete : Cc_d ω point A) (extension : M.MemberSubset measureCode A) :
    ∃ (E c G p C T : M.Domain) (id : Js_order_zero_rep_m X point) (a Y F : M.Domain),
      Js_order_zero_stage_d Z point measureCode X E c G p C T ∧
      (∀ ξ, M.mem ξ point → Rd_entry_d ξ ξ id.graph) ∧
      Rd_entry_d id.graph a p ∧ M.TransitiveSet Y ∧ Fn0_d C Y F ∧
      Wc_graph_d C T F ∧ Rd_entry_d a point F := by
  obtain_dep ⟨K, P, R, owner, hP, power, lim⟩ := fullSource
  obtain_dep ⟨_, _, _, _, _, measure, _⟩ := selected
  obtain_dep ⟨ultra, id, identity, seed, tails⟩ :=
    js_collapsing_order_zero_ultrapower_map_l Z owner lim hP power measure
  obtain_dep ⟨E, c, G, p, C, T, stage⟩ :=
    js_order_zero_stage_wf_l Z owner measure.1 ultra dc filter complete extension
  obtain_dep ⟨a, Y, F, ida, trans, fn, graph, aPoint⟩ :=
    js_order_zero_collapse_seed_value_l Z owner measure.1 lim.1 stage ultra id identity seed tails
  exact ⟨E, c, G, p, C, T, id, a, Y, F, stage, identity, ida, trans, fn, graph, aPoint⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
