import Conjectures.YesMetaSetTheory.JensenSteelShortExtenderCoverAndRepresentatives.PhalanxMeasureShortAtoms
import Conjectures.YesMetaSetTheory.JensenSteelReturnedShortMeasureNormalityAndCover.PhalanxMeasureUltrapowerNormal

/-! # κ+1 支撑的有限坐标超幂与原测度超幂

对 Jensen–Steel 4.8 回返的同一测度 U，建立《Measures in Mice》2.10
所用短分量超幂与普通 U-超幂之间的实际关系同构。该图直接读取原代表。
-/
namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 实际直极限与同一 U 的普通原商具有双射，直极限代表沿原投影复合。 -/
theoremₛ js_measure_short_factor_l
    {ω κ K X R L U F J O E A p T S q C W c G p' Y W' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (hL : M.mem L X) (succ : M.SuccessorOf L κ)
    (ultra : Sf_ultra_d X κ U) (family : Em_source_d ω κ L X F)
    (rows : ∀ n a V D, M.mem n ω → Fn0_d n L a → Rd_entry_d a V F → Ep_space_d κ n D →
      Js_measure_component_d X κ L n a U D V)
    (h : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O E A p T S) (limit : Di_limit_d A p T S q C W)
    (raw : Dj_raw_d κ X U R c G p' Y W') :
    ∃ k, M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k C Y ∧
      (∀ B D H N, Rd_entry_d B H k → Rd_entry_d D N k → (Rd_entry_d B D W ↔ Rd_entry_d H N W')) ∧
      ∀ a f B H, Ep_repr_d q a f B →
        (Rd_entry_d B H k ↔ ∃ g, Js_measure_short_value_d ω X κ L a f g ∧ Rd_entry_d g H p') := by
  have target := (rp_model0_iff_l (ZF.modelsKP Z)).mp raw.2.2.2
  have representatives := raw.2.2.1
  have data {u a B f : M.Domain} (huA : M.mem u A) (tag : KPair_d M u a B) (hf : M.mem f B) :
      ∃ n D, M.mem n ω ∧ Fn0_d n L a ∧ Ep_space_d κ n D ∧ M.mem f X ∧ Fn0_d D X f := by
    obtain_dep ⟨_, _, _, _, component, model, hB⟩ :=
      ep_at_model_l Z h.components (h.toEp_graph_d.at_l huA tag)
    obtain_dep ⟨n, hn, ha, _, values⟩ := ep_representatives_l (kp_pair_l (ZF.modelsKP Z)) Z.1 family component model hB
    obtain_dep ⟨hfX, D, space, fn⟩ := values f hf
    exact ⟨n, D, hn, ha, space, hfX, fn⟩
  have evaluate {u a B f : M.Domain} (huA : M.mem u A) (tag : KPair_d M u a B) (hf : M.mem f B) :
      ∃ g H, Js_measure_short_value_d ω X κ L a f g ∧ Rd_entry_d g H p' := by
    obtain_dep ⟨n, D, hn, ha, space, hfX, fn⟩ := data huA tag hf
    obtain_dep ⟨g, value⟩ := js_measure_short_value_exists_l Z source hL succ hn ha space hfX fn
    have valueData := value
    obtain_dep ⟨_, _, _, _, _, _, _, _, comp⟩ := valueData
    obtain_dep ⟨H, _, gH⟩ := target.map.projection.2.2 g ((representatives g).mpr ⟨value.1, comp.1⟩)
    exact ⟨g, H, value, gH⟩
  have atoms {u v a B D f g f' g' H N : M.Domain}
      (huA : M.mem u A) (hvA : M.mem v A) (tag : KPair_d M u a B) (tag' : KPair_d M v a D)
      (hf : M.mem f B) (hg : M.mem g D)
      (vf : Js_measure_short_value_d ω X κ L a f f') (vg : Js_measure_short_value_d ω X κ L a g g')
      (fH : Rd_entry_d f' H p') (gN : Rd_entry_d g' N p') :
      (u = v ↔ H = N) ∧ (Rd_entry_d u v S ↔ Rd_entry_d H N W') := by
    obtain_dep ⟨n, D₁, hn, ha, sp₁, hfX, fn⟩ := data huA tag hf
    obtain_dep ⟨m, D₂, _, ha', sp₂, hgX, gn⟩ := data hvA tag' hg
    have en := ha'.domain_eq_l Z.1 ha
    subst m
    have eD := Z.1.eq_of_same_members D₂ D₁ fun s => (sp₂ s).trans (sp₁ s).symm
    subst D₂
    obtain_dep ⟨V, haV⟩ := family.total n a hn ha
    have uv := family.at_l Z.1 haV ha sp₁
    have localAtoms := js_measure_short_value_atoms_l Z source hn ha sp₁
      (rows n a V D₁ hn ha haV sp₁) ultra uv hfX hgX fn gn vf vg
    obtain_dep ⟨B₀, _, hu₀⟩ := limit.projection.2.1 u huA
    obtain_dep ⟨D₀, _, hv₀⟩ := limit.projection.2.1 v hvA
    have fB : Ep_repr_d q a f B₀ := ⟨u, B, tag, hf, hu₀⟩
    have gD : Ep_repr_d q a g D₀ := ⟨v, D, tag', hg, hv₀⟩
    have sourceAtoms := ep_repr_atoms_l Z family h limit haV fB gD
    have hua := (h.index u a B tag).mpr huA
    have hva := (h.index v a D tag').mpr hvA
    have same := ((limit.kernel u v B₀ D₀ hu₀ hv₀).trans (h.diagram.eq_at_l hua hva)).symm
    have relation := ((limit.relation u v B₀ D₀ hu₀ hv₀).trans
      (h.diagram.rel_at_l hua hva (h.diagram.identity u huA) (h.diagram.identity v hvA))).symm
    exact ⟨same.trans (sourceAtoms.1.trans
      (localAtoms.1.trans (rp_kernel_l (kp_pair_l (ZF.modelsKP Z)) Z.1 ultra.base target.map fH gN).symm)),
      relation.trans (sourceAtoms.2.trans
        (localAtoms.2.trans (target.relation f' g' H N fH gN).symm))⟩
  obtainₛ e, fe, spec := ⟪u ∈ A ↦ H ∈ Y | ∃ a B f g, KPair_d(u, a, B) ∧ f ∈ B ∧
    Js_measure_short_value_d(ω, X, κ, L, a, f, g) ∧ rd_entry0_sat_l(g, H, p')⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro u hu
    obtain_dep ⟨a, B, tag, atB⟩ := (h.nodes u).mp hu
    obtain_dep ⟨_, _, _, _, component, model, hB⟩ := ep_at_model_l Z h.components atB
    obtain_dep ⟨_, _, _, ⟨f, hf⟩, _⟩ := ep_representatives_l (kp_pair_l (ZF.modelsKP Z)) Z.1 family component model hB
    obtain_dep ⟨g, H, val, edge⟩ := evaluate hu tag hf
    exact ⟨H, a, B, f, g, tag, hf, val, edge⟩
  case unique =>
    intro u hu H N he hn
    obtain_dep ⟨a, B, f, f', tag, hf, vf, fH⟩ := he
    obtain_dep ⟨b, D, g, g', tag', hg, vg, gN⟩ := hn
    obtain_dep ⟨ea, eb⟩ := kpair_injective_l M tag' tag
    subst b D
    exact (atoms hu hu tag tag hf hg vf vg fH gN).1.mp rfl
  case bound =>
    intro u H _ he
    obtain_dep ⟨_, _, _, _, _, _, _, edge⟩ := he
    exact target.map.projection.output_mem_of_pairMember edge
  have any {u a B f H : M.Domain} (tag : KPair_d M u a B) (hf : M.mem f B)
      (uH : Rd_entry_d u H e) :
      ∃ g, Js_measure_short_value_d ω X κ L a f g ∧ Rd_entry_d g H p' := by
    have hu := fe.input_mem_of_pairMember uH
    obtain_dep ⟨g, N, val, edge⟩ := evaluate hu tag hf
    have uN := (spec u N).mpr ⟨hu, a, B, f, g, tag, hf, val, edge⟩
    have eq := fe.1.2 u N H uN uH
    exact ⟨g, val, eq ▸ edge⟩
  have comm u v H N (edge : Rd_entry_d u v T) (uH : Rd_entry_d u H e) (vN : Rd_entry_d v N e) : H = N := by
    obtain_dep ⟨_, a, B, f, f', tag, hf, vf, fH⟩ := (spec u H).mp uH
    obtain_dep ⟨b, D, tag', _⟩ := (h.nodes v).mp (fe.input_mem_of_pairMember vN)
    obtain_dep ⟨m, n, r, g, _, _, hr, hb, ha, hg, pull⟩ :=
      h.representatives u v a b B D tag tag' edge f hf
    obtain_dep ⟨g', vg, gN⟩ := any tag' hg vN
    have eq := js_measure_short_value_reindex_l Z hr hb ha pull vf vg
    exact target.map.projection.1.2 f' H N fH (eq.symm ▸ gN)
  have fiber u v a H N (hua : Rd_entry_d u a p) (hva : Rd_entry_d v a p)
      (uH : Rd_entry_d u H e) (vN : Rd_entry_d v N e) :
      (u = v ↔ H = N) ∧ (Rd_entry_d u v S ↔ Rd_entry_d H N W') := by
    obtain_dep ⟨B, tag, _⟩ := h.toEp_graph_d.label_l hua
    obtain_dep ⟨D, tag', _⟩ := h.toEp_graph_d.label_l hva
    obtain_dep ⟨_, a₀, B₀, f, f', tag₀, hf, vf, fH⟩ := (spec u H).mp uH
    obtain_dep ⟨_, a₁, D₀, g, g', tag₁, hg, vg, gN⟩ := (spec v N).mp vN
    obtain_dep ⟨ea, eb⟩ := kpair_injective_l M tag₀ tag
    obtain_dep ⟨ec, ed⟩ := kpair_injective_l M tag₁ tag'
    subst a₀ B₀ a₁ D₀
    exact atoms (fe.input_mem_of_pairMember uH) (fe.input_mem_of_pairMember vN)
      tag tag' hf hg vf vg fH gN
  obtain_dep ⟨k, hk, factor, relation, _⟩ := di_factor_embedding_l Z h.diagram limit
    (fn0_of_function_l (ZF.modelsKP Z) fe) comm fiber
  have read a f B H (repr : Ep_repr_d q a f B) :
      Rd_entry_d B H k ↔ ∃ g, Js_measure_short_value_d ω X κ L a f g ∧ Rd_entry_d g H p' := by
    obtain_dep ⟨u, D, tag, hf, uB⟩ := repr
    have hu := (limit.projection.bound_l uB).1
    refine ⟨?_, fun ⟨g, value, edge⟩ => factor u B H uB ((spec u H).mpr
      ⟨hu, a, D, f, g, tag, hf, value, edge⟩)⟩
    intro BH
    obtain_dep ⟨N, _, uN⟩ := fe.2.2 u hu
    have eq := hk.1.1.2 B N H (factor u B N uB uN) BH
    exact eq ▸ (any tag hf uN)
  have onto H (hH : M.mem H Y) : ∃ B, M.mem B C ∧ Rd_entry_d B H k := by
    obtain_dep ⟨g, gH⟩ := (target.map.range H).mp hH
    obtain_dep ⟨hgX, hg⟩ := (representatives g).mp (target.map.projection.input_mem_of_pairMember gH)
    obtain_dep ⟨n, a, D, f, _, haI, ha, space, hfX, hf, value⟩ :=
      js_measure_short_singleton_l Z source hL succ hgX hg
    obtain_dep ⟨B, hB, repr⟩ := ep_repr_exists_l Z family h limit ((h.indices a).mpr haI) ha space hfX hf
    exact ⟨B, hB, (read a f B H repr).mpr ⟨g, value, gH⟩⟩
  exact ⟨k, ⟨hk, onto⟩, relation, read⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
