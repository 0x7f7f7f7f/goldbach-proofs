import Conjectures.YesMetaSetTheory.JensenSteelCoveringWeaselFirstStepFactor.SupportRestriction
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Ultrapower
import YesMetaZFC.Model.SetTheory.DirectedSystem.ElementaryFactor

/-! # 支撑限制超幂到原超幂的初等因子

对保留的每个支撑，限制后和原来的分量用同一个规范商。原投影在保留
分量上的限制组成初等锥，因此诱导将 [a,f] 送到原 [a,f] 的实际集合图。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ ep_support_factor_l
    {ω κ K L X R F B J O U A p T V q c C W : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (family : Em_source_d ω κ L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F)
    (below : M.MemberSubset B L)
    (full : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O U A p T V)
    (limit : Di_limit_d A p T V q C W) (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c C W) :
    ∃ H G J₀ O₀ U₀ A₀ p₀ T₀ V₀ q₀ c₀ C₀ W₀ g,
      Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω B H ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) G F H ∧ Em_source_d ω κ B X G ∧
      Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ B X R G J₀ O₀ U₀ A₀ p₀ T₀ V₀ ∧
      Di_limit_d A₀ p₀ T₀ V₀ q₀ C₀ W₀ ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c₀ C₀ W₀ ∧
      Di_elementary_d (kp_pair_l (ZF.modelsKP Z)) ω O₀ A₀ p₀ T₀ V₀ ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c₀ c C₀ C g ∧
      ∀ a f E E', Ep_repr_d q₀ a f E → (Rd_entry_d E E' g ↔ Ep_repr_d q a f E') := by
  obtain_dep ⟨H, G, supports, restriction, family₀, coherent₀⟩ :=
    ep_support_restriction_l Z source.omega below family coherent
  obtain_dep ⟨J₀, O₀, U₀, A₀, p₀, T₀, V₀, q₀, c₀, C₀, W₀, small, limit₀, model₀, elem₀⟩ :=
    ep_ultrapower_l Z source family₀ coherent₀
  obtain_dep ⟨_, codes⟩ := full.codes
  obtain_dep ⟨_, codes₀⟩ := small.codes
  have elem := full.toEp_graph_d.elementary_l Z source family coherent
  have oldRow {a d} (ad : Rd_entry_d a d U₀) : Rd_entry_d a d U := by
    obtain_dep ⟨n, hn, ha, inj⟩ := (small.indices a).mp (codes₀.bound_l ad).1
    have haJ := (full.indices a).mpr ⟨n, hn, ha.mono_target_l below, inj⟩
    obtain_dep ⟨d', _, ad'⟩ := codes.2.1 a haJ
    obtain_dep ⟨m, D, P, pool, r, Q, S, hm, hb, space, aP, reps, comp⟩ := small.components a d ad
    have original : Ep_component_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F a d :=
      ⟨m, D, P, pool, r, Q, S, hm, hb.mono_target_l below, space, ((restriction.2 a P).mp aP).2, reps, comp⟩
    have same := ep_component_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 family original (full.components a d' ad')
    exact same.symm ▸ ad'
  have inside : M.MemberSubset A₀ A := by
    intro u hu
    obtain_dep ⟨a, B', tag, d, D, S, ad, code, hB'⟩ := (small.nodes u).mp hu
    exact (full.nodes u).mpr ⟨a, B', tag, d, D, S, oldRow ad, code, hB'⟩
  have arrow {u v} (uv : Rd_entry_d u v T₀) : Rd_entry_d u v T := by
    obtain_dep ⟨hu, hv, a, b, P, Q, up, vq, m, n, r, f, g, hm, hn, hr, hb, hba, hf, hg, pull⟩ :=
      (small.arrows u v).mp uv
    exact (full.arrows u v).mpr ⟨inside u hu, inside v hv, a, b, P, Q, up, vq, m, n, r, f, g,
      hm, hn, hr, hb.mono_target_l below, cp0_mono_l below hba, hf, hg, pull⟩
  obtainₛ r, restr := ⟪q ↾ A₀⟫ using (kp_pair_l (ZF.modelsKP Z))
  have hr := restr.isSetFunctionFromTo (fn0_function_l (ZF.modelsKP Z) limit.projection) inside
  have commute u v E E' (uv : Rd_entry_d u v T₀)
      (uE : Rd_entry_d u E r) (vE' : Rd_entry_d v E' r) : E = E' :=
    limit.commute_l full.diagram (arrow uv) ((restr.2 u E).mp uE).2 ((restr.2 v E').mp vE').2
  have cone a d P S (stage : Di_stage_d (kp_pair_l (ZF.modelsKP Z)) A₀ p₀ V₀ a d P S) :
      ∃ k, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d c P C k ∧ ∀ x y, Rd_entry_d x y k ↔ M.mem x P ∧ Rd_entry_d x y r := by
    obtain_dep ⟨x, hx⟩ := stage.1.2.1
    have aJ := (small.projection.bound_l ((stage.2.1 x).mp hx).2).2
    obtain_dep ⟨b, _, ab⟩ := codes₀.2.1 a aJ
    obtain_dep ⟨_, _, _, _, _, D, R', _, _, _, _, _, comp⟩ := small.components a b ab
    obtain_dep ⟨v, _, hv, _, tag, _⟩ := ep_tag_l Z source.omega small.codes small.nodes small.index
      small.toEg_graph_d.label_l small.toEg_graph_d.relation_l stage ab comp.code
    obtain_dep ⟨s, hs, stageMap⟩ := ep_stage_embedding_l Z source.omega full.toEg_graph_d full.diagram
      limit elem model (oldRow ab) comp.code
    obtain_dep ⟨k, hk, spec⟩ := smap_comp_l (kp_pair_l (ZF.modelsKP Z)) Z hv hs
    refine ⟨k, hk, fun x y => (spec x y).trans (and_congr_right fun hx => ?_)⟩
    constructor
    · rintro ⟨D', xv, sy⟩
      obtain_dep ⟨_, u, pair, uy⟩ := (stageMap D' y).mp sy
      have same := kpair_unique_l M Z.1 ((tag x D').mp xv).2 pair
      exact (restr.2 x y).mpr ⟨((stage.2.1 x).mp hx).1, same.symm ▸ uy⟩
    · intro xy
      obtain_dep ⟨D', hD', xv⟩ := hv.1.1.2.2 x hx
      exact ⟨D', xv, (stageMap D' y).mpr ⟨hD', x, ((tag x D').mp xv).2, ((restr.2 x y).mp xy).2⟩⟩
  obtain_dep ⟨g, hg, law, _⟩ := di_factor_elementary_l Z source.omega small.diagram limit₀ elem₀
    model₀ model (fn0_of_function_l (ZF.modelsKP Z) hr) commute cone
  have forward {a f E E'} (smallRep : Ep_repr_d q₀ a f E) (edge : Rd_entry_d E E' g) :
      Ep_repr_d q a f E' := by
    obtain_dep ⟨u, P, tag, hf, uE⟩ := smallRep
    obtain_dep ⟨y, _, uy⟩ := hr.2.2 u (limit₀.projection.bound_l uE).1
    have same := hg.1.1.1.2 E y E' (law u E y uE uy) edge
    exact ⟨u, P, tag, hf, same ▸ ((restr.2 u y).mp uy).2⟩
  refine ⟨H, G, J₀, O₀, U₀, A₀, p₀, T₀, V₀, q₀, c₀, C₀, W₀, g,
    supports, restriction, family₀, small, limit₀, model₀, elem₀, hg, fun a f E E' smallRep =>
      ⟨forward smallRep, ?_⟩⟩
  intro oldRep
  obtain_dep ⟨u, P, tag, hf, uE⟩ := smallRep
  obtain_dep ⟨y, _, Ey⟩ := hg.1.1.2.2 E (limit₀.projection.bound_l uE).2
  have other := forward (⟨u, P, tag, hf, uE⟩ : Ep_repr_d q₀ a f E) Ey
  obtain_dep ⟨_, n, hn, ha, D, sp, fn⟩ := other.source_l Z family full limit
  obtain_dep ⟨V', row⟩ := family.total n a hn ha
  have eq := rp_eq_refl_l (family.at_l Z.1 row ha sp).base fn
  exact (ep_repr_atoms_l Z family full limit row other oldRep).1.mpr eq ▸ Ey

end YesMetaZFC.SetTheory.LargeCardinal
