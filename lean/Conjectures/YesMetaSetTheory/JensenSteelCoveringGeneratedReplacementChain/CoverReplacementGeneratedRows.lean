import Conjectures.YesMetaSetTheory.JensenSteelCoveringGeneratedReplacementChain.CoverReplacementAssembly
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax

/-! # 替换链的原活动行

每个新节点的第三坐标就是该次超幂复制产生的移位图。把它与两侧原载荷、
超幂和共同复合一起编码，才能在背景模型内分离包含整段有限路径的表。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate Js_replacement_generated_node_d / js_replacement_generated_node_m
    (ω p c X R d Y S χ) in M using Z, Z.1, (ZF.modelsKP Z), (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪rd_triple0_sat_l(p, c, d, χ) ∧ Smem_d(c, X, R) ∧ Smem_d(d, Y, S) ∧
    smap_sat_l(ω, c, d, X, Y, χ) ∧ (∃ A, ep_source_sat_l(ω, ω, A, X, R)) ∧
    (∃ B, ep_source_sat_l(ω, ω, B, Y, S))⟫

private set_predicate Js_replacement_factor_fields_d / js_replacement_factor_fields_m
    (ω κ κ' L L' F F' c d X Y χ r P P' Rₚ Rₚ' o o' j j' k h) in M using Z, Z.1, (ZF.modelsKP Z), (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪Smem_d(o, P, Rₚ) ∧ Smem_d(o', P', Rₚ') ∧
    it_ultra_sat_l(ω, κ, L, F, c, o, j) ∧ it_ultra_sat_l(ω, κ', L', F', d, o', j') ∧
    smap_sat_l(ω, c, o, X, P, j) ∧ smap_sat_l(ω, d, o', Y, P', j') ∧
    smap_sat_l(ω, o, o', P, P', k) ∧ smap_sat_l(ω, c, o', X, P', h) ∧
    it_comp_sat_l(j, k, h) ∧ it_comp_sat_l(χ, j', h) ∧ L ⊆ P ∧ L' ⊆ P' ∧
    (∀ a a', a ∈ L → (rd_entry0_sat_l(a, a', k) ↔ rd_entry0_sat_l(a, a', r))) ∧
    (∃ B, ep_source_sat_l(ω, ω, B, P, Rₚ)) ∧ (∃ B, ep_source_sat_l(ω, ω, B, P', Rₚ'))⟫

set_predicate Js_replacement_generated_edge_d / js_replacement_generated_edge_m
    (ω G C E C' E' r i l q p j j') in M using Z, Z.1, (ZF.modelsKP Z), (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪∃ b a u v κ κ' L L' F F' c X R d Y S χ o P Rₚ o' P' Rₚ' k h,
    rd_entry0_sat_l(i, b, G) ∧ rd_entry0_sat_l(l, a, G) ∧
    rd_entry0_sat_l(b, u, E) ∧ It_payload_d(u, κ, L, F) ∧ rd_entry0_sat_l(a, κ, C) ∧
    rd_entry0_sat_l(b, v, E') ∧ It_payload_d(v, κ', L', F') ∧ rd_entry0_sat_l(a, κ', C') ∧
    rd_triple0_sat_l(p, c, d, χ) ∧ Smem_d(c, X, R) ∧ Smem_d(d, Y, S) ∧
    rd_triple0_sat_l(q, o, o', k) ∧
    Js_replacement_factor_fields_d(ω, κ, κ', L, L', F, F', c, d, X, Y, χ, r,
      P, P', Rₚ, Rₚ', o, o', j, j', k, h)⟫

theoremₛ Js_replacement_generated_edge_d.make_l
    {ω G C E C' E' r i l q p j j' b a u v κ κ' L L' F F'
      c X R d Y S χ o P Rₚ o' P' Rₚ' k h : M.Domain}
    (ib : Rd_entry_d i b G) (la : Rd_entry_d l a G)
    (bu : Rd_entry_d b u E) (pay : It_payload_d u κ L F) (ac : Rd_entry_d a κ C)
    (bv : Rd_entry_d b v E') (pay' : It_payload_d v κ' L' F') (ac' : Rd_entry_d a κ' C')
    (tag : Rd_triple_d p c d χ) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (tag' : Rd_triple_d q o o' k)
    (step : Js_cover_replacement_factor_d Z ω κ κ' L L' F F' c d X Y χ r P P' Rₚ Rₚ' o o' j j' k h) :
    Js_replacement_generated_edge_d Z ω G C E C' E' r i l q p j j' := by
  have fields : Js_replacement_factor_fields_d Z ω κ κ' L L' F F' c d X Y χ r P P' Rₚ Rₚ' o o' j j' k h :=
    ⟨step.lower_code, step.upper_code, step.lower, step.upper, step.lower_map, step.upper_map,
      step.shift, step.composite, step.lower_square, step.upper_square, step.lower_support,
      step.upper_support, step.support, step.lower_source, step.upper_source⟩
  exact ⟨b, a, u, v, κ, κ', L, L', F, F', c, X, R, d, Y, S, χ, o, P, Rₚ, o', P', Rₚ', k, h,
    ib, la, bu, pay, ac, bv, pay', ac', tag, mx, my, tag', fields⟩

/-- 两端都由节点表中的原编码确定。三元组单值性同时识别新节点的移位，
    不需要从共同复合图中消去可能不满射的超幂箭头。 -/
theoremₛ Js_replacement_generated_edge_d.read_l
    {ω G C E C' E' r i l q p j j' b a c X R d Y S χ o P Rₚ o' P' Rₚ' k : M.Domain}
    (edge : Js_replacement_generated_edge_d Z ω G C E C' E' r i l q p j j')
    (Gfn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G) (ib : Rd_entry_d i b G) (la : Rd_entry_d l a G)
    (tag : Rd_triple_d p c d χ) (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (tag' : Rd_triple_d q o o' k) (nx : Smem_d (kp_pair_l (ZF.modelsKP Z)) o P Rₚ) (ny : Smem_d (kp_pair_l (ZF.modelsKP Z)) o' P' Rₚ') :
    ∃ u v κ κ' L L' F F' h,
      Rd_entry_d b u E ∧ It_payload_d u κ L F ∧ Rd_entry_d a κ C ∧
      Rd_entry_d b v E' ∧ It_payload_d v κ' L' F' ∧ Rd_entry_d a κ' C' ∧
      Js_cover_replacement_factor_d Z ω κ κ' L L' F F' c d X Y χ r P P' Rₚ Rₚ' o o' j j' k h := by
  obtain_dep ⟨b₀, a₀, u, v, κ, κ', L, L', F, F', c₀, X₀, R₀, d₀, Y₀, S₀, χ₀,
    o₀, P₀, T₀, o₁, P₁, T₁, k₀, h, ib₀, la₀, bu, pay, ac, bv, pay', ac', tag₀, mx₀, my₀,
    tag₁, data⟩ := edge
  have eb := Gfn.2 i b₀ b ib₀ ib
  have ea := Gfn.2 l a₀ a la₀ la
  obtain ⟨ec, ed, ex⟩ := tag₀.unique_l tag
  obtain ⟨eo, eo', ek⟩ := tag₁.unique_l tag'
  subst b₀ a₀ c₀ d₀ χ₀ o₀ o₁ k₀
  obtain_dep ⟨nx₀, ny₀, lo, up, lm, um, shift, both, lc, uc, ls, us, supp, src, dst⟩ := data
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mx₀.1 mx.1
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) my₀.1 my.1
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) nx₀.1 nx.1
  obtain ⟨rfl, rfl⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) ny₀.1 ny.1
  exact ⟨u, v, κ, κ', L, L', F, F', h, bu, pay, ac, bv, pay', ac',
    nx, ny, lo, up, lm, um, shift, both, lc, uc, ls, us, supp, src, dst⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
