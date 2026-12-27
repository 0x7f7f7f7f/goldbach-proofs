import YesMetaZFC.SetTheory.LargeCardinal.Extender.CopySuccessor

/-! # 替换超幂的移位映射与共同复合图

MSS 3.13 的移位在两侧原商上定义；将它与两侧传递坍塌共轭。
上方商的良基性沿原商复制回传，因此两条实际超幂边只需一次良基性输入。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

structure Js_cover_replacement_factor_d
    (ω κ κ' L L' F F' c d X Y χ r P P' Rₚ Rₚ' o o' j j' k h : M.Domain) : Prop where
  lower_code : Smem_d (kp_pair_l (ZF.modelsKP Z)) o P Rₚ
  upper_code : Smem_d (kp_pair_l (ZF.modelsKP Z)) o' P' Rₚ'
  lower : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c o j
  upper : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ' L' F' d o' j'
  lower_map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c o X P j
  upper_map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d o' Y P' j'
  shift : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω o o' P P' k
  composite : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c o' X P' h
  lower_square : It_comp_d j k h
  upper_square : It_comp_d χ j' h
  lower_support : M.MemberSubset L P
  upper_support : M.MemberSubset L' P'
  support : ∀ a a', M.mem a L → (Rd_entry_d a a' k ↔ Rd_entry_d a a' r)
  lower_source : ∃ K, Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K P Rₚ
  upper_source : ∃ K, Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K P' Rₚ'

private theoremₛ js_cover_replacement_square_l
    {ω c d o o' X Y P P' j j' χ k : M.Domain}
    (left : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c o X P j) (right : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d o' Y P' j')
    (base : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y χ) (shift : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω o o' P P' k)
    (commute : ∀ x x' y y', Rd_entry_d x x' χ → Rd_entry_d x y j →
      Rd_entry_d x' y' j' → Rd_entry_d y y' k) :
    ∃ h, Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c o' X P' h ∧ It_comp_d j k h ∧ It_comp_d χ j' h := by
  obtain_dep ⟨h, hh, comp⟩ := it_comp_elementary_l Z left shift
  refine ⟨h, hh, comp, comp.1, fun x z => ⟨?_, ?_⟩⟩
  · intro xz
    obtain_dep ⟨y, xy, yz⟩ := (comp.2 x z).mp xz
    obtain_dep ⟨x', hx', xx'⟩ := base.1.1.2.2 x (left.1.1.input_mem_of_pairMember xy)
    obtain_dep ⟨z', _, x'z'⟩ := right.1.1.2.2 x' hx'
    have eq := shift.1.1.1.2 y z' z (commute x x' y z' xx' xy x'z') yz
    exact ⟨x', xx', eq ▸ x'z'⟩
  · rintro ⟨x', xx', x'z⟩
    obtain_dep ⟨y, _, xy⟩ := left.1.1.2.2 x (base.1.1.input_mem_of_pairMember xx')
    exact (comp.2 x z).mpr ⟨y, xy, commute x x' y z xx' xy x'z⟩

/-- 坍塌已指定的两侧原商，保留两条原扩张子超幂边。移位在支撑以下与
    原反射逐点相等，并与这两条超幂箭头组成同一张内部复合图。 -/
theoremₛ js_cover_replacement_collapse_l
    {ω κ κ' K K' L L' X R Y S F F' c d χ
      N R₀ N' R₁ b b' r J O H A p T V q e C W J' O' H' A' p' T' V' q' e' C' W' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ' K' Y S)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (base : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y χ) (crit : Rd_entry_d κ κ' χ)
    (owner : M.TransitiveSet N) (owner' : M.TransitiveSet N')
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N R₀) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' R₁) (reflects : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' r)
    (ωN : M.mem ω N) (len : Rd_entry_d L L' r) (extender : Rd_entry_d F F' r)
    (κt : M.TransitiveSet κ) (Lt : M.TransitiveSet L)
    (family : Em_source_d ω κ L X F) (family' : Em_source_d ω κ' L' Y F')
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F) (coherent' : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ' L' Y F')
    (atoms : Ea_atoms_d ω κ L F) (atoms' : Ea_atoms_d ω κ' L' F')
    (normal : En_source_d ω κ L X F) (normal' : En_source_d ω κ' L' Y F')
    (system : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X R F J O H A p T V) (limit : Di_limit_d A p T V q C W)
    (model : Smdl_d (kp_pair_l (ZF.modelsKP Z)) e C W)
    (system' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ' L' Y S F' J' O' H' A' p' T' V') (limit' : Di_limit_d A' p' T' V' q' C' W')
    (model' : Smdl_d (kp_pair_l (ZF.modelsKP Z)) e' C' W') (raw : Ec_limit_d Z ω c X d Y χ r q q' e C W e' C' W')
    (wf' : Wf_rel_d C' W') :
    ∃ P P' Rₚ Rₚ' o o' j j' k h, Js_cover_replacement_factor_d Z
      ω κ κ' L L' F F' c d X Y χ r P P' Rₚ Rₚ' o o' j j' k h := by
  obtain_dep ⟨τ, _, _, τmap, _, _, copy, _, _, descends⟩ := raw
  have elem := system.toEp_graph_d.elementary_l Z source family coherent
  have elem' := system'.toEp_graph_d.elementary_l Z target family' coherent'
  obtain_dep ⟨_, c₀, i, P, g, _, o, Rₚ, j, mx₀, hi, const, _, wc, bij, mp, mg, _, _, _, hj, js, next⟩ :=
    ep_collapse_l Z source family system limit model elem (descends wf')
  obtain_dep ⟨_, d₀, i', P', g', _, o', Rₚ', j', my₀, hi', const', _, wc', bij', mp', mg', _, _, _, hj', js', next'⟩ :=
    ep_collapse_l Z target family' system' limit' model' elem' wf'
  have ec := (smem_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 mx₀ mx).1
  have ed := (smem_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 my₀ my).1
  subst c₀ d₀
  obtain_dep ⟨k, hk, low, high, identifies, fixes⟩ :=
    ep_copy_collapse_l Z source target mx my base crit owner owner' mn mn' reflects ωN len extender
      κt Lt family family' coherent coherent' atoms atoms' normal normal' system limit system' limit'
      τmap copy model mp wc bij wc' bij' mg'
  have commute x x' y y' (xx' : Rd_entry_d x x' χ) (xy : Rd_entry_d x y j) (x'y' : Rd_entry_d x' y' j') :
      Rd_entry_d y y' k := by
    obtain_dep ⟨_, E, xE, Ey⟩ := (js x y).mp xy
    obtain_dep ⟨_, E', x'E', E'y'⟩ := (js' x' y').mp x'y'
    obtain_dep ⟨u, a, B, f, D, _, sf, fc, fB, pair, uE⟩ := const x E xE
    obtain_dep ⟨u', a', B', f', D', _, sf', fc', fB', pair', u'E'⟩ := const' x' E' x'E'
    exact (identifies E E' y y' Ey E'y').mpr (ep_copy_constant_l Z source target mx my base crit
      owner owner' mn mn' reflects ωN len extender family family' system limit system' limit' copy
      xx' (sf.function_l source.transitive) fc ⟨u, B, pair, fB, uE⟩
      (sf'.function_l target.transitive) fc' ⟨u', B', pair', fB', u'E'⟩)
  obtain_dep ⟨h, hh, lhs, rhs⟩ := js_cover_replacement_square_l Z hj hj' base hk commute
  have support a a' (ha : M.mem a L) : Rd_entry_d a a' k ↔ Rd_entry_d a a' r := by
    refine ⟨?_, fixes a a' ha⟩
    intro kaa'
    obtain_dep ⟨v, _, rav⟩ := reflects.1.1.2.2 a
      (owner L (reflects.1.1.input_mem_of_pairMember len) a ha)
    exact hk.1.1.1.2 a v a' (fixes a v ha rav) kaa' ▸ rav
  have lower : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F c o j :=
    ⟨X, R, P, Rₚ, J, O, H, A, p, T, V, q, e, C, W, i, g, mx, mp,
      system, limit, model, wc, bij, mg, hi, const, hj, hj.1.1.1.1, fun x y => (js x y).trans
        ⟨And.right, fun ⟨z, xz, zy⟩ => ⟨hi.1.1.input_mem_of_pairMember xz, z, xz, zy⟩⟩⟩
  have upper : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ' L' F' d o' j' :=
    ⟨Y, S, P', Rₚ', J', O', H', A', p', T', V', q', e', C', W', i', g', my, mp',
      system', limit', model', wc', bij', mg', hi', const', hj', hj'.1.1.1.1, fun x y => (js' x y).trans
        ⟨And.right, fun ⟨z, xz, zy⟩ => ⟨hi'.1.1.input_mem_of_pairMember xz, z, xz, zy⟩⟩⟩
  exact ⟨P, P', Rₚ, Rₚ', o, o', j, j', k, h, mp, mp', lower, upper, hj, hj', hk,
    hh, lhs, rhs, low, high, support, next, next'⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
