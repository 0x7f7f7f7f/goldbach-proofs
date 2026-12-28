import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax

/-! # §5.22 根图交换方块上的公式真值

令原坍塌逆图在右根上分解为代表求值图与原因子。对同一组实际赋值，
沿复合图构造终点赋值，并用交换方块读出它也是沿因子运输的赋值。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 在指定内部公式码集合上复现 ``Smap_d`` 的赋值与真值接口。 -/
structure Smap_code_set_d (ω c d X Y j A : M.Domain) : Prop where
  graph : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y
  preserves : ∀ a, M.mem a A → ∀ f g,
    M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω X →
    M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g ω Y →
    Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω j f g →
    (Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a f ↔ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω d a g)

/-- 完整内部初等图限制到任何包含于规范公式码集的集合。 -/
private theoremₛ js_root_map_code_set_l
    {ω c d X Y j A : M.Domain}
    (h : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (hA : ∀ C, Scode_d (kp_pair_l (ZF.modelsKP Z)) ω C → M.MemberSubset A C) :
    Smap_code_set_d Z ω c d X Y j A := by
  obtain_dep ⟨hj, C, hC, sat⟩ := h
  exact ⟨hj, fun a ha f g hf hg hfg => sat a f g (hA C hC a ha) hf hg hfg⟩

/-- 根图消去：若因子与复合根图都在同一公式码集合上保存真值，则右根也保存。 -/
private theoremₛ js_root_factor_code_set_l
    {ω c d e X Y W j k l A : M.Domain}
    (right : Fn0_d X Y j)
    (factor : Smap_code_set_d Z ω d e Y W k A)
    (root : Smap_code_set_d Z ω c e X W l A)
    (square : ∀ x y z, Rd_entry_d x y j → Rd_entry_d y z k → Rd_entry_d x z l) :
    Smap_code_set_d Z ω c d X Y j A := by
  have rightFn := fn0_function_l (ZF.modelsKP Z) right
  have rightInj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y := by
    refine ⟨rightFn, ?_⟩
    intro x x' y hxy hx'y
    have hy : M.mem y Y := rightFn.output_mem_of_pairMember hxy
    obtain_dep ⟨z, _, hyz⟩ := factor.graph.1.2.2 y hy
    have hxz : Rd_entry_d x z l :=
      square x y z hxy hyz
    have hx'z : Rd_entry_d x' z l :=
      square x' y z hx'y hyz
    exact root.graph.2 x x' z hxz hx'z
  refine ⟨rightInj, ?_⟩
  intro a ha f g hf hg hfg
  obtain_dep ⟨h, hh, hfl⟩ := smap_assign_exists_l (kp_pair_l (ZF.modelsKP Z)) Z root.graph.1 hf
  have hhk : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω k g h := by
    intro i hi x y hgx hky
    obtain_dep ⟨u, hu, hiu⟩ := hf.2.2 i hi
    obtain_dep ⟨v, _, huv⟩ := rightFn.2.2 u hu
    have hgv := hfg i hi u v hiu huv
    have same := hg.1.2 i v x hgv hgx
    exact hfl i hi u y hiu (square u x y (same ▸ huv) hky)
  exact (root.preserves a ha f h hf hh hfl).trans
    (factor.preserves a ha g h hg hh hhk).symm

/-- 完整初等的坍塌逆图与指定公式码上的原因子，给出右根在该批公式上的保存。 -/
theoremₛ js_cover_countable_right_root_factor_lift_l
    {ω c d e X Y W j k ψ A : M.Domain}
    (right : Fn0_d X Y j)
    (factor : Smap_code_set_d Z ω d e Y W k A)
    (collapse : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c e X W ψ)
    (codes : ∀ C, Scode_d (kp_pair_l (ZF.modelsKP Z)) ω C → M.MemberSubset A C)
    (square : ∀ x y z, Rd_entry_d x y j → Rd_entry_d y z k → Rd_entry_d x z ψ) :
    Smap_code_set_d Z ω c d X Y j A :=
  js_root_factor_code_set_l Z right factor (js_root_map_code_set_l Z collapse codes) square

/-- 因子是实际良基扩张子超幂的零度分支。沿同一交换方块消去超幂箭头，
    得到右根对全部内部公式的真值保持。 -/
theoremₛ js_cover_countable_right_root_ultrapower_full_l
    {ω c d e X Y R W S j k ψ κ L F : M.Domain}
    (right : Fn0_d X Y j)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) e W S)
    (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F d e k)
    (collapse : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c e X W ψ)
    (square : ∀ x y z, Rd_entry_d x y j → Rd_entry_d y z k → Rd_entry_d x z ψ) :
    Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j := by
  obtain_dep ⟨C, codes, _⟩ := collapse.2
  have subset D (hD : Scode_d (kp_pair_l (ZF.modelsKP Z)) ω D) : M.MemberSubset C D :=
    fun a ha => scode_unique_l (kp_pair_l (ZF.modelsKP Z)) Z.1 codes hD ▸ ha
  have factor := js_root_map_code_set_l Z (ultra.elementary_l Z source.1 target.1) subset
  have lifted := js_cover_countable_right_root_factor_lift_l Z right factor collapse subset square
  exact ⟨lifted.graph, C, codes, fun a f g ha hf hg hfg => lifted.preserves a ha f g hf hg hfg⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
