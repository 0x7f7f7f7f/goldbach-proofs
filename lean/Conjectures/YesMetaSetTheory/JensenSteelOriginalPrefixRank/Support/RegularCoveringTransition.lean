import Conjectures.YesMetaSetTheory.JensenSteelOriginalPrefixRank.Support.RegularCoveringCofinalRows
import YesMetaZFC.Model.SetTheory.Embedding.Range
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

/-! # Stacking 3.4 的原坍塌转移与序数截面

同一壳链的两张逆坍塌形成交换三角形。先在两个传递坍塌的整个载体上
构造初等转移，再限制到原栈的序数部分。限制图的逆是该值域截面的
实际 Mostowski 坍塌。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 两个原壳之间的转移在传递载体上保持全部内部公式。每条边仍由原图中
    同一个代表给出，所以限制在栈上时可用原共尾行的值域见证。 -/
theoremₛ stacking_covering_transition_map_l
    {ω γ T c R seed B Q towerGraph a b X Y P N f g : M.Domain}
    (hw : M.IsOmega ω) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) c T R)
    (tower : Stacking_regular_covering_tower_d (kp_pair_l (ZF.modelsKP Z)) ω γ c T R seed B Q towerGraph)
    (ab : M.mem a b) (aX : Rd_entry_d a X towerGraph) (bY : Rd_entry_d b Y towerGraph)
    (fIso : Mc_iso_d X P f) (gIso : Mc_iso_d Y N g) :
    ∃ p Rp n Rn j, Smem_d (kp_pair_l (ZF.modelsKP Z)) p P Rp ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) n N Rn ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω p n P N j ∧
      ∀ x y, Rd_entry_d x y j ↔ ∃ t, Rd_entry_d t x f ∧ Rd_entry_d t y g := by
  obtain_dep ⟨d, S, _, _, subX, elemX, _, _, _, _, _⟩ := tower.stages a X aX
  obtain_dep ⟨e, U, _, _, subY, elemY, _, _, _, _, _⟩ := tower.stages b Y bY
  obtain_dep ⟨p, Rp, k, src, _, _, rk, mapK⟩ := mc_smaps_l Z hw fIso (smem_sub_l (kp_pair_l (ZF.modelsKP Z)) dst subX)
  obtain_dep ⟨n, Rn, l, mid, _, _, rl, mapL⟩ := mc_smaps_l Z hw gIso (smem_sub_l (kp_pair_l (ZF.modelsKP Z)) dst subY)
  have kg := mapK.target_sub_l (kp_pair_l (ZF.modelsKP Z)) Z.1 subX elemX
  have lg := mapL.target_sub_l (kp_pair_l (ZF.modelsKP Z)) Z.1 subY elemY
  have sub := tower.increasing a b X Y ab aX bY
  obtainₛ j, fn, read := ⟪x ∈ P ↦ y ∈ N | ∃ t, Rd_entry_d(t,x,f) ∧ Rd_entry_d(t,y,g)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro x xP
    obtain ⟨t, tx⟩ := fIso.onto x xP
    obtain ⟨y, _, ty⟩ := gIso.function.2.1 t (sub t (fIso.function.bound_l tx).1)
    exact ⟨y, t, tx, ty⟩
  case unique =>
    rintro x _ y z ⟨t, tx, ty⟩ ⟨s, sx, sz⟩
    have eq := fIso.injective t s x tx sx
    exact (fn0_function_l (ZF.modelsKP Z) gIso.function).1.2 t y z ty (eq.symm ▸ sz)
  case bound =>
    rintro _ _ _ ⟨t, _, ty⟩
    exact (gIso.function.bound_l ty).2
  have comm x y t (xy : Rd_entry_d x y j) (yt : Rd_entry_d y t l) : Rd_entry_d x t k := by
    obtain ⟨_, s, sx, sy⟩ := (read x y).mp xy
    have eq := gIso.injective s t y sy ((rl t y).mp yt)
    exact (rk t x).mpr (eq ▸ sx)
  exact ⟨p, Rp, n, Rn, j, src, mid, smap_factor_l (kp_pair_l (ZF.modelsKP Z)) Z kg lg fn comm,
    fun x y => (read x y).trans ⟨And.right, fun ⟨t, tx, ty⟩ => ⟨(fIso.function.bound_l tx).2, t, tx, ty⟩⟩⟩

include Z in
private theoremₛ stacking_covering_collapse_trace_l
    {γ a X P f : M.Domain} (oa : M.IsOrdinal a) (γX : M.mem γ X)
    (trace : ∀ x, M.mem x a ↔ M.mem x γ ∧ M.mem x X)
    (trP : M.TransitiveSet P) (iso : Mc_iso_d X P f) :
    Rd_entry_d γ a f ∧ ∀ x, M.mem x a → Rd_entry_d x x f := by
  let kpi := ZF.models_kpi_l Z
  have sub : M.MemberSubset a X := fun x hx => ((trace x).mp hx).2
  have fixed x (hx : M.mem x a) : Rd_entry_d x x f := by
    obtain ⟨y, _, xy⟩ := iso.function.2.1 x (sub x hx)
    have eq := mc_fixed_transitive_l kpi oa.transitive sub hx (iso.toMc_map_d.canonical_l kpi trP xy)
    exact eq.symm ▸ xy
  obtain ⟨b, bP, γb⟩ := iso.function.2.1 γ γX
  have eq : b = a := Z.1.eq_of_same_members b a fun x => ⟨fun xb => by
    obtain ⟨t, tx⟩ := iso.onto x (trP b bP x xb)
    have ta := (trace t).mpr ⟨(iso.member t γ x b tx γb).mpr xb, (iso.function.bound_l tx).1⟩
    exact ((fn0_function_l (ZF.modelsKP Z) iso.function).1.2 t x t tx (fixed t ta)).symm ▸ ta,
    fun xa => (iso.member x γ x b (fixed x xa) γb).mp ((trace x).mp xa).1⟩
  exact ⟨eq ▸ γb, fixed⟩

include Z in
/-- 截迹固定点给出原转移的临界坐标。特别地，β 已经有原像 α，
    α 以下的每个序数参数也是同一原转移的固定点。 -/
theoremₛ stacking_covering_transition_coordinates_l
    {γ a b X Y P N f g j : M.Domain}
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (ab : M.mem a b)
    (γX : M.mem γ X) (γY : M.mem γ Y)
    (traceA : ∀ x, M.mem x a ↔ M.mem x γ ∧ M.mem x X)
    (traceB : ∀ x, M.mem x b ↔ M.mem x γ ∧ M.mem x Y)
    (trP : M.TransitiveSet P) (trN : M.TransitiveSet N)
    (fIso : Mc_iso_d X P f) (gIso : Mc_iso_d Y N g)
    (read : ∀ x y, Rd_entry_d x y j ↔ ∃ t, Rd_entry_d t x f ∧ Rd_entry_d t y g) :
    Rd_entry_d a b j ∧ ∀ x, M.mem x a → Rd_entry_d x x j := by
  obtain ⟨γa, fixedA⟩ := stacking_covering_collapse_trace_l Z oa γX traceA trP fIso
  obtain ⟨γb, fixedB⟩ := stacking_covering_collapse_trace_l Z ob γY traceB trN gIso
  exact ⟨(read a b).mpr ⟨γ, γa, γb⟩,
    fun x hx => (read x x).mpr ⟨x, fixedA x hx, fixedB x (ob.transitive a ab x hx)⟩⟩

/-- 原转移的序数截面恰为 `ran j ∩ lamB`，其中 `lamB` 是目标原栈的
    实际序数高度。逆图把这一截面坍塌成源栈的实际序数高度。 -/
theoremₛ stacking_covering_transition_ordinal_section_l
    {ω p Rp n Rn P N j StackA StackB lamA lamB : M.Domain}
    (hw : M.IsOmega ω) (trP : M.TransitiveSet P) (trN : M.TransitiveSet N)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) p P Rp) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) n N Rn) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω p n P N j)
    (stack : Rd_entry_d StackA StackB j) (heightA : Ra_height_d lamA StackA)
    (heightB : Ra_height_d lamB StackB) :
    ∃ cut part inv, M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) part lamA cut ∧ Mc_iso_d cut lamA inv ∧
      (∀ x y, Rd_entry_d x y part ↔ M.mem x lamA ∧ Rd_entry_d x y j) ∧
      (∀ y, M.mem y cut ↔ M.mem y lamB ∧ ∃ x, Rd_entry_d x y j) ∧
      ∀ x y, Rd_entry_d y x inv ↔ Rd_entry_d x y part := by
  have rel x y u v (xu : Rd_entry_d x u j) (yv : Rd_entry_d y v j) : M.mem x y ↔ M.mem u v :=
    map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst xu yv
  have cutMem x y (xy : Rd_entry_d x y j) : M.mem x lamA ↔ M.mem y lamB := by
    refine (heightA x).trans ((and_congr (rel x StackA y StackB xy stack) ⟨?_, ?_⟩).trans (heightB y).symm)
    · exact map.ordinal_l Z hw trP trN src dst xy
    · exact mem_embedding_ordinal_l (ZF.modelsKP Z) trP map.1 rel xy
  have subA : M.MemberSubset lamA P := fun x hx =>
    trP StackA (map.1.1.input_mem_of_pairMember stack) x ((heightA x).mp hx).1
  obtainₛ part, restr := ⟪j ↾ lamA⟫ using (kp_pair_l (ZF.modelsKP Z))
  have restricted := restr.isSetFunctionFromTo map.1.1 subA
  obtainₛ cut, range := ⟪ranₛ(part)⟫ using (kp_pair_l (ZF.modelsKP Z)) via restricted
  have rfn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) part lamA cut := by
    refine ⟨restricted.1, restricted.2.1, fun x hx => ?_⟩
    obtain ⟨y, _, xy⟩ := restricted.2.2 x hx
    exact ⟨y, (range y).mpr ⟨x, xy⟩, xy⟩
  have original {x y : M.Domain} (xy : Rd_entry_d x y part) := ((restr.2 x y).mp xy).2
  have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) part lamA cut :=
    ⟨⟨rfn, fun x y z xz yz => map.1.2 x y z (original xz) (original yz)⟩,
      fun y hy => ((range y).mp hy).imp fun x xy => ⟨rfn.input_mem_of_pairMember xy, xy⟩⟩
  obtainₛ inv, ibij, inverse := ⟪invₛ(part)⟫ via bij
  have iso : Mc_iso_d cut lamA inv := ⟨⟨fn0_of_function_l (ZF.modelsKP Z) ibij.1.1,
    fun x hx => (ibij.2 x hx).imp fun _ hy => hy.2,
    fun y v x u yx vu => (rel x u y v (original ((inverse y x).mp yx)) (original ((inverse v u).mp vu))).symm⟩,
    ibij.1.2⟩
  have inverseEntries x y : Rd_entry_d y x inv ↔ Rd_entry_d x y part :=
    ⟨fun yx => (inverse y x).mp yx, fun xy => (inverse y x).mpr xy⟩
  refine ⟨cut, part, inv, bij, iso, restr.2, fun y => (range y).trans ⟨?_, ?_⟩, inverseEntries⟩
  · rintro ⟨x, xy⟩
    exact ⟨(cutMem x y (original xy)).mp (rfn.input_mem_of_pairMember xy), x, original xy⟩
  · rintro ⟨hy, x, xy⟩
    exact ⟨x, (restr.2 x y).mpr ⟨(cutMem x y xy).mpr hy, xy⟩⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
