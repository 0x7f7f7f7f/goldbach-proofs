import Conjectures.YesMetaSetTheory.JensenSteelOriginalPrefixRank.Support.RegularCoveringTransition
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFinite

/-! # Stacking 3.4 右侧局部规范壳的原像

在原转移值域中重建有限实参，然后用有界的规范 Skolem 求值反射到源行。
由实际有限图和求值唯一性证明目标局部壳仍在原转移值域中。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 目标规范选值的有界断言回到源行，源选值的像由目标良序中的唯一性确定。 -/
theoremₛ stacking_covering_skolem_value_preimage_l
    {ω p Rp n Rn P N j A B C D L Q u v a b i r s t y : M.Domain}
    (hw : M.IsOmega ω) (trP : M.TransitiveSet P) (trN : M.TransitiveSet N)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) p P Rp) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) n N Rn) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω p n P N j)
    (pred : Rd_entry_d A B j) (row : Rd_entry_d C D j) (order : Rd_entry_d L Q j)
    (param : Rd_entry_d u v j) (formula : Rd_entry_d a b j) (index : Rd_entry_d i r j)
    (args : Rd_entry_d s t j) (wo : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) Q D)
    (yD : M.mem y D) (value : Ra_sw_val_d (ZF.modelsKP Z) B D Q v b r t y) :
    ∃ x, M.mem x C ∧ Rd_entry_d x y j ∧ Ra_sw_val_d (ZF.modelsKP Z) A C L u a i s x := by
  let φ : Delta0UnarySchema 7 := {
    code := closedₛ ra_sw_val0_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) .newest
    delta0 := deltaₛ ra_sw_val0_delta_l .. }
  let ρ (A C L u a i s : M.Domain) : Env M 7 :=
    ⟨Fin.cases A (Fin.cases C (Fin.cases L (Fin.cases u (Fin.cases a (Fin.cases i (fun _ => s)))))), fun _ => u⟩
  have read A C L u a i s x : Formula.satisfies ((ρ A C L u a i s).push x) φ.code.erase ↔
      Ra_sw_val_d (ZF.modelsKP Z) A C L u a i s x := by
    simp only [schema_read, φ, ra_sw_val0_sat_l (ZF.modelsKP Z), ra_sw_val0_iff_l] <;> rfl
  have related h : Rd_entry_d ((ρ A C L u a i s).bound h) ((ρ B D Q v b r t).bound h) j :=
    Fin.cases pred (Fin.cases row (Fin.cases order (Fin.cases param (Fin.cases formula (Fin.cases index (fun _ => args)))))) h
  have existence := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw trP trN src dst map (Formula.existsMem (.bound 1) φ.code.erase)
    (by simp -implicitDefEqProofs [φ.code.closed]) (.existsMem _ φ.delta0)
    (ρ A C L u a i s) (ρ B D Q v b r t) related
  simp only [Formula.satisfies_existsMem_iff] at existence
  obtain ⟨x, xC, sx⟩ := existence.mpr ⟨y, yD, (read B D Q v b r t y).mpr value⟩
  have xP := trP C (map.1.1.input_mem_of_pairMember row) x xC
  obtain ⟨z, _, xz⟩ := map.1.1.2.2 x xP
  have moved := smap_delta_l (kp_pair_l (ZF.modelsKP Z)) Z hw trP trN src dst map φ.code.erase φ.code.closed φ.delta0
    ((ρ A C L u a i s).push x) ((ρ B D Q v b r t).push z) (Fin.cases xz related)
  have eq := ((read B D Q v b r t z).mp (moved.mp sx)).unique_l value wo
  exact ⟨x, xC, eq ▸ xz, (read A C L u a i s x).mp sx⟩

private theoremₛ stacking_covering_finite_arguments_preimage_l
    {ω p Rp n Rn P N j C D E m t : M.Domain}
    (hw : M.IsOmega ω) (trP : M.TransitiveSet P) (trN : M.TransitiveSet N)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) p P Rp) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) n N Rn) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω p n P N j)
    (ωP : M.mem ω P) (row : Rd_entry_d C D j) (closed : Rd_closed_d C) (nonempty : ∃ u, M.mem u C)
    (mω : M.mem m ω) (args : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) t m E)
    (cover : ∀ y, M.mem y E → M.mem y D ∧ ∃ x, Rd_entry_d x y j) :
    ∃ s, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s m C ∧ Rd_entry_d s t j := by
  have pull {x y : M.Domain} (yE : M.mem y E) (xy : Rd_entry_d x y j) : M.mem x C :=
    (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst xy row).mpr (cover y yE).1
  obtainₛ s, sFn, sRead := ⟪i ∈ m ↦ x ∈ C | ∃ y, Rd_entry_d(i,y,t) ∧ Rd_entry_d(x,y,j)⟫ using (kp_pair_l (ZF.modelsKP Z))
  case total =>
    intro i im
    obtain ⟨y, yE, iy⟩ := args.2.2 i im
    obtain ⟨x, xy⟩ := (cover y yE).2
    exact ⟨x, y, iy, xy⟩
  case unique =>
    rintro i _ x x' ⟨y, iy, xy⟩ ⟨y', iy', x'y'⟩
    have eq := args.1.2 i y y' iy iy'
    exact map.1.2 x x' y xy (eq.symm ▸ x'y')
  case bound =>
    rintro i x _ ⟨y, iy, xy⟩
    exact pull (args.output_mem_of_pairMember iy) xy
  obtain ⟨u, uC⟩ := nonempty
  have sC := rd_finite_seq_mem_l Z hw closed uC mω sFn
  obtain ⟨v, _, sv⟩ := map.1.1.2.2 s (trP C (map.1.1.input_mem_of_pairMember row) s sC)
  have nat := map.natural_l Z hw trP trN src dst ωP
  have vFn := (map.function_l Z hw trP trN src dst (nat m mω) row sv).mp (fn0_of_function_l (ZF.modelsKP Z) sFn)
  have tFn := fn0_of_function_l (ZF.modelsKP Z) (args.mono_target_l (kp_pair_l (ZF.modelsKP Z)) fun y yE => (cover y yE).1)
  have eq := vFn.ext_l Z.1 tFn fun i im => by
    obtain ⟨x, _, ix⟩ := sFn.2.2 i im
    obtain ⟨_, y, iy, xy⟩ := (sRead i x).mp ix
    have ii := nat i (hw.transitive (ZF.modelsKP Z) m mω i im)
    exact ⟨y, (map.entry_l Z hw trP trN src dst ii xy sv).mp ix, iy⟩
  exact ⟨s, sFn, eq ▸ sv⟩

/-- 一旦凝聚行的载体与求值资料进入原转移值域，局部壳由在值域中的
    种子生成，则壳的每个元素都有同一原转移的原像。 -/
theoremₛ stacking_covering_local_hull_range_l
    {ω p Rp n Rn P N j A B C D L Q T H : M.Domain}
    (hw : M.IsOmega ω) (trP : M.TransitiveSet P) (trN : M.TransitiveSet N)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) p P Rp) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) n N Rn) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω p n P N j)
    (ωP : M.mem ω P) (pred : Rd_entry_d A B j) (row : Rd_entry_d C D j) (order : Rd_entry_d L Q j)
    (closed : Rd_closed_d C) (wo : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) Q D)
    (codes : ∀ a m F r, Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a m F r → ∃ b, Rd_entry_d b a j)
    (hull : Ra_sw_hull_d (ZF.modelsKP Z) ω B D Q T H)
    (seeds : ∀ y, M.mem y T → ∃ x, Rd_entry_d x y j) :
    ∀ y, M.mem y H → ∃ x, Rd_entry_d x y j := by
  obtainₛ E, eRead := ⟪y ∈ D | ∃ x, rd_entry0_sat_l(x, y, j)⟫
  have eSub : M.MemberSubset T E := fun y yT =>
    (eRead y).mpr ⟨hull.2.1.1 y (hull.1 y yT), seeds y yT⟩
  have eClosed : Ra_sw_closed_d (ZF.modelsKP Z) ω B D Q E := by
    refine ⟨fun y hy => ((eRead y).mp hy).1, ?_⟩
    intro v vE a m F r code i iω k kω t tFn y yD value
    obtain ⟨vD, u, uv⟩ := (eRead v).mp vE
    obtain ⟨b, ba⟩ := codes a m F r code
    have uC := (map.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw src dst uv row).mpr vD
    obtain ⟨s, _, st⟩ := stacking_covering_finite_arguments_preimage_l Z hw trP trN src dst map
      ωP row closed ⟨u, uC⟩ kω tFn (fun y hy => (eRead y).mp hy)
    obtain ⟨x, _, xy, _⟩ := stacking_covering_skolem_value_preimage_l Z hw trP trN src dst map
      pred row order uv ba (map.natural_l Z hw trP trN src dst ωP i iω) st wo yD value
    exact (eRead y).mpr ⟨yD, x, xy⟩
  exact fun y yH => ((eRead y).mp (hull.2.2 E eSub eClosed y yH)).2

end YesMetaZFC.SetTheory.InnerModel.Stacking
