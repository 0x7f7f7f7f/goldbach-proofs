import Conjectures.YesMetaSetTheory.JensenSteelOriginalPrefixRank.Support.RegularCoveringHullComparison

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ stacking_covering_target_row_query_l
    {ω p q X R Y S j G H n E s code code' value value' : M.Domain}
    (hw : M.IsOmega ω)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) p X R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) q Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω p q X Y j)
    (hωX : M.mem ω X)
    (hn : M.mem n ω)
    (hG : Rd_entry_d G H j)
    (hcode : Rd_entry_d code code' j)
    (hvalue : Rd_entry_d value value' j)
    (paramX : M.MemberSubset E X)
    (fs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n E)
    (sourceQuery : Rd_entry_d code value G) :
    ∃ s',
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n Y ∧
      (∀ i y', Rd_entry_d i y' s' ↔
        ∃ y, Rd_entry_d i y s ∧ Rd_entry_d y y' j) ∧
      (∀ i, M.mem i n → Rd_entry_d i i j) ∧
      Rd_entry_d code' value' H := by
  obtainₛ jE, restrict := ⟪j ↾ E⟫ using (kp_pair_l (ZF.modelsKP Z))
  have jEfn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) jE E Y :=
    restrict.isSetFunctionFromTo map.1.1 paramX
  have fnS := fn0_of_function_l (ZF.modelsKP Z) fs
  have fnJE := fn0_of_function_l (ZF.modelsKP Z) jEfn
  obtain_dep ⟨s', comp⟩ := cp0_exists_l (ZF.modelsKP Z) fnS fnJE
  have fn' : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n Y := fn0_function_l (ZF.modelsKP Z) comp.1
  have spec : ∀ i y', Rd_entry_d i y' s' ↔
      ∃ y, Rd_entry_d i y s ∧ Rd_entry_d y y' j := by
    intro i y'
    constructor
    · intro edge
      obtain_dep ⟨y, iy, hy'⟩ := (comp.entry_l fnS fnJE).mp edge
      exact ⟨y, iy, ((restrict.2 y y').mp hy').2⟩
    · rintro ⟨y, iy, hy'⟩
      apply (comp.entry_l fnS fnJE).mpr
      exact ⟨y, iy, (restrict.2 y y').mpr
        ⟨fs.output_mem_of_pairMember iy, hy'⟩⟩
  have naturals : ∀ i, M.mem i n → Rd_entry_d i i j := by
    intro i hi
    exact map.natural_l Z hw trX trY src dst hωX i (hw.transitive (ZF.modelsKP Z) n hn i hi)
  have targetQuery : Rd_entry_d code' value' H :=
    (map.entry_l Z hw trX trY src dst hcode hvalue hG).mp sourceQuery
  exact ⟨s', fn', spec, naturals, targetQuery⟩

theoremₛ stacking_covering_fixed_target_row_query_l
    {ω p q X R Y S j G H n E s code code' value value' : M.Domain}
    (hw : M.IsOmega ω)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) p X R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) q Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω p q X Y j)
    (hωX : M.mem ω X)
    (hn : M.mem n ω)
    (hG : Rd_entry_d G H j)
    (hcode : Rd_entry_d code code' j)
    (hvalue : Rd_entry_d value value' j)
    (paramX : M.MemberSubset E X)
    (fs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n E)
    (fixedParams : ∀ y, M.mem y E → Rd_entry_d y y j)
    (sourceQuery : Rd_entry_d code value G) :
    ∃ s',
      s' = s ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' n Y ∧
      (∀ i, M.mem i n → Rd_entry_d i i j) ∧
      Rd_entry_d code' value' H := by
  obtain_dep ⟨s', fn', spec, naturals, targetQuery⟩ :=
    stacking_covering_target_row_query_l (Z := Z) hw trX trY src dst map hωX hn
      hG hcode hvalue paramX fs sourceQuery
  have eq : s' = s := by
    apply (fn0_of_function_l (ZF.modelsKP Z) fn').ext_l Z.1 (fn0_of_function_l (ZF.modelsKP Z) fs)
    intro i hi
    obtain_dep ⟨y, hy, iy⟩ := fs.2.2 i hi
    obtain_dep ⟨y', _, iy'⟩ := map.1.1.2.2 y (paramX y hy)
    have iy's' : Rd_entry_d i y' s' := (spec i y').mpr ⟨y, iy, iy'⟩
    have yfix : Rd_entry_d y y j := fixedParams y hy
    have same : y' = y := (map.1.1.1.2 y y y' yfix iy').symm
    subst y'
    exact ⟨y, iy's', iy⟩
  exact ⟨s', eq, fn', naturals, targetQuery⟩

/-- Transport a coded step of the source hull into the target hull, using the
    actual image of the finite argument graph as the second component of the
    moved query code. -/
theoremₛ stacking_covering_transported_table_value_mem_l
    {ω p q X R Y S j G H n E E' s label code code' value value' target : M.Domain}
    (hw : M.IsOmega ω)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) p X R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) q Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω p q X Y j) (hωX : M.mem ω X)
    (hn : M.mem n ω) (labelω : M.mem label ω)
    (hG : Rd_entry_d G H j) (hcode : Rd_entry_d code code' j)
    (hvalue : Rd_entry_d value value' j) (hE : Rd_entry_d E E' j)
    (hsX : M.mem s X) (fs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n E)
    (coded : KPair_d M code label s) (sourceQuery : Rd_entry_d code value G)
    (paramsInHull : M.MemberSubset E' target) (closed : Fc_closed_d (kp_pair_l (ZF.modelsKP Z)) ω ω H target) :
    ∃ moved,
      Rd_entry_d s moved j ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) moved n E' ∧
      KPair_d M code' label moved ∧ M.mem value' target := by
  obtain_dep ⟨composed, composedFn, spec, fixCoords, targetQuery⟩ :=
    stacking_covering_target_row_query_l Z hw trX trY src dst map hωX hn hG hcode hvalue
      (trX E (map.1.1.input_mem_of_pairMember hE)) fs sourceQuery
  obtain_dep ⟨moved, _, sm⟩ := map.1.1.2.2 s hsX
  have fixes := map.natural_l Z hw trX trY src dst hωX
  have movedFn := (map.function_l Z hw trX trY src dst (fixes n hn) hE sm).mp
    (fn0_of_function_l (ZF.modelsKP Z) fs)
  have eq : moved = composed := movedFn.ext_l Z.1 (fn0_of_function_l (ZF.modelsKP Z) composedFn)
    (fun i hi => by
      obtain_dep ⟨y, yE, iy⟩ := fs.2.2 i hi
      obtain_dep ⟨y', _, yy'⟩ := map.1.1.2.2 y (trX E
        (map.1.1.input_mem_of_pairMember hE) y yE)
      exact ⟨y', (map.entry_l Z hw trX trY src dst (fixCoords i hi) yy' sm).mp iy,
        (spec i y').mpr ⟨y, iy, yy'⟩⟩)
  have pair := (map.kpair_l Z hw trX trY src dst hcode (fixes label labelω) sm).mp coded
  have fn := fn0_function_l (ZF.modelsKP Z) movedFn
  have inHull : Fc_value_d (kp_pair_l (ZF.modelsKP Z)) ω ω H target value' :=
    ⟨n, composed, label, code', hn, (eq ▸ fn).mono_target_l (kp_pair_l (ZF.modelsKP Z)) paramsInHull, labelω,
      eq ▸ pair, targetQuery⟩
  exact ⟨moved, sm, fn, pair, closed value' inHull⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
