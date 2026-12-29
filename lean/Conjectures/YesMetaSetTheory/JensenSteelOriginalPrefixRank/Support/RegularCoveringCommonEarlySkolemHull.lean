import Conjectures.YesMetaSetTheory.JensenSteelOriginalPrefixRank.Support.RegularCoveringEarlyHullToRange
import Conjectures.YesMetaSetTheory.JensenSteelOriginalPrefixRank.Support.RegularCoveringRangeToHull

namespace YesMetaZFC.SetTheory.InnerModel.Stacking
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ stacking_covering_common_query_graph_exchange_l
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
    (paramsInHull : M.MemberSubset E' target)
    (closed : Fc_closed_d (kp_pair_l (ZF.modelsKP Z)) ω ω H target) :
    ∃ moved composed,
      Rd_entry_d s moved j ∧ moved = composed ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) composed n E' ∧
      (∀ i y', Rd_entry_d i y' composed ↔
        ∃ y, Rd_entry_d i y s ∧ Rd_entry_d y y' j) ∧
      KPair_d M code' label moved ∧
      Rd_entry_d code' value' H ∧ M.mem value' target := by
  obtain_dep ⟨composed, composedFn, spec, fixCoords, targetQuery⟩ :=
    stacking_covering_target_row_query_l (Z := Z) hw trX trY src dst map hωX hn
      hG hcode hvalue (trX E (map.1.1.input_mem_of_pairMember hE)) fs sourceQuery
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
  have fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) composed n E' := eq ▸ fn0_function_l (ZF.modelsKP Z) movedFn
  have inHull : Fc_value_d (kp_pair_l (ZF.modelsKP Z)) ω ω H target value' :=
    ⟨n, composed, label, code', hn, fn.mono_target_l (kp_pair_l (ZF.modelsKP Z)) paramsInHull, labelω,
      eq ▸ pair, targetQuery⟩
  exact ⟨moved, composed, sm, eq, fn, spec, pair, targetQuery, closed value' inHull⟩

theoremₛ stacking_covering_ordinal_range_hull_segment_l
    {ω p q X R Y S j lamA lamB cut part inv target : M.Domain}
    (hw : M.IsOmega ω)
    (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d (kp_pair_l (ZF.modelsKP Z)) p X R) (dst : Smem_d (kp_pair_l (ZF.modelsKP Z)) q Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω p q X Y j) (hωX : M.mem ω X)
    (cutIso : Mc_iso_d cut lamA inv)
    (partRead : ∀ x y, Rd_entry_d x y part ↔ M.mem x lamA ∧ Rd_entry_d x y j)
    (inverse : ∀ x y, Rd_entry_d y x inv ↔ Rd_entry_d x y part)
    (memCut : ∀ y, M.mem y cut ↔ M.mem y lamB ∧ ∃ x, Rd_entry_d x y j)
    (hullRange : ∀ y, M.mem y target → M.mem y lamB →
      ∃ x, M.mem x lamA ∧ Rd_entry_d x y j)
    (sourceQueryCover : ∀ x y, M.mem x lamA → Rd_entry_d x y j →
      ∃ G n E s label code,
        M.mem G X ∧ M.mem code X ∧ M.mem s X ∧ M.mem E X ∧
        Rd_entry_d code x G ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s n E ∧
        KPair_d M code label s ∧ M.mem n ω ∧ M.mem label ω)
    (tableClosed : ∀ G, M.mem G X →
      ∃ H, Rd_entry_d G H j ∧ Fc_closed_d (kp_pair_l (ZF.modelsKP Z)) ω ω H target)
    (paramsInHull : ∀ E E', M.mem E X → Rd_entry_d E E' j →
      M.MemberSubset E' target) :
    ∀ y, M.mem y cut ↔ M.mem y target ∧ M.mem y lamB := by
  intro y
  constructor
  · intro yCut
    obtain ⟨x, xLam, yx⟩ := cutIso.function.2.1 y yCut
    have xPart : Rd_entry_d x y part := (inverse x y).mp yx
    have xy : Rd_entry_d x y j := ((partRead x y).mp xPart).2
    obtain ⟨G, n, E, s, label, code, GX, codeX, sX, EX, sourceQuery, fs, coded,
      hn, labelω⟩ := sourceQueryCover x y xLam xy
    obtain ⟨H, hG, closed⟩ := tableClosed G GX
    obtain ⟨code', hcode⟩ := map.1.1.2.2 code codeX
    obtain ⟨E', hE⟩ := map.1.1.2.2 E EX
    obtain ⟨_, _, _, _, _, _, _, valueInHull⟩ :=
      stacking_covering_common_query_graph_exchange_l (Z := Z) hw trX trY src dst map hωX
        hn labelω hG hcode.2 xy hE.2 sX fs coded sourceQuery (paramsInHull E E' EX hE.2) closed
    exact ⟨valueInHull.2, ((memCut y).mp yCut).1⟩
  · rintro ⟨yTarget, yLam⟩
    obtain ⟨x, _, xy⟩ := hullRange y yTarget yLam
    exact (memCut y).mpr ⟨yLam, x, xy⟩

end YesMetaZFC.SetTheory.InnerModel.Stacking
