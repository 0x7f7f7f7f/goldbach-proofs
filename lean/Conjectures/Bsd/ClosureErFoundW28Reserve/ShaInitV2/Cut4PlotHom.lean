import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4PlotImage
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4Factor

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Port of openai/math RankCircuits/HX/{Hom,Factor}.lean,
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   All constructions use the subquotients and graphs of W2cHxCore. -/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2.HX

variable {G : W1.Scale} {kx : Sig G} {C : HXSys G kx} {s : Obs G}

namespace Knobs

variable {K : Knobs} [LegalOps K]

theorem legal_Arr_prod : Legal (@Arr.prod K) := by
  apply legal_fun
  intro I A hA
  apply plot_fun
  intro J r B hB
  apply plot_fun
  intro L t D hD
  apply plot_fun
  intro M u E hE
  apply plot_fun
  intro N v f hf
  apply plot_fun
  intro P w g hg
  have ha := (((((hA.reindex r).reindex t).reindex u).reindex v).reindex w)
  have hb := ((((hB.reindex t).reindex u).reindex v).reindex w)
  have hd := (((hD.reindex u).reindex v).reindex w)
  have he := ((hE.reindex v).reindex w)
  have hp := ((LegalOps.legal_prod (K := K)).map ha).app hd
  have hl := ((LegalOps.legal_fst (K := K)).map ha).app hd
  have hr := ((LegalOps.legal_snd (K := K)).map ha).app hd
  have hm := (((((LegalOps.legal_comp (K := K)).map hp).app ha).app hb).app (hf.reindex w)).app hl
  have hn := (((((LegalOps.legal_comp (K := K)).map hp).app hd).app he).app hg).app hr
  exact (((((LegalOps.legal_pair (K := K)).map hb).app he).app hp).app hm).app hn

theorem legal_swap : Legal (@swap K) := by
  apply legal_fun
  intro I A hA
  apply plot_fun
  intro J r B hB
  have ha := (hA.reindex r)
  have hp := ((LegalOps.legal_prod (K := K)).map ha).app hB
  have hl := ((LegalOps.legal_fst (K := K)).map ha).app hB
  have hr := ((LegalOps.legal_snd (K := K)).map ha).app hB
  exact (((((LegalOps.legal_pair (K := K)).map hB).app ha).app hp).app hr).app hl

theorem legal_add : Legal (@add K) := by
  apply legal_fun
  intro I A hA
  have hp := ((LegalOps.legal_prod (K := K)).map hA).app hA
  have hl := ((LegalOps.legal_fst (K := K)).map hA).app hA
  have hr := ((LegalOps.legal_snd (K := K)).map hA).app hA
  exact ((((LegalOps.legal_hadd (K := K)).map hp).app hA).app hl).app hr

theorem legal_sub : Legal (@sub K) := by
  apply legal_fun
  intro I A hA
  have hp := ((LegalOps.legal_prod (K := K)).map hA).app hA
  have hl := ((LegalOps.legal_fst (K := K)).map hA).app hA
  have hr := ((LegalOps.legal_snd (K := K)).map hA).app hA
  exact ((((LegalOps.legal_hsub (K := K)).map hp).app hA).app hl).app hr

end Knobs

namespace HXSys

variable [Knobs.LegalOps kx.toKnobs] [LegalOps C]

namespace Obj
namespace Hom

abbrev apply {X Y : C.Obj} (f : Hom X Y) {t : Obs G} (x : X.El t) : Y.El t := f x

theorem plot_apply {I : Probe} {X Y : I → C.Obj} {f : ∀ i, Hom (X i) (Y i)}
    {x : ∀ i, (X i).El s} (hX : Plot X) (hY : Plot Y) (hf : Plot f) (hx : Plot x) :
    Plot (fun i => f i (x i)) := by
  obtain ⟨y,hy,h⟩ := Sub.plot_lift_dom (X := X) (Y := Y) (fun i => (f i).graph) x
    (fun i => Sub.mem_dom.mpr ⟨_,pair_mem_graph.mpr rfl⟩)
    hX hY (((legal_graph.map hX).app hY).app hf) hx
  have he : (fun i => f i (x i)) = y := funext fun i => pair_mem_graph.mp (h i)
  rwa [he]

theorem legal_apply : Legal (fun (X Y : C.Obj) (f : Hom X Y) (x : X.El s) => f x) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t f hf
  apply plot_fun
  intro M u x hx
  exact plot_apply (((hX.reindex r).reindex t).reindex u) ((hY.reindex t).reindex u) (hf.reindex u) hx

theorem legal_comp : Legal (@comp G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t Z hZ
  apply plot_fun
  intro M u g hg
  apply plot_fun
  intro N v f hf
  have hx := ((((hX.reindex r).reindex t).reindex u).reindex v)
  have hy := (((hY.reindex t).reindex u).reindex v)
  have hz := ((hZ.reindex u).reindex v)
  have hr := (((legal_graph.map hx).app hy).app hf)
  have ht := (((legal_graph.map hy).app hz).app (hg.reindex v))
  exact (((((Sub.legal_after.map hx).app hy).app hz).app ht).app hr)

theorem legal_pair : Legal (@pair G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t Z hZ
  apply plot_fun
  intro M u f hf
  apply plot_fun
  intro N v g hg
  have hx := ((((hX.reindex r).reindex t).reindex u).reindex v)
  have hy := (((hY.reindex t).reindex u).reindex v)
  have hz := ((hZ.reindex u).reindex v)
  have hr := (((legal_graph.map hx).app hy).app (hf.reindex v))
  have ht := (((legal_graph.map hx).app hz).app hg)
  exact (((((Sub.legal_pair.map hx).app hy).app hz).app hr).app ht)

theorem legal_monoLift : Legal (@monoLift G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t Z hZ
  apply plot_fun
  intro M u f hf
  apply plot_fun
  intro N v g hg
  apply plot_fun
  intro P w a _
  apply plot_fun
  intro Q b h _
  have hx := ((((((hX.reindex r).reindex t).reindex u).reindex v).reindex w).reindex b)
  have hy := (((((hY.reindex t).reindex u).reindex v).reindex w).reindex b)
  have hz := ((((hZ.reindex u).reindex v).reindex w).reindex b)
  have hr := (((legal_graph.map hx).app hy).app (((hf.reindex v).reindex w).reindex b))
  have hi := (((Sub.legal_inv.map hx).app hy).app hr)
  have ht := (((legal_graph.map hz).app hy).app ((hg.reindex w).reindex b))
  exact (((((Sub.legal_after.map hz).app hy).app hx).app hi).app ht)

theorem legal_epiDesc : Legal (@epiDesc G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t Z hZ
  apply plot_fun
  intro M u f hf
  apply plot_fun
  intro N v g hg
  apply plot_fun
  intro P w a _
  apply plot_fun
  intro Q b h _
  have hx := ((((((hX.reindex r).reindex t).reindex u).reindex v).reindex w).reindex b)
  have hy := (((((hY.reindex t).reindex u).reindex v).reindex w).reindex b)
  have hz := ((((hZ.reindex u).reindex v).reindex w).reindex b)
  have hr := (((legal_graph.map hx).app hy).app (((hf.reindex v).reindex w).reindex b))
  have hi := (((Sub.legal_inv.map hx).app hy).app hr)
  have ht := (((legal_graph.map hx).app hz).app ((hg.reindex w).reindex b))
  exact (((((Sub.legal_after.map hy).app hx).app hz).app ht).app hi)

theorem legal_id : Legal (@id G kx C) := by
  apply legal_fun
  intro I X hX
  have ha := legal_wire.map hX
  have hp := Obj.plot_prod hX hX
  have hd := legal_wire.map hp
  have hl := ((Knobs.LegalOps.legal_fst (K := kx.toKnobs)).map ha).app ha
  have hr := ((Knobs.LegalOps.legal_snd (K := kx.toKnobs)).map ha).app ha
  have hf := ((((Knobs.LegalOps.legal_hsub (K := kx.toKnobs)).map hd).app ha).app hl).app hr
  have hu := legal_num.map hp
  exact Zone.plot_sup hd ((((Zone.legal_ker.map hd).app ha).app hu).app hf) (legal_den.map hp)

theorem legal_inv : Legal (@inv G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t f hf
  apply plot_fun
  intro M u h _
  have hx := (((hX.reindex r).reindex t).reindex u)
  have hy := ((hY.reindex t).reindex u)
  have hr := (((legal_graph.map hx).app hy).app (hf.reindex u))
  have hi := (((Sub.legal_inv.map hx).app hy).app hr)
  have ht := ((legal_graph.map hy).app hy) |>.app (legal_id.map hy)
  exact (((((Sub.legal_after.map hy).app hy).app hx).app hi).app ht)

end Hom
end Obj

namespace Pin

theorem legal_neg : Legal (fun A (x : C.Pin s A) => -x) := by
  apply legal_fun
  intro I A hA
  apply plot_fun
  intro J r x hx
  have ha := (hA.reindex r)
  have hi := (Knobs.LegalOps.legal_id (K := kx.toKnobs)).map ha
  have hn := (((Knobs.LegalOps.legal_neg (K := kx.toKnobs)).map ha).app ha).app hi
  have h := ((((LegalOps.legal_act (C := C) s).map ha).app ha).app hn).app hx
  simpa only [C.act_neg_map,C.act_id] using h

theorem legal_sub : Legal (fun A (x y : C.Pin s A) => x-y) := by
  apply legal_fun
  intro I A hA
  apply plot_fun
  intro J r x hx
  apply plot_fun
  intro L t y hy
  have ha := ((hA.reindex r).reindex t)
  have hn := ((legal_neg.map ha).app hy)
  simp only [sub_eq_add_neg]
  exact (((LegalOps.legal_add (C := C) s).map ha).app (hx.reindex t)).app hn

theorem legal_fst : Legal (@fst G kx C s) := by
  apply legal_fun
  intro I A hA
  apply plot_fun
  intro J r B hB
  apply plot_fun
  intro L t z hz
  have ha := ((hA.reindex r).reindex t)
  have hb := (hB.reindex t)
  have hp := ((Knobs.LegalOps.legal_prod (K := kx.toKnobs)).map ha).app hb
  have hf := ((Knobs.LegalOps.legal_fst (K := kx.toKnobs)).map ha).app hb
  exact ((((LegalOps.legal_act (C := C) s).map hp).app ha).app hf).app hz

theorem legal_snd : Legal (@snd G kx C s) := by
  apply legal_fun
  intro I A hA
  apply plot_fun
  intro J r B hB
  apply plot_fun
  intro L t z hz
  have ha := ((hA.reindex r).reindex t)
  have hb := (hB.reindex t)
  have hp := ((Knobs.LegalOps.legal_prod (K := kx.toKnobs)).map ha).app hb
  have hf := ((Knobs.LegalOps.legal_snd (K := kx.toKnobs)).map ha).app hb
  exact ((((LegalOps.legal_act (C := C) s).map hp).app hb).app hf).app hz

theorem legal_pair : Legal (@pair G kx C s) := by
  apply legal_fun
  intro I A hA
  apply plot_fun
  intro J r B hB
  apply plot_fun
  intro L t x hx
  apply plot_fun
  intro M u y hy
  have ha := (((hA.reindex r).reindex t).reindex u)
  have hb := ((hB.reindex t).reindex u)
  have hp := ((Knobs.LegalOps.legal_prod (K := kx.toKnobs)).map ha).app hb
  have hf := ((Knobs.LegalOps.legal_inl (K := kx.toKnobs)).map ha).app hb
  have hg := ((Knobs.LegalOps.legal_inr (K := kx.toKnobs)).map ha).app hb
  have hu := ((((LegalOps.legal_act (C := C) s).map ha).app hp).app hf).app (hx.reindex u)
  have hv := ((((LegalOps.legal_act (C := C) s).map hb).app hp).app hg).app hy
  exact (((LegalOps.legal_add (C := C) s).map hp).app hu).app hv

end Pin

namespace Obj

omit [Knobs.LegalOps kx.toKnobs] [LegalOps C] in
theorem legal_mk : Legal (@Obj.mk G kx C) := by
  apply legal_fun
  intro I A hA
  apply plot_fun
  intro J r U hU
  apply plot_fun
  intro L t V hV
  apply plot_fun
  intro M u e _
  exact ⟨(((hA.reindex r).reindex t).reindex u),((hU.reindex t).reindex u),(hV.reindex u)⟩

namespace Sub

omit [Knobs.LegalOps kx.toKnobs] [LegalOps C] in
theorem legal_mk : Legal (@Sub.mk G kx C) := by
  apply legal_fun
  intro I X _
  apply plot_fun
  intro J r U hU
  apply plot_fun
  intro L t a _
  apply plot_fun
  intro M u b _
  exact ((hU.reindex t).reindex u)

namespace IsGraph

theorem plot_run {I : Probe} {X Y : I → C.Obj} {R : ∀ i, ((X i).prod (Y i)).Sub}
    (h : ∀ i, (R i).IsGraph s) {x : ∀ i, (X i).El s}
    (hX : Plot X) (hY : Plot Y) (hR : Plot R) (hx : Plot x) :
    Plot (fun i => (h i).run (x i)) := by
  obtain ⟨y,hy,k⟩ := Sub.plot_lift_dom (X := X) (Y := Y) R x
    (fun i => Sub.mem_dom.mpr ((h i).total _)) hX hY hR hx
  have e : (fun i => (h i).run (x i)) = y := funext fun i => (h i).mem_iff.mp (k i)
  rwa [e]

theorem legal_run : Legal (fun (X Y : C.Obj) (R : (X.prod Y).Sub) (h : R.IsGraph s) (x : X.El s) => h.run x) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t R hR
  apply plot_fun
  intro M u h _
  apply plot_fun
  intro N v x hx
  exact plot_run (fun i => h (v i)) ((((hX.reindex r).reindex t).reindex u).reindex v) (((hY.reindex t).reindex u).reindex v) ((hR.reindex u).reindex v) hx

end IsGraph
end Sub

omit [Knobs.LegalOps kx.toKnobs] in
theorem legal_zero : Legal (fun X : C.Obj => (0 : X.El s)) := by
  apply legal_fun
  intro I X hX
  have hp := (LegalOps.legal_zero (C := C) s).map (legal_wire.map hX)
  exact plot_view (X := X) hp (fun i => (X i).num.zero_mem)

omit [Knobs.LegalOps kx.toKnobs] in
theorem legal_add : Legal (fun (X : C.Obj) (x y : X.El s) => x+y) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r x hx
  apply plot_fun
  intro L t y hy
  obtain ⟨p,hp,a,rfl⟩ := plot_el hx
  obtain ⟨q,hq,b,rfl⟩ := plot_el hy
  have hm := (((LegalOps.legal_add (C := C) s).map (legal_wire.map ((hX.reindex r).reindex t))).app (hp.reindex t)).app hq
  exact plot_view (X := fun i => X (r (t i))) hm
    (fun i => (X (r (t i))).num.add_mem (a (t i)) (b i))

theorem legal_neg : Legal (fun (X : C.Obj) (x : X.El s) => -x) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r x hx
  obtain ⟨p,hp,a,rfl⟩ := plot_el hx
  have hm := (Pin.legal_neg.map (legal_wire.map (hX.reindex r))).app hp
  exact plot_view (X := fun i => X (r i)) hm (fun i => (X (r i)).num.neg_mem (a i))

theorem legal_sub : Legal (fun (X : C.Obj) (x y : X.El s) => x-y) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r x hx
  apply plot_fun
  intro L t y hy
  simp only [sub_eq_add_neg]
  have ha := ((hX.reindex r).reindex t)
  have hm := ((legal_neg.map ha).app hy)
  exact (((legal_add.map ha).app (hx.reindex t)).app hm)

namespace El

theorem legal_fst : Legal (@fst G kx C s) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t z hz
  obtain ⟨p,hp,a,rfl⟩ := plot_el hz
  have ha := legal_wire.map ((hX.reindex r).reindex t)
  have hb := legal_wire.map (hY.reindex t)
  have hm := (((Pin.legal_fst.map ha).app hb).app hp)
  exact plot_view (X := fun i => X (r (t i))) hm
    (fun i => ((C.repr_prod (X (r (t i))).num (Y (t i)).num _).mp (a i)).1)

theorem legal_snd : Legal (@snd G kx C s) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t z hz
  obtain ⟨p,hp,a,rfl⟩ := plot_el hz
  have ha := legal_wire.map ((hX.reindex r).reindex t)
  have hb := legal_wire.map (hY.reindex t)
  have hm := (((Pin.legal_snd.map ha).app hb).app hp)
  exact plot_view (X := fun i => Y (t i)) hm
    (fun i => ((C.repr_prod (X (r (t i))).num (Y (t i)).num _).mp (a i)).2)

theorem legal_pair : Legal (@pair G kx C s) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t x hx
  apply plot_fun
  intro M u y hy
  obtain ⟨p,hp,a,rfl⟩ := plot_el hx
  obtain ⟨q,hq,b,rfl⟩ := plot_el hy
  have ha := legal_wire.map (((hX.reindex r).reindex t).reindex u)
  have hb := legal_wire.map ((hY.reindex t).reindex u)
  have hm := ((Pin.legal_pair.map ha).app hb).app (hp.reindex u) |>.app hq
  apply plot_view (X := fun i => (X (r (t (u i)))).prod (Y (t (u i)))) hm

end El
end Obj

namespace Descends

omit [Knobs.LegalOps kx.toKnobs] in
theorem legal_act : Legal (@act G kx C s) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t f hf
  apply plot_fun
  intro M u d _
  apply plot_fun
  intro N v x hx
  obtain ⟨p,hp,a,rfl⟩ := Obj.plot_el hx
  have ha := Obj.legal_wire.map ((((hX.reindex r).reindex t).reindex u).reindex v)
  have hb := Obj.legal_wire.map (((hY.reindex t).reindex u).reindex v)
  have hm := ((((LegalOps.legal_act (C := C) s).map ha).app hb).app ((hf.reindex u).reindex v)).app hp
  exact Obj.plot_view (X := fun i => Y (t (u (v i)))) hm (fun i => (d (v i)).num (a i))

end Descends

namespace Obj.Hom

theorem legal_fst : Legal (@fst G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  have hx := (hX.reindex r)
  have hy := hY
  have ha := legal_wire.map hx
  have hb := legal_wire.map hy
  have hf := ((Knobs.LegalOps.legal_fst (K := kx.toKnobs)).map ha).app hb
  have hp := Obj.plot_prod hx hy
  exact (((Descends.legal_hom.map hp).app hx).app hf) |>.app (plot_proof (fun i => Descends.fst (X (r i)) (Y i)))

theorem legal_snd : Legal (@snd G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  have hx := (hX.reindex r)
  have hy := hY
  have ha := legal_wire.map hx
  have hb := legal_wire.map hy
  have hf := ((Knobs.LegalOps.legal_snd (K := kx.toKnobs)).map ha).app hb
  have hp := Obj.plot_prod hx hy
  exact (((Descends.legal_hom.map hp).app hy).app hf) |>.app (plot_proof (fun i => Descends.snd (X (r i)) (Y i)))

theorem legal_inl : Legal (@inl G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  have hx := (hX.reindex r)
  have hy := hY
  have ha := legal_wire.map hx
  have hb := legal_wire.map hy
  have hf := ((Knobs.LegalOps.legal_inl (K := kx.toKnobs)).map ha).app hb
  have hp := Obj.plot_prod hx hy
  exact (((Descends.legal_hom.map hx).app hp).app hf) |>.app (plot_proof (fun i => Descends.inl (X (r i)) (Y i)))

theorem legal_inr : Legal (@inr G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  have hx := (hX.reindex r)
  have hy := hY
  have ha := legal_wire.map hx
  have hb := legal_wire.map hy
  have hf := ((Knobs.LegalOps.legal_inr (K := kx.toKnobs)).map ha).app hb
  have hp := Obj.plot_prod hx hy
  exact (((Descends.legal_hom.map hy).app hp).app hf) |>.app (plot_proof (fun i => Descends.inr (X (r i)) (Y i)))

theorem legal_swap : Legal (@swap G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  have hx := (hX.reindex r)
  have hy := hY
  have hp := Obj.plot_prod hx hy
  have hl := ((legal_fst.map hx).app hy)
  have hr := ((legal_snd.map hx).app hy)
  exact (((((legal_pair.map hp).app hy).app hx).app hr).app hl)

theorem legal_plus : Legal (@plus G kx C) := by
  apply legal_fun
  intro I X hX
  have hp := Obj.plot_prod hX hX
  have ha := legal_wire.map hX
  have hb := legal_wire.map hp
  have hl := ((Knobs.LegalOps.legal_fst (K := kx.toKnobs)).map ha).app ha
  have hr := ((Knobs.LegalOps.legal_snd (K := kx.toKnobs)).map ha).app ha
  have hg := ((((Knobs.LegalOps.legal_hadd (K := kx.toKnobs)).map hb).app ha).app hl).app hr
  exact (((Descends.legal_hom.map hp).app hX).app hg) |>.app
    (plot_proof (fun i => (Descends.fst (X i) (X i)).add (Descends.snd ..)))

omit [Knobs.LegalOps kx.toKnobs] in
theorem legal_zero : Legal (fun X Y : C.Obj => (0 : Hom X Y)) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  have hx := (hX.reindex r)
  have hy := hY
  exact Zone.plot_prod (legal_wire.map hx) (legal_wire.map hy) (legal_num.map hx) (legal_den.map hy)

theorem legal_add : Legal (fun (X Y : C.Obj) (f g : Hom X Y) => f+g) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t f hf
  apply plot_fun
  intro M u g hg
  have hx := (((hX.reindex r).reindex t).reindex u)
  have hy := ((hY.reindex t).reindex u)
  have hp := Obj.plot_prod hy hy
  have hj := (((((legal_pair.map hx).app hy).app hy).app (hf.reindex u)).app hg)
  have ht := legal_plus.map hy
  exact (((((legal_comp.map hx).app hp).app hy).app ht).app hj)

theorem legal_neg : Legal (fun (X Y : C.Obj) (f : Hom X Y) => -f) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t f hf
  have hx := ((hX.reindex r).reindex t)
  have hy := (hY.reindex t)
  have ha := legal_wire.map hx
  have hi := (Knobs.LegalOps.legal_id (K := kx.toKnobs)).map ha
  have hn := (((Knobs.LegalOps.legal_neg (K := kx.toKnobs)).map ha).app ha).app hi
  have hm := (((Descends.legal_hom.map hx).app hx).app hn) |>.app (plot_proof
    (fun i => (Descends.id (X (r (t i)))).neg))
  exact (((((legal_comp.map hx).app hx).app hy).app hf).app hm)

theorem legal_sub : Legal (fun (X Y : C.Obj) (f g : Hom X Y) => f-g) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t f hf
  apply plot_fun
  intro M u g hg
  have hx := (((hX.reindex r).reindex t).reindex u)
  have hy := ((hY.reindex t).reindex u)
  simp only [sub_eq_add_neg]
  have hn := (((legal_neg.map hx).app hy).app hg)
  exact ((((legal_add.map hx).app hy).app (hf.reindex u)).app hn)

theorem legal_prod : Legal (@prod G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t Z hZ
  apply plot_fun
  intro M u W hW
  apply plot_fun
  intro N v f hf
  apply plot_fun
  intro P w g hg
  have hx := (((((hX.reindex r).reindex t).reindex u).reindex v).reindex w)
  have hy := ((((hY.reindex t).reindex u).reindex v).reindex w)
  have hz := (((hZ.reindex u).reindex v).reindex w)
  have hw := ((hW.reindex v).reindex w)
  have hp := Obj.plot_prod hx hz
  have hl := ((legal_fst.map hx).app hz)
  have hr := ((legal_snd.map hx).app hz)
  have hm := (((((legal_comp.map hp).app hx).app hy).app (hf.reindex w)).app hl)
  have hn := (((((legal_comp.map hp).app hz).app hw).app hg).app hr)
  exact (((((legal_pair.map hp).app hy).app hw).app hm).app hn)

theorem legal_copair : Legal (@copair G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t Z hZ
  apply plot_fun
  intro M u f hf
  apply plot_fun
  intro N v g hg
  have hx := ((((hX.reindex r).reindex t).reindex u).reindex v)
  have hy := (((hY.reindex t).reindex u).reindex v)
  have hz := ((hZ.reindex u).reindex v)
  have hp := Obj.plot_prod hx hy
  have hl := ((legal_fst.map hx).app hy)
  have hr := ((legal_snd.map hx).app hy)
  have hm := (((((legal_comp.map hp).app hx).app hz).app (hf.reindex v)).app hl)
  have hn := (((((legal_comp.map hp).app hy).app hz).app hg).app hr)
  exact ((((legal_add.map hp).app hz).app hm).app hn)

end Obj.Hom

end HXSys

end Conjectures.Bsd.ShaInitialV2.W2.HX
