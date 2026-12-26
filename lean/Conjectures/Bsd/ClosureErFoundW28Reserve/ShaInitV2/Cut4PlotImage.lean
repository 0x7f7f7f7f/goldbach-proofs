import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4Plot

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Port of openai/math RankCircuits/HX/{Graph,Rel,Image}.lean,
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   All constructions use the subquotients and graphs of W2cHxCore. -/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2.HX

variable {G : W1.Scale} {kx : Sig G} {C : HXSys G kx} {s : Obs G}

namespace HXSys

variable [Knobs.LegalOps kx.toKnobs] [LegalOps C]

namespace Obj
namespace Sub

theorem legal_dom : Legal (@dom G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t R hR
  have hx := ((hX.reindex r).reindex t)
  have hy := (hY.reindex t)
  have hp := Obj.plot_prod hx hy
  have ha := legal_wire.map hx
  have hb := legal_wire.map hy
  have hc := legal_wire.map hp
  have hr := (legal_zone.map hp).app hR
  have hf := (((Knobs.LegalOps.legal_fst (K := kx.toKnobs)).map ha).app hb)
  exact Zone.plot_sup ha ((((Zone.legal_image.map hc).app ha).app hr).app hf) (legal_den.map hx)

theorem legal_range : Legal (@range G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t R hR
  have hx := ((hX.reindex r).reindex t)
  have hy := (hY.reindex t)
  have hp := Obj.plot_prod hx hy
  have ha := legal_wire.map hx
  have hb := legal_wire.map hy
  have hc := legal_wire.map hp
  have hr := (legal_zone.map hp).app hR
  have hf := (((Knobs.LegalOps.legal_snd (K := kx.toKnobs)).map ha).app hb)
  exact Zone.plot_sup hb ((((Zone.legal_image.map hc).app hb).app hr).app hf) (legal_den.map hy)

theorem legal_ker : Legal (@ker G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t R hR
  have hx := ((hX.reindex r).reindex t)
  have hy := (hY.reindex t)
  have hp := Obj.plot_prod hx hy
  have ha := legal_wire.map hx
  have hb := legal_wire.map hy
  have hc := legal_wire.map hp
  have hr := (legal_zone.map hp).app hR
  have hf := (((Knobs.LegalOps.legal_inl (K := kx.toKnobs)).map ha).app hb)
  exact Zone.plot_whereIn ha hc (legal_num.map hx) hf hr

theorem legal_vert : Legal (@vert G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t R hR
  have hx := ((hX.reindex r).reindex t)
  have hy := (hY.reindex t)
  have hp := Obj.plot_prod hx hy
  have ha := legal_wire.map hx
  have hb := legal_wire.map hy
  have hc := legal_wire.map hp
  have hr := (legal_zone.map hp).app hR
  have hf := (((Knobs.LegalOps.legal_inr (K := kx.toKnobs)).map ha).app hb)
  exact Zone.plot_whereIn hb hc (legal_num.map hy) hf hr

theorem legal_inv : Legal (@inv G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t R hR
  have hx := ((hX.reindex r).reindex t)
  have hy := (hY.reindex t)
  have hp := Obj.plot_prod hx hy
  have ha := legal_wire.map hx
  have hb := legal_wire.map hy
  have hc := legal_wire.map hp
  have hr := (legal_zone.map hp).app hR
  have hq := Obj.plot_prod hy hx
  have hd := legal_wire.map hq
  have hf := (((Knobs.LegalOps.legal_fst (K := kx.toKnobs)).map hb).app ha)
  have hg := (((Knobs.LegalOps.legal_snd (K := kx.toKnobs)).map hb).app ha)
  have hh := ((((((Knobs.LegalOps.legal_pair (K := kx.toKnobs)).map ha).app hb).app hd).app hg).app hf)
  exact Zone.plot_whereIn hd hc (legal_num.map hq) hh hr

theorem legal_relImage : Legal (@relImage G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t R hR
  apply plot_fun
  intro M u U hU
  have hx := (((hX.reindex r).reindex t).reindex u)
  have hy := ((hY.reindex t).reindex u)
  have h := plot_inf (Obj.plot_prod hx hy) (hR.reindex u) (plot_prod hx hy hU (legal_top.map hy))
  exact ((legal_range.map hx).app hy).app h

theorem legal_relPreimage : Legal (@relPreimage G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t R hR
  apply plot_fun
  intro M u U hU
  have hx := (((hX.reindex r).reindex t).reindex u)
  have hy := ((hY.reindex t).reindex u)
  have h := plot_inf (Obj.plot_prod hx hy) (hR.reindex u) (plot_prod hx hy (legal_top.map hx) hU)
  exact ((legal_dom.map hx).app hy).app h

theorem legal_after : Legal (@after G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t Z hZ
  apply plot_fun
  intro M u S hS
  apply plot_fun
  intro N v R hR
  have hx := ((((hX.reindex r).reindex t).reindex u).reindex v)
  have hy := (((hY.reindex t).reindex u).reindex v)
  have hz := ((hZ.reindex u).reindex v)
  have hxy := Obj.plot_prod hx hy
  have hxz := Obj.plot_prod hx hz
  have hq := Obj.plot_prod hy hz
  have hp := Obj.plot_prod hx hq
  have a := legal_wire.map hx
  have b := legal_wire.map hy
  have c := legal_wire.map hz
  have d := legal_wire.map hq
  have p := legal_wire.map hp
  have e := legal_wire.map hxy
  have k := legal_wire.map hxz
  have hu := legal_num.map hp
  have hl := (((Knobs.LegalOps.legal_fst (K := kx.toKnobs)).map a).app d)
  have hr := (((Knobs.LegalOps.legal_snd (K := kx.toKnobs)).map a).app d)
  have hf := (((Knobs.LegalOps.legal_fst (K := kx.toKnobs)).map b).app c)
  have hg := (((Knobs.LegalOps.legal_snd (K := kx.toKnobs)).map b).app c)
  have hm := ((((((Knobs.LegalOps.legal_comp (K := kx.toKnobs)).map p).app d).app b).app hf).app hr)
  have hn := ((((((Knobs.LegalOps.legal_comp (K := kx.toKnobs)).map p).app d).app c).app hg).app hr)
  have h12 := ((((((Knobs.LegalOps.legal_pair (K := kx.toKnobs)).map a).app b).app p).app hl).app hm)
  have h13 := ((((((Knobs.LegalOps.legal_pair (K := kx.toKnobs)).map a).app c).app p).app hl).app hn)
  have ht := Zone.plot_whereIn p e hu h12 ((legal_zone.map hxy).app hR)
  have hv := Zone.plot_whereIn p d hu hr ((legal_zone.map hq).app (hS.reindex v))
  have hi := Zone.plot_inf p ht hv
  exact Zone.plot_sup k ((((Zone.legal_image.map p).app k).app hi).app h13) (legal_den.map hxz)

theorem legal_pair : Legal (@pair G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t Z hZ
  apply plot_fun
  intro M u R hR
  apply plot_fun
  intro N v S hS
  have hx := ((((hX.reindex r).reindex t).reindex u).reindex v)
  have hy := (((hY.reindex t).reindex u).reindex v)
  have hz := ((hZ.reindex u).reindex v)
  have hxy := Obj.plot_prod hx hy
  have hxz := Obj.plot_prod hx hz
  have hq := Obj.plot_prod hy hz
  have hp := Obj.plot_prod hx hq
  have a := legal_wire.map hx
  have b := legal_wire.map hy
  have c := legal_wire.map hz
  have d := legal_wire.map hq
  have p := legal_wire.map hp
  have e := legal_wire.map hxy
  have k := legal_wire.map hxz
  have hu := legal_num.map hp
  have hl := (((Knobs.LegalOps.legal_fst (K := kx.toKnobs)).map a).app d)
  have hr := (((Knobs.LegalOps.legal_snd (K := kx.toKnobs)).map a).app d)
  have hf := (((Knobs.LegalOps.legal_fst (K := kx.toKnobs)).map b).app c)
  have hg := (((Knobs.LegalOps.legal_snd (K := kx.toKnobs)).map b).app c)
  have hm := ((((((Knobs.LegalOps.legal_comp (K := kx.toKnobs)).map p).app d).app b).app hf).app hr)
  have hn := ((((((Knobs.LegalOps.legal_comp (K := kx.toKnobs)).map p).app d).app c).app hg).app hr)
  have h12 := ((((((Knobs.LegalOps.legal_pair (K := kx.toKnobs)).map a).app b).app p).app hl).app hm)
  have h13 := ((((((Knobs.LegalOps.legal_pair (K := kx.toKnobs)).map a).app c).app p).app hl).app hn)
  have ht := Zone.plot_whereIn p e hu h12 ((legal_zone.map hxy).app (hR.reindex v))
  have hv := Zone.plot_whereIn p k hu h13 ((legal_zone.map hxz).app hS)
  exact Zone.plot_inf p ht hv

omit [Knobs.LegalOps kx.toKnobs] [LegalOps C] in
theorem legal_toHom : Legal (@toHom G kx C) := by
  apply legal_fun
  intro I X _
  apply plot_fun
  intro J r Y _
  apply plot_fun
  intro L t R hR
  apply plot_fun
  intro M u h _
  exact (hR.reindex u)

end Sub

namespace Hom

theorem legal_image : Legal (@image G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t f hf
  apply plot_fun
  intro M u U hU
  have hx := (((hX.reindex r).reindex t).reindex u)
  have hy := ((hY.reindex t).reindex u)
  have hg := ((legal_graph.map hx).app hy).app (hf.reindex u)
  exact (((Sub.legal_relImage.map hx).app hy).app hg).app hU

theorem legal_preimage : Legal (@preimage G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t f hf
  apply plot_fun
  intro M u U hU
  have hx := (((hX.reindex r).reindex t).reindex u)
  have hy := ((hY.reindex t).reindex u)
  have hg := ((legal_graph.map hx).app hy).app (hf.reindex u)
  exact (((Sub.legal_relPreimage.map hx).app hy).app hg).app hU

theorem legal_ker : Legal (@ker G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t f hf
  have hx := ((hX.reindex r).reindex t)
  have hy := (hY.reindex t)
  exact (((legal_preimage.map hx).app hy).app hf).app (Sub.legal_bot.map hy)

theorem legal_range : Legal (@range G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t f hf
  have hx := ((hX.reindex r).reindex t)
  have hy := (hY.reindex t)
  exact (((legal_image.map hx).app hy).app hf).app (Sub.legal_top.map hx)

theorem legal_rank : Legal (@rank G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t f hf
  have hy := (hY.reindex t)
  exact (Sub.legal_dim.map hy).app (((legal_range.map ((hX.reindex r).reindex t)).app hy).app hf)

end Hom
end Obj
end HXSys

end Conjectures.Bsd.ShaInitialV2.W2.HX
