import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4PlotHom
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4Quotient

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Port of openai/math RankCircuits/HX/Quotient.lean,
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   All constructions use the subquotients and graphs of W2cHxCore. -/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2.HX

variable {G : W1.Scale} {kx : Sig G} {C : HXSys G kx} {s : Obs G}

namespace HXSys

namespace Obj.Sub

theorem legal_obj : Legal (@obj G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r U hU
  have hx := (hX.reindex r)
  exact ⟨hx.1,hU,hx.2.2⟩

theorem legal_quo : Legal (@quo G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r U hU
  have hx := (hX.reindex r)
  exact ⟨hx.1,hx.2.1,hU⟩

theorem plot_inObj {I : Probe} {X : I → C.Obj} {U : ∀ i, (X i).Sub} {x : ∀ i, (X i).El s}
    (hx : Plot x) (h : ∀ i, (U i).contains (x i)) :
    Plot (fun i => inObj (x i) (h i)) := by
  obtain ⟨p,hp,k,rfl⟩ := plot_el hx
  have m : ∀ i, (U i).obj.num.contains (p i) := fun i => view_mem.mp (h i)
  have e : (fun i => inObj ((X i).view (p i) (k i)) (h i)) =
      fun i => (U i).obj.view (p i) (m i) := by
    funext i
    apply (U i).inc_injective
    rw [inc_inObj,inc_view]
  rw [e]
  exact plot_view (X := fun i => (U i).obj) hp m

theorem legal_inObj : Legal (fun (X : C.Obj) (U : X.Sub) (x : X.El s) (h : U.contains x) => inObj x h) := by
  apply legal_fun
  intro I X _
  apply plot_fun
  intro J r U _
  apply plot_fun
  intro L t x hx
  apply plot_fun
  intro M u h _
  exact plot_inObj (hx.reindex u) h

end Obj.Sub

namespace Zone

theorem legal_val : Legal (@val G kx C s) := by
  apply legal_fun
  intro I A _
  apply plot_fun
  intro J r U _
  apply plot_fun
  intro L t x hx
  obtain ⟨p,hp,k,rfl⟩ := Obj.plot_el (X := fun i => (U (t i)).obj) hx
  exact hp

variable [LegalOps C]

theorem legal_obj : Legal (@obj G kx C) := by
  apply legal_fun
  intro I A hA
  apply plot_fun
  intro J r U hU
  exact ⟨(hA.reindex r),hU,(legal_bot (C := C)).map (hA.reindex r)⟩

end Zone

variable [Knobs.LegalOps kx.toKnobs] [LegalOps C]

theorem Descends.plot_hom {I : Probe} {X Y : I → C.Obj}
    {f : ∀ i, kx.Arr (X i).wire (Y i).wire}
    (hX : Plot X) (hY : Plot Y) (hf : Plot f) (d : ∀ i, Descends (X i) (Y i) (f i)) :
    Plot (fun i => (d i).hom) :=
  (((Descends.legal_hom.map hX).app hY).app hf).app (plot_proof d)

namespace Zone

theorem legal_map : Legal (@map G kx C) := by
  apply legal_fun
  intro I A hA
  apply plot_fun
  intro J r B hB
  apply plot_fun
  intro L t U hU
  apply plot_fun
  intro M u V hV
  apply plot_fun
  intro N v f hf
  apply plot_fun
  intro P w h _
  have hx := ((legal_obj.map (((((hA.reindex r).reindex t).reindex u).reindex v).reindex w)).app (((hU.reindex u).reindex v).reindex w))
  have hy := ((legal_obj.map ((((hB.reindex t).reindex u).reindex v).reindex w)).app ((hV.reindex v).reindex w))
  exact Descends.plot_hom hx hy (hf.reindex w) (fun i =>
    (U (u (v (w i)))).desc_map (V (v (w i))) (f (w i)) (h i))

end Zone

namespace Obj.Sub

theorem legal_inc : Legal (@inc G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r U hU
  have hx := (hX.reindex r)
  have hf := (Knobs.LegalOps.legal_id (K := kx.toKnobs)).map (legal_wire.map hx)
  exact Descends.plot_hom ((legal_obj.map hx).app hU) hx hf (fun i => (U i).desc_inc)

theorem legal_proj : Legal (@proj G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r U hU
  have hx := (hX.reindex r)
  have hf := (Knobs.LegalOps.legal_id (K := kx.toKnobs)).map (legal_wire.map hx)
  exact Descends.plot_hom hx ((legal_quo.map hx).app hU) hf (fun i => (U i).desc_proj)

end Obj.Sub

namespace Obj.Hom

theorem legal_restrict : Legal (@restrict G kx C) := by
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
  have hu := ((Sub.legal_obj.map hx).app hU)
  have hi := ((Sub.legal_inc.map hx).app hU)
  exact (((((legal_comp.map hu).app hx).app hy).app (hf.reindex u)).app hi)

theorem legal_corestrict : Legal (@corestrict G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t f hf
  apply plot_fun
  intro M u V hV
  apply plot_fun
  intro N v h _
  have hx := ((((hX.reindex r).reindex t).reindex u).reindex v)
  have hy := (((hY.reindex t).reindex u).reindex v)
  have hv := ((Sub.legal_obj.map hy).app (hV.reindex v))
  have hi := ((Sub.legal_inc.map hy).app (hV.reindex v))
  have hr := (((legal_graph.map hv).app hy).app hi)
  have ht := (((Sub.legal_inv.map hv).app hy).app hr)
  have hg := (((legal_graph.map hx).app hy).app ((hf.reindex u).reindex v))
  exact (((((Sub.legal_after.map hx).app hy).app hv).app ht).app hg)

theorem legal_subMap : Legal (@subMap G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t f hf
  apply plot_fun
  intro M u U hU
  apply plot_fun
  intro N v V hV
  apply plot_fun
  intro P w h _
  have hx := (((((hX.reindex r).reindex t).reindex u).reindex v).reindex w)
  have hy := ((((hY.reindex t).reindex u).reindex v).reindex w)
  have hv := ((Sub.legal_obj.map hy).app (hV.reindex w))
  have hi := ((Sub.legal_inc.map hy).app (hV.reindex w))
  have hr := (((legal_graph.map hv).app hy).app hi)
  have ht := (((Sub.legal_inv.map hv).app hy).app hr)
  have hu := ((Sub.legal_obj.map hx).app ((hU.reindex v).reindex w))
  have hk := ((((legal_restrict.map hx).app hy).app (((hf.reindex u).reindex v).reindex w)).app ((hU.reindex v).reindex w))
  have hg := (((legal_graph.map hu).app hy).app hk)
  exact (((((Sub.legal_after.map hu).app hy).app hv).app ht).app hg)

theorem legal_desc : Legal (@desc G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t f hf
  apply plot_fun
  intro M u U hU
  apply plot_fun
  intro N v h _
  have hx := ((((hX.reindex r).reindex t).reindex u).reindex v)
  have hy := (((hY.reindex t).reindex u).reindex v)
  have hu := ((Sub.legal_quo.map hx).app (hU.reindex v))
  have hi := ((Sub.legal_proj.map hx).app (hU.reindex v))
  have hr := (((legal_graph.map hx).app hu).app hi)
  have ht := (((Sub.legal_inv.map hx).app hu).app hr)
  have hg := (((legal_graph.map hx).app hy).app ((hf.reindex u).reindex v))
  exact (((((Sub.legal_after.map hu).app hx).app hy).app hg).app ht)

theorem legal_quoMap : Legal (@quoMap G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t f hf
  apply plot_fun
  intro M u U hU
  apply plot_fun
  intro N v V hV
  apply plot_fun
  intro P w h _
  have hx := (((((hX.reindex r).reindex t).reindex u).reindex v).reindex w)
  have hy := ((((hY.reindex t).reindex u).reindex v).reindex w)
  have hu := ((Sub.legal_quo.map hx).app ((hU.reindex v).reindex w))
  have hi := ((Sub.legal_proj.map hx).app ((hU.reindex v).reindex w))
  have hr := (((legal_graph.map hx).app hu).app hi)
  have ht := (((Sub.legal_inv.map hx).app hu).app hr)
  have hv := ((Sub.legal_quo.map hy).app (hV.reindex w))
  have hp := ((Sub.legal_proj.map hy).app (hV.reindex w))
  have hk := (((((legal_comp.map hx).app hy).app hv).app hp).app (((hf.reindex u).reindex v).reindex w))
  have hg := (((legal_graph.map hx).app hv).app hk)
  exact (((((Sub.legal_after.map hu).app hx).app hv).app hg).app ht)

end Obj.Hom
end HXSys

end Conjectures.Bsd.ShaInitialV2.W2.HX
