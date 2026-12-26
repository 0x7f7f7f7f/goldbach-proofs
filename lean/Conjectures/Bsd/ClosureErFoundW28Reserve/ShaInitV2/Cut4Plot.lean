import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4Lift
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut2ResidueLaw

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Port of openai/math RankCircuits/HX/{Zone,Sub,External,Hom}.lean,
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   All constructions use the subquotients and graphs of W2cHxCore. -/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2.HX

variable {G : W1.Scale} {kx : Sig G} {C : HXSys G kx} {s : Obs G}

namespace HXSys

variable [Knobs.LegalOps kx.toKnobs] [LegalOps C]

namespace Zone

omit [Knobs.LegalOps kx.toKnobs] in
theorem legal_bot : Legal (fun A => (⊥ : C.Zone A)) := LegalOps.legal_botZone

omit [Knobs.LegalOps kx.toKnobs] in
theorem legal_image : Legal (@image G kx C) := LegalOps.legal_imageZone

omit [Knobs.LegalOps kx.toKnobs] in
theorem legal_ker : Legal (@ker G kx C) := LegalOps.legal_cutZone

omit [Knobs.LegalOps kx.toKnobs] in
theorem legal_prod : Legal (@prod G kx C) := LegalOps.legal_prodZone

omit [Knobs.LegalOps kx.toKnobs] in
theorem legal_dim : Legal (@dim G kx C) := LegalOps.legal_length

theorem legal_inf : Legal (fun A (U V : C.Zone A) => U ⊓ V) := by
  apply legal_fun
  intro I A hA
  apply plot_fun
  intro J r U hU
  apply plot_fun
  intro L t V hV
  exact plot_inf ((hA.reindex r).reindex t) (hU.reindex t) hV

theorem legal_sup : Legal (fun A (U V : C.Zone A) => U ⊔ V) := by
  apply legal_fun
  intro I A hA
  apply plot_fun
  intro J r U hU
  apply plot_fun
  intro L t V hV
  exact plot_sup ((hA.reindex r).reindex t) (hU.reindex t) hV

theorem plot_whereIn {I : Probe} {A B : I → kx.Wire}
    {U : ∀ i, C.Zone (A i)} {V : ∀ i, C.Zone (B i)} {f : ∀ i, kx.Arr (A i) (B i)}
    (hA : Plot A) (hB : Plot B) (hU : Plot U) (hf : Plot f) (hV : Plot V) :
    Plot (fun i => (U i).whereIn (f i) (V i)) := by
  have hP := ((Knobs.LegalOps.legal_prod (K := kx.toKnobs)).map hA).app hB
  have hL := ((Knobs.LegalOps.legal_fst (K := kx.toKnobs)).map hA).app hB
  have hR := ((Knobs.LegalOps.legal_snd (K := kx.toKnobs)).map hA).app hB
  have hg := (((((Knobs.LegalOps.legal_comp (K := kx.toKnobs)).map hP).app hA).app hB).app hf).app hL
  have hh := ((((Knobs.LegalOps.legal_hsub (K := kx.toKnobs)).map hP).app hB).app hg).app hR
  have hK := (((legal_ker.map hP).app hB).app (plot_prod hA hB hU hV)).app hh
  exact (((legal_image.map hP).app hA).app hK).app hL

theorem legal_whereIn : Legal (@whereIn G kx C) := by
  apply legal_fun
  intro I A hA
  apply plot_fun
  intro J r B hB
  apply plot_fun
  intro L t U hU
  apply plot_fun
  intro M u f hf
  apply plot_fun
  intro N v V hV
  exact plot_whereIn ((((hA.reindex r).reindex t).reindex u).reindex v) (((hB.reindex t).reindex u).reindex v) ((hU.reindex u).reindex v) (hf.reindex v) hV

theorem legal_leak : Legal (@leak G kx C) := by
  apply legal_fun
  intro I A hA
  apply plot_fun
  intro J r U hU
  apply plot_fun
  intro L t V hV
  have ha := ((hA.reindex r).reindex t)
  have hu := (legal_dim.map ha).app (hU.reindex t)
  have hi := (legal_dim.map ha).app (plot_inf ha (hU.reindex t) hV)
  exact (ExactResidue.legal_sub.map hu).app hi

end Zone

namespace Obj

theorem legal_prod : Legal (@prod G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  exact plot_prod (hX.reindex r) hY

namespace Sub

omit [Knobs.LegalOps kx.toKnobs] [LegalOps C] in
theorem legal_bot : Legal (fun X : C.Obj => (⊥ : X.Sub)) := by
  apply legal_fun
  intro I X hX
  exact hX.2.2

omit [Knobs.LegalOps kx.toKnobs] [LegalOps C] in
theorem legal_top : Legal (fun X : C.Obj => (⊤ : X.Sub)) := by
  apply legal_fun
  intro I X hX
  exact hX.2.1

theorem legal_inf : Legal (fun (X : C.Obj) (U V : X.Sub) => U ⊓ V) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r U hU
  apply plot_fun
  intro L t V hV
  exact plot_inf ((hX.reindex r).reindex t) (hU.reindex t) hV

theorem legal_sup : Legal (fun (X : C.Obj) (U V : X.Sub) => U ⊔ V) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r U hU
  apply plot_fun
  intro L t V hV
  have hx := ((hX.reindex r).reindex t)
  exact Zone.plot_sup (legal_wire.map hx) ((legal_zone.map hx).app (hU.reindex t))
    ((legal_zone.map hx).app hV)

omit [Knobs.LegalOps kx.toKnobs] in
theorem legal_prod : Legal (@prod G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t U hU
  apply plot_fun
  intro M u V hV
  exact plot_prod (((hX.reindex r).reindex t).reindex u) ((hY.reindex t).reindex u) (hU.reindex u) hV

omit [Knobs.LegalOps kx.toKnobs] in
theorem legal_dim : Legal (@dim G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r U hU
  have hx := (hX.reindex r)
  have hl := Zone.legal_dim (C := C) |>.map (legal_wire.map hx)
  exact (ExactResidue.legal_sub.map (hl.app ((legal_zone.map hx).app hU))).app
    (hl.app (legal_den.map hx))

theorem legal_leak : Legal (@leak G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r U hU
  apply plot_fun
  intro L t V hV
  have hx := ((hX.reindex r).reindex t)
  have hd := legal_dim.map hx
  exact (ExactResidue.legal_sub.map (hd.app (hU.reindex t))).app (hd.app (plot_inf hx (hU.reindex t) hV))

end Sub

omit [Knobs.LegalOps kx.toKnobs] in
theorem legal_dim : Legal (@dim G kx C) :=
  legal_fun fun _ _ h => (Sub.legal_dim.map h).app (Sub.legal_top.map h)

theorem legal_hull : Legal (@hull G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r U hU
  have hx := (hX.reindex r)
  have ha := legal_wire.map hx
  exact Zone.plot_sup ha (Zone.plot_inf ha hU (legal_num.map hx)) (legal_den.map hx)

end Obj

namespace Descends

theorem legal_push : Legal (@push G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t f hf
  apply plot_fun
  intro M u d _
  apply plot_fun
  intro N v U hU
  have hx := ((((hX.reindex r).reindex t).reindex u).reindex v)
  have hy := (((hY.reindex t).reindex u).reindex v)
  have ha := Obj.legal_wire.map hx
  have hb := Obj.legal_wire.map hy
  have hz := (Obj.Sub.legal_zone.map hx).app hU
  exact Zone.plot_sup hb ((((Zone.legal_image.map ha).app hb).app hz).app ((hf.reindex u).reindex v)) (Obj.legal_den.map hy)

theorem legal_pull : Legal (@pull G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t f hf
  apply plot_fun
  intro M u d _
  apply plot_fun
  intro N v V hV
  have hx := ((((hX.reindex r).reindex t).reindex u).reindex v)
  have hy := (((hY.reindex t).reindex u).reindex v)
  exact Zone.plot_whereIn (Obj.legal_wire.map hx) (Obj.legal_wire.map hy) (Obj.legal_num.map hx)
    ((hf.reindex u).reindex v) ((Obj.Sub.legal_zone.map hy).app hV)

theorem legal_hom : Legal (@hom G kx C) := by
  apply legal_fun
  intro I X hX
  apply plot_fun
  intro J r Y hY
  apply plot_fun
  intro L t f hf
  apply plot_fun
  intro M u d _
  have hx := (((hX.reindex r).reindex t).reindex u)
  have hy := ((hY.reindex t).reindex u)
  have ha := Obj.legal_wire.map hx
  have hb := Obj.legal_wire.map hy
  have hi := (Knobs.LegalOps.legal_id (K := kx.toKnobs)).map ha
  have hp := (((((Knobs.LegalOps.legal_pair (K := kx.toKnobs)).map ha).app hb).app ha).app hi).app (hf.reindex u)
  have hz := Obj.plot_prod hx hy
  have ht := Obj.legal_wire.map hz
  exact Zone.plot_sup ht ((((Zone.legal_image.map ha).app ht).app (Obj.legal_num.map hx)).app hp)
    (Obj.legal_den.map hz)

end Descends

end HXSys

end Conjectures.Bsd.ShaInitialV2.W2.HX
