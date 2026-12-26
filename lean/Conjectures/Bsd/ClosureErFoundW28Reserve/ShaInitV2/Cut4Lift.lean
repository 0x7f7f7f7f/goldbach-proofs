import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4Image
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4Laws

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Port of openai/math RankCircuits/HX/{Rel,Image}.lean,
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   All constructions use the subquotients and graphs of W2cHxCore. -/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2.HX

variable {G : W1.Scale} {kx : Sig G} {C : HXSys G kx} {s : Obs G}

open Conjectures.Bsd.ShaAvArenaV2

namespace HXSys

variable [Knobs.LegalOps kx.toKnobs] [LegalOps C]

section Plots

variable {I : Probe} {A B : I → kx.Wire} {U V : ∀ i, C.Zone (A i)}
  {W : ∀ i, C.Zone (B i)} {X Y : I → C.Obj}

omit [Knobs.LegalOps kx.toKnobs] in
theorem Zone.plot_prod (hA : Plot A) (hB : Plot B) (hU : Plot U) (hW : Plot W) :
    Plot (fun i => (U i).prod (W i)) :=
  (((LegalOps.legal_prodZone (C := C)).map hA).app hB).app hU |>.app hW

theorem Zone.plot_inf (hA : Plot A) (hU : Plot U) (hV : Plot V) :
    Plot (fun i => U i ⊓ V i) := by
  have hP := ((Knobs.LegalOps.legal_prod (K := kx.toKnobs)).map hA).app hA
  have hf := ((Knobs.LegalOps.legal_fst (K := kx.toKnobs)).map hA).app hA
  have hg := ((Knobs.LegalOps.legal_snd (K := kx.toKnobs)).map hA).app hA
  have hs := ((((Knobs.LegalOps.legal_hsub (K := kx.toKnobs)).map hP).app hA).app hf).app hg
  have hp := Zone.plot_prod hA hA hU hV
  have hk := ((((LegalOps.legal_cutZone (C := C)).map hP).app hA).app hp).app hs
  exact ((((LegalOps.legal_imageZone (C := C)).map hP).app hA).app hk).app hf

theorem Zone.plot_sup (hA : Plot A) (hU : Plot U) (hV : Plot V) :
    Plot (fun i => U i ⊔ V i) := by
  have hP := ((Knobs.LegalOps.legal_prod (K := kx.toKnobs)).map hA).app hA
  have hf := ((Knobs.LegalOps.legal_fst (K := kx.toKnobs)).map hA).app hA
  have hg := ((Knobs.LegalOps.legal_snd (K := kx.toKnobs)).map hA).app hA
  have hs := ((((Knobs.LegalOps.legal_hadd (K := kx.toKnobs)).map hP).app hA).app hf).app hg
  have hp := Zone.plot_prod hA hA hU hV
  exact ((((LegalOps.legal_imageZone (C := C)).map hP).app hA).app hp).app hs

namespace Obj

theorem plot_prod (hX : Plot X) (hY : Plot Y) : Plot (fun i => (X i).prod (Y i)) := by
  have ha := legal_wire.map hX
  have hb := legal_wire.map hY
  exact ⟨((Knobs.LegalOps.legal_prod (K := kx.toKnobs)).map ha).app hb,
    Zone.plot_prod ha hb (legal_num.map hX) (legal_num.map hY),
    Zone.plot_prod ha hb (legal_den.map hX) (legal_den.map hY)⟩

theorem Sub.plot_inf {P Q : ∀ i, (X i).Sub} (hX : Plot X) (hP : Plot P) (hQ : Plot Q) :
    Plot (fun i => P i ⊓ Q i) :=
  Zone.plot_inf (legal_wire.map hX) ((Sub.legal_zone.map hX).app hP) ((Sub.legal_zone.map hX).app hQ)

omit [Knobs.LegalOps kx.toKnobs] in
theorem Sub.plot_prod {P : ∀ i, (X i).Sub} {Q : ∀ i, (Y i).Sub}
    (hX : Plot X) (hY : Plot Y) (hP : Plot P) (hQ : Plot Q) :
    Plot (fun i => (P i).prod (Q i)) :=
  Zone.plot_prod (legal_wire.map hX) (legal_wire.map hY)
    ((Sub.legal_zone.map hX).app hP) ((Sub.legal_zone.map hY).app hQ)

omit [Knobs.LegalOps kx.toKnobs] [LegalOps C] in
theorem Sub.zone_range {P Q : C.Obj} (R : (P.prod Q).Sub) :
    R.range.zone = R.zone.image (Knobs.snd ..) := by
  change R.zone.image _ ⊔ Q.den = _
  apply sup_eq_left.mpr
  intro t y hy
  apply Zone.mem_image.mpr
  refine ⟨C.pairPin 0 y,R.lo t ?_,C.snd_pairPin ..⟩
  apply (C.repr_prod P.den Q.den _).mpr
  rw [C.fst_pairPin,C.snd_pairPin]
  exact ⟨P.den.zero_mem,hy⟩

theorem Sub.plot_lift_range (R : ∀ i, ((X i).prod (Y i)).Sub) (y : ∀ i, (Y i).El s)
    (h : ∀ i, (R i).range.contains (y i)) (hX : Plot X) (hY : Plot Y)
    (hR : Plot R) (hy : Plot y) :
    ∃ x : ∀ i, (X i).El s, Plot x ∧ ∀ i, (R i).contains (pairEl (x i) (y i)) := by
  obtain ⟨p,hp,k,rfl⟩ := plot_el hy
  have hA := legal_wire.map hX
  have hB := legal_wire.map hY
  have hP := legal_wire.map (Obj.plot_prod hX hY)
  have hs := ((Knobs.LegalOps.legal_snd (K := kx.toKnobs)).map hA).app hB
  have hf := ((Knobs.LegalOps.legal_fst (K := kx.toKnobs)).map hA).app hB
  have hz := (Sub.legal_zone.map (Obj.plot_prod hX hY)).app hR
  obtain ⟨z,hz',g⟩ := LegalOps.lift_image (C := C) (I := I) (t := s)
    (A := fun i => Knobs.prod (X i).wire (Y i).wire) (B := fun i => (Y i).wire)
    (U := fun i => (R i).zone) (f := fun i => Knobs.snd (X i).wire (Y i).wire)
    (y := p) hP.asLegal hB.asLegal hz.asLegal hs.asLegal hp.asLegal (by
      intro i
      have hi := Sub.view_mem.mp (h i)
      rw [Sub.zone_range] at hi
      exact hi)
  have hzp : Plot z := plot_iff_legal.mpr hz'
  have hfst := ((((LegalOps.legal_act (C := C) s).map hP).app hA).app hf).app hzp
  let w (i : I) := ((X i).prod (Y i)).view (z i) ((R i).hi s (g i).1)
  refine ⟨fun i => pairFst (w i), ?_, fun i => ?_⟩
  · exact plot_view (X := X) hfst (fun i =>
      ((C.repr_prod (X i).num (Y i).num _).mp ((R i).hi s (g i).1)).1)
  · have e : pairSnd (w i) = (Y i).view (p i) (k i) := by
      unfold w
      rw [El.view_snd, view_eq, (g i).2,sub_self]
      exact Zone.zero_mem _
    change (R i).contains (pairEl (pairFst (w i)) ((Y i).view (p i) (k i)))
    rw [← e,El.eta]
    exact Sub.view_mem.mpr (g i).1

theorem Sub.plot_lift_dom (R : ∀ i, ((X i).prod (Y i)).Sub) (x : ∀ i, (X i).El s)
    (h : ∀ i, (R i).dom.contains (x i)) (hX : Plot X) (hY : Plot Y)
    (hR : Plot R) (hx : Plot x) :
    ∃ y : ∀ i, (Y i).El s, Plot y ∧ ∀ i, (R i).contains (pairEl (x i) (y i)) := by
  obtain ⟨p,hp,k,rfl⟩ := plot_el hx
  have hA := legal_wire.map hX
  have hB := legal_wire.map hY
  have hP := legal_wire.map (Obj.plot_prod hX hY)
  have hs := ((Knobs.LegalOps.legal_snd (K := kx.toKnobs)).map hA).app hB
  have hf := ((Knobs.LegalOps.legal_fst (K := kx.toKnobs)).map hA).app hB
  have hz := (Sub.legal_zone.map (Obj.plot_prod hX hY)).app hR
  obtain ⟨z,hz',g⟩ := LegalOps.lift_image (C := C) (I := I) (t := s)
    (A := fun i => Knobs.prod (X i).wire (Y i).wire) (B := fun i => (X i).wire)
    (U := fun i => (R i).zone) (f := fun i => Knobs.fst (X i).wire (Y i).wire)
    (y := p) hP.asLegal hA.asLegal hz.asLegal hf.asLegal hp.asLegal (by
      intro i
      have hi := Sub.view_mem.mp (h i)
      rw [Sub.zone_dom] at hi
      exact hi)
  have hzp : Plot z := plot_iff_legal.mpr hz'
  have hsnd := ((((LegalOps.legal_act (C := C) s).map hP).app hB).app hs).app hzp
  let w (i : I) := ((X i).prod (Y i)).view (z i) ((R i).hi s (g i).1)
  refine ⟨fun i => pairSnd (w i), ?_, fun i => ?_⟩
  · exact plot_view (X := Y) hsnd (fun i =>
      ((C.repr_prod (X i).num (Y i).num _).mp ((R i).hi s (g i).1)).2)
  · have e : pairFst (w i) = (X i).view (p i) (k i) := by
      unfold w
      rw [El.view_fst, view_eq, (g i).2,sub_self]
      exact Zone.zero_mem _
    change (R i).contains (pairEl ((X i).view (p i) (k i)) (pairSnd (w i)))
    rw [← e,El.eta]
    exact Sub.view_mem.mpr (g i).1

end Obj
end Plots

namespace Obj

variable {I : NSA.Obj.{0}} [ht : Testable I] {X Y : I → C.Obj}

theorem Sub.lift_dom (R : ∀ i, ((X i).prod (Y i)).Sub) (x : ∀ i, (X i).El s)
    (h : ∀ i, (R i).dom.contains (x i))
    (hX : Legal X) (hY : Legal Y) (hR : Legal R) (hx : Legal x) :
    ∃ y : ∀ i, (Y i).El s, Legal y ∧ ∀ i, (R i).contains (pairEl (x i) (y i)) := by
  obtain ⟨y,hy,he⟩ := Sub.plot_lift_dom (I := ⟨I,ht⟩) (X := X) (Y := Y) R x h
    (plot_iff_legal.mpr hX) (plot_iff_legal.mpr hY)
    (plot_iff_legal.mpr hR) (plot_iff_legal.mpr hx)
  exact ⟨y,hy.asLegal,he⟩

namespace Hom

theorem lift_image (f : ∀ i, Hom (X i) (Y i)) (U : ∀ i, (X i).Sub)
    (y : ∀ i, (Y i).El s) (h : ∀ i, ((f i).image (U i)).contains (y i))
    (hX : Legal X) (hY : Legal Y) (hf : Legal f) (hU : Legal U) (hy : Legal y) :
    ∃ x : ∀ i, (X i).El s, Legal x ∧ ∀ i, (U i).contains (x i) ∧ f i (x i) = y i := by
  let P : Probe := ⟨I,ht⟩
  have a : Plot (I := P) X := plot_iff_legal.mpr hX
  have b : Plot (I := P) Y := plot_iff_legal.mpr hY
  have c : Plot (I := P) f := plot_iff_legal.mpr hf
  have d : Plot (I := P) U := plot_iff_legal.mpr hU
  have t : Plot (I := P) (fun i => (⊤ : (Y i).Sub)) := b.2.1
  have g := ((legal_graph.map a).app b).app c
  have l := Sub.plot_inf (Obj.plot_prod a b) g (Sub.plot_prod a b d t)
  obtain ⟨x,hx,m⟩ := Sub.plot_lift_range (I := P) (X := X) (Y := Y)
    (fun i => (f i).graph ⊓ (U i).prod ⊤) y h a b l (plot_iff_legal.mpr hy)
  refine ⟨x,hx.asLegal,fun i => ?_⟩
  have hi := Sub.mem_inf.mp (m i)
  have hu := (Sub.mem_prod.mp hi.2).1
  rw [El.fst_pair] at hu
  exact ⟨hu,pair_mem_graph.mp hi.1⟩

theorem lift_range (f : ∀ i, Hom (X i) (Y i)) (y : ∀ i, (Y i).El s)
    (h : ∀ i, (f i).range.contains (y i))
    (hX : Legal X) (hY : Legal Y) (hf : Legal f) (hy : Legal y) :
    ∃ x : ∀ i, (X i).El s, Legal x ∧ ∀ i, f i (x i) = y i := by
  have ht' : Legal (fun i => (⊤ : (X i).Sub)) :=
    legal_fun fun _ _ hr => (hX.map hr).2.1
  obtain ⟨x,hx,k⟩ := lift_image f (fun _ => ⊤) y h hX hY hf ht' hy
  exact ⟨x,hx,fun i => (k i).2⟩

end Hom
end Obj
end HXSys

end Conjectures.Bsd.ShaInitialV2.W2.HX
