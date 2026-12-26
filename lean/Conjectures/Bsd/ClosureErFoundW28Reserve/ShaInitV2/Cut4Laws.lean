import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4Prod
import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut1Plot

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- Port of openai/math RankCircuits/HX/{Signature,Basic,Pin,Object,Sub,Hom,Rel}.lean,
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
   All constructions use the subquotients and graphs of W2cHxCore. -/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2.HX

variable {G : W1.Scale} {kx : Sig G} {C : HXSys G kx} {s : Obs G}

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA

/- The W2 records retain the operations and spaces. These two propositions restore
   the primitive plot laws of Signature.Coherent and Basic.HX used below. -/
namespace Knobs

class LegalOps (K : Knobs) : Prop where
  legal_prod : Legal (@prod K)
  legal_id : Legal (@id K)
  legal_comp : Legal (@Arr.comp K)
  legal_pair : Legal (@Arr.pair K)
  legal_fst : Legal (@fst K)
  legal_snd : Legal (@snd K)
  legal_inl : Legal (@inl K)
  legal_inr : Legal (@inr K)
  legal_zero : Legal (fun A B => (0 : K.Arr A B))
  legal_hadd : Legal (fun A B (f g : K.Arr A B) => f + g)
  legal_neg : Legal (fun A B (f : K.Arr A B) => -f)
  legal_hsub : Legal (fun A B (f g : K.Arr A B) => f - g)

variable {K : Knobs} {A B D E : K.Wire}

def Arr.prod (f : K.Arr A B) (g : K.Arr D E) :
    K.Arr (Knobs.prod A D) (Knobs.prod B E) :=
  Arr.pair (Arr.comp f (fst A D)) (Arr.comp g (snd A D))

def swap (A B : K.Wire) : K.Arr (prod A B) (prod B A) := Arr.pair (snd A B) (fst A B)

end Knobs

namespace HXSys

class LegalOps (C : HXSys G kx) : Prop where
  legal_zero (s : Obs G) : Legal (fun A => (0 : C.Pin s A))
  legal_add (s : Obs G) : Legal (fun A (x y : C.Pin s A) => x + y)
  legal_act (s : Obs G) : Legal (@HXSys.act G kx C s)
  legal_length : Legal (@HXSys.length G kx C)
  legal_botZone : Legal (C.botZone)
  legal_imageZone : Legal (@HXSys.imageZone G kx C)
  legal_cutZone : Legal (@HXSys.cutZone G kx C)
  legal_prodZone : Legal (@HXSys.prodZone G kx C)
  lift_image {t : Obs G} {I : Probe} {A B : I → kx.Wire} {U : ∀ i, C.Zone (A i)}
      {f : ∀ i, kx.Arr (A i) (B i)} {y : ∀ i, C.Pin t (B i)} :
    Legal A → Legal B → Legal U → Legal f → Legal y →
    (∀ i, (C.imageZone (U i) (f i)).contains (y i)) →
    ∃ x : ∀ i, C.Pin t (A i), Legal x ∧ ∀ i, (U i).contains (x i) ∧ C.act (f i) (x i) = y i

variable {A B D E : kx.Wire}

theorem act_fst (z : C.Pin s (Knobs.prod A B)) : C.act (Knobs.fst ..) z = z.fst := rfl
theorem act_snd (z : C.Pin s (Knobs.prod A B)) : C.act (Knobs.snd ..) z = z.snd := rfl

theorem act_prod (f : kx.Arr A B) (g : kx.Arr D E) (z : C.Pin s (Knobs.prod A D)) :
    C.act (Knobs.Arr.prod f g) z = (C.act f z.fst).pair (C.act g z.snd) := by
  rw [Knobs.Arr.prod,act_pair,C.act_comp,C.act_comp]

theorem act_swap (z : C.Pin s (Knobs.prod A B)) :
    C.act (Knobs.swap A B) z = z.snd.pair z.fst := act_pair .. 

theorem act_wireAdd (z : C.Pin s (Knobs.prod A A)) :
    C.act (Knobs.add A) z = z.fst + z.snd := C.act_add_map .. 

theorem act_wireSub (z : C.Pin s (Knobs.prod A A)) :
    C.act (Knobs.sub A) z = z.fst - z.snd := C.act_sub_map ..

namespace Obj

instance : Law C.Obj (kx.wireSpace.prod (C.zoneSpace.prod C.zoneSpace)) :=
  ⟨fun X => (Law.code X.wire,Law.code X.num,Law.code X.den)⟩

instance : AllLegal C.Obj :=
  ⟨fun X I => ⟨AllLegal.legal_all X.wire I,AllLegal.legal_all X.num I,AllLegal.legal_all X.den I⟩⟩

variable {X Y : C.Obj}

instance : Law X.Sub C.zoneSpace := Law.pull Sub.zone
instance : AllLegal X.Sub := ⟨fun U => AllLegal.legal_all U.zone⟩

instance : Law (Hom X Y) C.zoneSpace := Law.pull Hom.graph
instance : AllLegal (Hom X Y) := ⟨fun f => AllLegal.legal_all f.graph⟩

instance : Law (X.El s) (C.pinSpace s).witness :=
  Law.present (fun (p : C.Pin s X.wire) x => ∃ h, x = X.view p h)

instance : AllLegal (X.El s) := ⟨by
  intro x
  induction x using El.ind with
  | view p h =>
    exact legal_present (R := fun (q : C.Pin s X.wire) z => ∃ k, z = X.view q k)
      (AllLegal.legal_all p) ⟨h,rfl⟩⟩

theorem plot_el {I : Probe} {X : I → C.Obj} {x : ∀ i, (X i).El s} (hx : Plot x) :
    ∃ p : ∀ i, C.Pin s (X i).wire, Plot p ∧
      ∃ h : ∀ i, (X i).num.contains (p i), x = fun i => (X i).view (p i) (h i) := by
  obtain ⟨p,hp,H⟩ := (plot_present
    (fun i (p : C.Pin s (X i).wire) x => ∃ h, x = (X i).view p h) x).mp hx
  choose h e using H
  exact ⟨p,hp,h,funext e⟩

theorem plot_view {I : Probe} {X : I → C.Obj} {p : ∀ i, C.Pin s (X i).wire}
    (hp : Plot p) (h : ∀ i, (X i).num.contains (p i)) :
    Plot (fun i => (X i).view (p i) (h i)) :=
  (plot_present (fun i (q : C.Pin s (X i).wire) x => ∃ k, x = (X i).view q k) _).mpr
    ⟨p,hp,fun i => ⟨h i,rfl⟩⟩

theorem legal_wire : Legal (@wire G kx C) := legal_fun fun _ _ h => h.1
theorem legal_num : Legal (@num G kx C) := legal_fun fun _ _ h => h.2.1
theorem legal_den : Legal (@den G kx C) := legal_fun fun _ _ h => h.2.2

theorem legal_view : Legal (fun X : C.Obj => @view G kx C X s) := by
  apply legal_fun
  intro I X _
  apply plot_fun
  intro J r p hp
  apply plot_fun
  intro L u h _
  exact plot_view (X := fun i => X (r (u i))) (hp.reindex u) h

theorem Sub.legal_zone : Legal (@Sub.zone G kx C) :=
  legal_fun fun _ _ _ => plot_fun fun _ _ _ h => h

theorem Hom.legal_graph : Legal (@Hom.graph G kx C) :=
  legal_fun fun _ _ _ => plot_fun fun _ _ _ _ => plot_fun fun _ _ _ h => h

theorem lift_view {I : NSA.Obj.{0}} [ht : Testable I] {X : I → C.Obj}
    {x : ∀ i, (X i).El s} (hx : Legal x) :
    ∃ p : ∀ i, C.Pin s (X i).wire, Legal p ∧
      ∃ h : ∀ i, (X i).num.contains (p i), x = fun i => (X i).view (p i) (h i) := by
  obtain ⟨p,hp,h,e⟩ := plot_el (I := ⟨I,ht⟩) (X := X) (x := x) (plot_iff_legal.mpr hx)
  exact ⟨p,hp.asLegal,h,e⟩

end Obj

theorem Zone.lift_image [LegalOps C] {I : NSA.Obj.{0}} [ht : Testable I] {A B : I → kx.Wire}
    (U : ∀ i, C.Zone (A i)) (f : ∀ i, kx.Arr (A i) (B i)) (y : ∀ i, C.Pin s (B i))
    (h : ∀ i, ((U i).image (f i)).contains (y i))
    (hA : Legal A) (hB : Legal B) (hU : Legal U) (hf : Legal f) (hy : Legal y) :
    ∃ x : ∀ i, C.Pin s (A i), Legal x ∧ ∀ i, (U i).contains (x i) ∧ C.act (f i) (x i) = y i :=
  LegalOps.lift_image (C := C) (I := ⟨I,ht⟩) (A := A) (B := B) (U := U)
    (f := f) (y := y) hA hB hU hf hy h

end HXSys

end Conjectures.Bsd.ShaInitialV2.W2.HX
