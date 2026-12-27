import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XW07EngineHxLaws
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore
/- SPDX-License-Identifier: Apache-2.0
   openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
   HX/Basic, Scale/Law. Field expansion based on IS01 and Z01.
   V2 selector fix. In legal_tuple and legal_piZone the reindexed row tests now
   range over legal selectors k only, with the guard BoxedU k of EnginePlot.Row
   (ErXtrClean/XW07EngineHxLaws). Upstream HX/Basic lines 86 and 87 make tuple
   and piZone legal functions, and NSA/Law plot_fun tests a function family only
   on input plots. The earlier unguarded test over every selector was stronger
   than upstream and so shrank what a carrier must guarantee. -/
noncomputable section
namespace Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel (Stage Sample)
open Conjectures.Bsd.ShaInitialV2.W1 (Scale)
open Conjectures.Bsd.ShaInitialV2.W2 (Space Law AllLegal Probe LegalFam Global Plot)
open Conjectures.Bsd.ShaInitialV2.W2.HX (Obs Knobs Sig)
open Conjectures.Bsd.ErXtrClean.XTR.EnginePlot (BoxedU)

def IndexPlot {P : Probe} (I : P → NSA.Obj.{0}) : Prop :=
  ∃ (j : Stage) (α : Sample → Type) (fv : ∀ k, α k → Type),
    P.obj.token = GermKit.g j α ∧
    ∀ (i : P), ∃ (r : Reidx j) (iv : ∀ k, α (r k)),
      payload i = GermKit.pay r.stage iv ∧
      (I i).token = GermKit.g r.stage (fun k => fv (r k) (iv k))

structure HXSysGlobal (G : Scale) (kx : Sig G) where
  Pin : Obs G → kx.Wire → Type 1
  [group : ∀ s A, AddCommGroup (Pin s A)]
  Zone : kx.Wire → Type 1
  repr : ∀ {A} (s : Obs G), Zone A → AddSubgroup (Pin s A)
  length : ∀ {A}, Zone A → G.R
  act : ∀ {s A B}, kx.Arr A B → Pin s A → Pin s B
  act_add {s A B} (f : kx.Arr A B) (x y : Pin s A) :
    act f (x + y) = act f x + act f y
  act_id {s A} (x : Pin s A) :
    act (Knobs.id A) x = x
  act_comp {s A B D} (g : kx.Arr B D) (f : kx.Arr A B) (x : Pin s A) :
    act (Knobs.Arr.comp g f) x = act g (act f x)
  act_add_map {s A B} (f g : kx.Arr A B) (x : Pin s A) :
    act (f + g) x = act f x + act g x
  ext {A} (U V : Zone A) : repr ⊤ U = repr ⊤ V → U = V
  length_mono {A} (U V : Zone A) :
    repr ⊤ U ≤ repr ⊤ V → length U ≤ length V
  detect {A} (s) (U V : Zone A) :
    repr ⊤ U ≤ repr ⊤ V →
    (repr s V ≤ repr s U ↔ s.Vanish (length V - length U))
  botZone : ∀ A, Zone A
  imageZone : ∀ {A B}, Zone A → kx.Arr A B → Zone B
  cutZone : ∀ {A B}, Zone A → kx.Arr A B → Zone A
  prodZone : ∀ {A B}, Zone A → Zone B → Zone (Knobs.prod A B)
  repr_bot (A s) : repr s (botZone A) = ⊥
  repr_image {A B} (U : Zone A) (f : kx.Arr A B) {s} (y : Pin s B) :
    y ∈ repr s (imageZone U f) ↔ ∃ x ∈ repr s U, act f x = y
  repr_cut {A B} (U : Zone A) (f : kx.Arr A B) {s} (x : Pin s A) :
    x ∈ repr s (cutZone U f) ↔ x ∈ repr s U ∧ act f x = 0
  repr_prod {A B} (U : Zone A) (V : Zone B) {s} (z : Pin s (Knobs.prod A B)) :
    z ∈ repr s (prodZone U V) ↔
      act (Knobs.fst A B) z ∈ repr s U ∧ act (Knobs.snd A B) z ∈ repr s V
  rank_length {A B} (U : Zone A) (f : kx.Arr A B) :
    length (cutZone U f) + length (imageZone U f) = length U
  pinSpace : Obs G → Space.{2}
  zoneSpace : Space.{2}
  [pinLaw : ∀ s A, Law (Pin s A) (pinSpace s)]
  [zoneLaw : ∀ A, Law (Zone A) zoneSpace]
  [pinAll : ∀ s A, AllLegal (Pin s A)]
  [zoneAll : ∀ A, AllLegal (Zone A)]
  legal_zero (s) :
    ∀ {P : Probe} (A : P → kx.Wire),
      kx.wireSpace.plot (fun i => Law.code (A i)) →
      (pinSpace s).plot (fun i => Law.code (0 : Pin s (A i)))
  legal_add (s) :
    ∀ {P : Probe} (A : P → kx.Wire) (x y : ∀ i, Pin s (A i)),
      kx.wireSpace.plot (fun i => Law.code (A i)) →
      (pinSpace s).plot (fun i => Law.code (x i)) →
      (pinSpace s).plot (fun i => Law.code (y i)) →
      (pinSpace s).plot (fun i => Law.code (x i + y i))
  legal_act (s) :
    ∀ {P : Probe} (A B : P → kx.Wire) (f : ∀ i, kx.Arr (A i) (B i)) (x : ∀ i, Pin s (A i)),
      kx.wireSpace.plot (fun i => Law.code (A i)) →
      kx.wireSpace.plot (fun i => Law.code (B i)) →
      kx.arrSpace.plot (fun i => Law.code (f i)) →
      (pinSpace s).plot (fun i => Law.code (x i)) →
      (pinSpace s).plot (fun i => Law.code (act (f i) (x i)))
  legal_length :
    ∀ {P : Probe} (A : P → kx.Wire) (U : ∀ i, Zone (A i)),
      kx.wireSpace.plot (fun i => Law.code (A i)) →
      zoneSpace.plot (fun i => Law.code (U i)) →
      Global (I := P.obj) (fun i => length (U i))
  legal_botZone :
    ∀ {P : Probe} (A : P → kx.Wire),
      kx.wireSpace.plot (fun i => Law.code (A i)) →
      zoneSpace.plot (fun i => Law.code (botZone (A i)))
  legal_imageZone :
    ∀ {P : Probe} (A B : P → kx.Wire) (U : ∀ i, Zone (A i)) (f : ∀ i, kx.Arr (A i) (B i)),
      kx.wireSpace.plot (fun i => Law.code (A i)) →
      kx.wireSpace.plot (fun i => Law.code (B i)) →
      zoneSpace.plot (fun i => Law.code (U i)) →
      kx.arrSpace.plot (fun i => Law.code (f i)) →
      zoneSpace.plot (fun i => Law.code (imageZone (U i) (f i)))
  legal_cutZone :
    ∀ {P : Probe} (A B : P → kx.Wire) (U : ∀ i, Zone (A i)) (f : ∀ i, kx.Arr (A i) (B i)),
      kx.wireSpace.plot (fun i => Law.code (A i)) →
      kx.wireSpace.plot (fun i => Law.code (B i)) →
      zoneSpace.plot (fun i => Law.code (U i)) →
      kx.arrSpace.plot (fun i => Law.code (f i)) →
      zoneSpace.plot (fun i => Law.code (cutZone (U i) (f i)))
  legal_prodZone :
    ∀ {P : Probe} (A B : P → kx.Wire) (U : ∀ i, Zone (A i)) (V : ∀ i, Zone (B i)),
      kx.wireSpace.plot (fun i => Law.code (A i)) →
      kx.wireSpace.plot (fun i => Law.code (B i)) →
      zoneSpace.plot (fun i => Law.code (U i)) →
      zoneSpace.plot (fun i => Law.code (V i)) →
      zoneSpace.plot (fun i => Law.code (prodZone (U i) (V i)))
  lift_image {s} {I : Probe} {A B : I → kx.Wire} {U : ∀ i, Zone (A i)}
      {f : ∀ i, kx.Arr (A i) (B i)} {y : ∀ i, Pin s (B i)} :
    LegalFam A → LegalFam B → LegalFam U → LegalFam f → LegalFam y →
    (∀ i, y i ∈ repr s (imageZone (U i) (f i))) →
    ∃ x : ∀ i, Pin s (A i), LegalFam x ∧ ∀ i, x i ∈ repr s (U i) ∧ act (f i) (x i) = y i
  -- Moderate products on internal index plots.
  tuple : ∀ {s : Obs G} {I : NSA.Obj.{0}}, s.q.Small I → ∀ {A : I → kx.Wire},
    (∀ i, Pin s (A i)) → Pin s (Knobs.pi A)
  piZone : ∀ {I : NSA.Obj.{0}}, G.Small I → ∀ {A : I → kx.Wire},
    (∀ i, Zone (A i)) → Zone (Knobs.pi A)
  legal_tuple {s : Obs G} {P : Probe} {I : P → NSA.Obj.{0}} : IndexPlot I →
    ∀ (hs : ∀ p, s.q.Small (I p)) {A : ∀ p, I p → kx.Wire}
      {x : ∀ p i, Pin s (A p i)},
    (∀ (Q : Probe) (u : Arr Q.obj P.obj) (k : ∀ q, I (ieval u q)),
      BoxedU (P := Q) (I := fun q => I (ieval u q)) k →
      kx.wireSpace.plot (I := Q) (fun q => Law.code (A (ieval u q) (k q)))) →
    (∀ (Q : Probe) (u : Arr Q.obj P.obj) (k : ∀ q, I (ieval u q)),
      BoxedU (P := Q) (I := fun q => I (ieval u q)) k →
      (pinSpace s).plot (I := Q) (fun q => Law.code (x (ieval u q) (k q)))) →
    (pinSpace s).plot (I := P) (fun p => Law.code (tuple (hs p) (x p)))
  legal_piZone {P : Probe} {I : P → NSA.Obj.{0}} : IndexPlot I →
    ∀ (hG : ∀ p, G.Small (I p)) {A : ∀ p, I p → kx.Wire}
      {U : ∀ p i, Zone (A p i)},
    (∀ (Q : Probe) (u : Arr Q.obj P.obj) (k : ∀ q, I (ieval u q)),
      BoxedU (P := Q) (I := fun q => I (ieval u q)) k →
      kx.wireSpace.plot (I := Q) (fun q => Law.code (A (ieval u q) (k q)))) →
    (∀ (Q : Probe) (u : Arr Q.obj P.obj) (k : ∀ q, I (ieval u q)),
      BoxedU (P := Q) (I := fun q => I (ieval u q)) k →
      zoneSpace.plot (I := Q) (fun q => Law.code (U (ieval u q) (k q)))) →
    zoneSpace.plot (I := P) (fun p => Law.code (piZone (hG p) (U p)))
  tuple_eval {s : Obs G} {I : NSA.Obj.{0}} (hs : s.q.Small I) {A : I → kx.Wire}
    (hA : LegalFam A)
    {x : ∀ i, Pin s (A i)} (hx : LegalFam x) (i : I) :
    act (Knobs.eval A i) (tuple hs x) = x i
  tuple_ext {s : Obs G} {I : NSA.Obj.{0}} (hs : s.q.Small I) {A : I → kx.Wire}
    (hA : LegalFam A)
    (x y : Pin s (Knobs.pi A)) :
    (∀ i, act (Knobs.eval A i) x = act (Knobs.eval A i) y) → x = y
  repr_pi {s : Obs G} {I : NSA.Obj.{0}} (hs : s.q.Small I) (hG : G.Small I) {A : I → kx.Wire}
    (hA : LegalFam A)
    {U : ∀ i, Zone (A i)} (hU : LegalFam U)
    (x : Pin s (Knobs.pi A)) :
    x ∈ repr s (piZone hG U) ↔ ∀ i, act (Knobs.eval A i) x ∈ repr s (U i)
  rplot : ∀ {I : NSA.Obj.{3}} {A : I → kx.Wire}, (∀ i, Zone (A i)) → Prop := fun _ => True

instance instGroupHXGlobal {G : Scale} {kx : Sig G} (C : HXSysGlobal G kx) (s : Obs G) (A : kx.Wire) :
    AddCommGroup (C.Pin s A) := C.group s A
instance instPinLawHXGlobal {G : Scale} {kx : Sig G} (C : HXSysGlobal G kx) (s : Obs G) (A : kx.Wire) :
    Law (C.Pin s A) (C.pinSpace s) := C.pinLaw s A
instance instZoneLawHXGlobal {G : Scale} {kx : Sig G} (C : HXSysGlobal G kx) (A : kx.Wire) :
    Law (C.Zone A) C.zoneSpace := C.zoneLaw A

end Conjectures.Bsd.RcPortalVerbatim.HXGlobal

end
