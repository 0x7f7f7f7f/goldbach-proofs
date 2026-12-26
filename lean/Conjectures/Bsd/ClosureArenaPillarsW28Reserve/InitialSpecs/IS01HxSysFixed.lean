import Mathlib
import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

# Sound `HXSysFixed` — Closes `W2c.HXSys.{legal_piZone, legal_tuple}` Exploits

Fixes the exact bug in `ClosureShaInitialV2/W2cHxCore.lean:320-338` exploited by
`exploited pod module`, `exploited portal module`, and `quarantined portal draft/Rigidity.lean` (`zeroDim` / `zone_unique`):
1. `legal_tuple` and `legal_piZone` now require **joint `Boxed` legality** over any
   internal pullback `u : J → P.obj` and `k : ∀ j, I (u j)` (`Boxed k`), matching
   `OAI/NumberTheory/RankCircuits/HX/Basic.lean:86-87` and `W2cHxCore.lean:844` (`Wealth.pi`)!
   A pointwise-only family `(fun i _ => x i)` can no longer turn an arbitrary family of
   zones into a plotted family, completely blocking `rigid_observation` / `zone_unique` / `zeroDim`.
2. `tuple_eval`, `tuple_ext`, and `repr_pi` restore the verbatim `LegalFam A`, `LegalFam x`,
   and `LegalFam U` hypotheses from `OAI/NumberTheory/RankCircuits/HX/Basic.lean:88-97`!

Zero `quarantined portal draft`, zero `exploited portal module`, zero `exploited pod module`, zero `exploited wear module`.
Source: `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.InitialFixedIntegrator.HXFixed

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaInitialV2.W1 (Scale)
open Conjectures.Bsd.ShaInitialV2.W2 (Space Law AllLegal Probe LegalFam IsInternal Boxed
  scaleRSpace)
open Conjectures.Bsd.ShaInitialV2.W2.HX (Obs Knobs Sig)

/-- Exact sound replacement for `W2.HX.HXSys` matching
`OAI/NumberTheory/RankCircuits/HX/Basic.lean:36-109` verbatim.
All 5 `tuple`/`piZone` fields enforce joint `Boxed` legality and `LegalFam` guards! -/
structure HXSysFixed (G : Scale) (kx : Sig G) where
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
      scaleRSpace.plot (fun i => Law.code (length (U i)))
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
  -- Moderate-arity products (verbatim `OAI/HX/Basic.lean:81-97` — JOINT `Boxed` legality!)
  tuple : ∀ {s : Obs G} {I : NSA.Obj.{0}}, s.q.Small I → ∀ {A : I → kx.Wire},
    (∀ i, Pin s (A i)) → Pin s (Knobs.pi A)
  piZone : ∀ {I : NSA.Obj.{0}}, G.Small I → ∀ {A : I → kx.Wire},
    (∀ i, Zone (A i)) → Zone (Knobs.pi A)
  legal_tuple (s) :
    ∀ {P : Probe} (I : P → NSA.Obj.{0}) (hs : ∀ i, s.q.Small (I i))
      (A : ∀ i, I i → kx.Wire) (x : ∀ i k, Pin s (A i k)),
      (∀ {J : Probe} (u : J → P.obj), IsInternal u →
        ∀ (k : ∀ j, I (u j)), Boxed k → LegalFam (fun j => A (u j) (k j))) →
      (∀ {J : Probe} (u : J → P.obj), IsInternal u →
        ∀ (k : ∀ j, I (u j)), Boxed k → LegalFam (fun j => x (u j) (k j))) →
      (pinSpace s).plot (fun i => Law.code (tuple (hs i) (x i)))
  legal_piZone :
    ∀ {P : Probe} (I : P → NSA.Obj.{0}) (hG : ∀ i, G.Small (I i))
      (A : ∀ i, I i → kx.Wire) (U : ∀ i k, Zone (A i k)),
      (∀ {J : Probe} (u : J → P.obj), IsInternal u →
        ∀ (k : ∀ j, I (u j)), Boxed k → LegalFam (fun j => A (u j) (k j))) →
      (∀ {J : Probe} (u : J → P.obj), IsInternal u →
        ∀ (k : ∀ j, I (u j)), Boxed k → LegalFam (fun j => U (u j) (k j))) →
      zoneSpace.plot (fun i => Law.code (piZone (hG i) (U i)))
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
  rplot : ∀ {I : NSA.Obj.{0}} {A : I → kx.Wire}, (∀ i, Zone (A i)) → Prop := fun _ => True

instance instGroupHXFixed {G : Scale} {kx : Sig G} (C : HXSysFixed G kx) (s : Obs G) (A : kx.Wire) :
    AddCommGroup (C.Pin s A) := C.group s A
instance instPinLawHXFixed {G : Scale} {kx : Sig G} (C : HXSysFixed G kx) (s : Obs G) (A : kx.Wire) :
    Law (C.Pin s A) (C.pinSpace s) := C.pinLaw s A
instance instZoneLawHXFixed {G : Scale} {kx : Sig G} (C : HXSysFixed G kx) (A : kx.Wire) :
    Law (C.Zone A) C.zoneSpace := C.zoneLaw A
instance instPinAllHXFixed {G : Scale} {kx : Sig G} (C : HXSysFixed G kx) (s : Obs G) (A : kx.Wire) :
    AllLegal (C.Pin s A) := C.pinAll s A
instance instZoneAllHXFixed {G : Scale} {kx : Sig G} (C : HXSysFixed G kx) (A : kx.Wire) :
    AllLegal (C.Zone A) := C.zoneAll A

end Conjectures.Bsd.InitialFixedIntegrator.HXFixed
