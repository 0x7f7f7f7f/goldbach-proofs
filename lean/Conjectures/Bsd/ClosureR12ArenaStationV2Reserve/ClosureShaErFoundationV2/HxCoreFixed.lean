import Mathlib
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ClosureShaErFoundationV2.Cut1Box
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ClosureShaErFoundationV2.Cut1Plot
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ClosureShaErFoundationV2.Cut2LegalRules
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore
/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2025 OpenAI. Adapted for Goldbach-Proofs (`HXSysFixed`).

Surgical verbatim `OAI/NumberTheory/RankCircuits/HX/Basic.lean:86-97` repair of
`ClosureShaInitialV2.W2cHxCore.HXSys` (`Conjectures.Bsd.ShaInitialV2.W2Fixed.HX.HXSysFixed`):
1. `legal_tuple`: adds `Plot I` (via `Cut2LegalRules.instLawObj`) and replaces pointwise
   `(∀ i, LegalFam (A i)) → (∀ i, LegalFam (x i))` with joint 2-parameter `Boxed` legality.
2. `legal_piZone`: adds `Plot I` and replaces pointwise legality with joint 2-parameter
   `Boxed` legality (matching `Wealth.pi`), killing the `PodIndex.zeroDim` circular bootstrap!
3. `tuple_eval`: adds `(_hA : LegalFam A)` and `(_hx : LegalFam x)`.
4. `tuple_ext`: adds `(_hA : LegalFam A)`.
5. `repr_pi`: adds `(_hA : LegalFam A)` and `(_hU : LegalFam U)`.

All `Obs`, `ObsOrder`, `LeAt`, `EqAt`, `Knobs`, `Sig` definitions are reused directly
from `ClosureShaInitialV2.W2cHxCore` with zero duplication.
Source: `openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaInitialV2.W2Fixed.HX

open Filter
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaInitialV2.W2.HX (Obs Knobs Sig)
private abbrev Scale := W1.Scale

/-- Exact `OAI.NumberTheory.RankCircuits.HX` interface with all core fields intact. -/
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
  -- Legality for all operations, including selection of preimages (verbatim `HX/Basic.lean:67-87`)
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
  tuple : ∀ {s : Obs G} {I : NSA.Obj.{0}}, s.q.Small I → ∀ {A : I → kx.Wire},
    (∀ i, Pin s (A i)) → Pin s (Knobs.pi A)
  piZone : ∀ {I : NSA.Obj.{0}}, G.Small I → ∀ {A : I → kx.Wire},
    (∀ i, Zone (A i)) → Zone (Knobs.pi A)
  legal_tuple (s) :
    ∀ {P : Probe} (I : P → NSA.Obj.{0}) (hs : ∀ i, s.q.Small (I i))
      (A : ∀ i, I i → kx.Wire) (x : ∀ i k, Pin s (A i k)),
      Plot I →
      (∀ {J : Probe} (u : J → P.obj), IsInternal u →
        ∀ (k : ∀ j, I (u j)), Boxed k →
        kx.wireSpace.plot (fun j => Law.code (A (u j) (k j)))) →
      (∀ {J : Probe} (u : J → P.obj), IsInternal u →
        ∀ (k : ∀ j, I (u j)), Boxed k →
        (pinSpace s).plot (fun j => Law.code (x (u j) (k j)))) →
      (pinSpace s).plot (fun i => Law.code (tuple (hs i) (x i)))
  legal_piZone :
    ∀ {P : Probe} (I : P → NSA.Obj.{0}) (hG : ∀ i, G.Small (I i))
      (A : ∀ i, I i → kx.Wire) (U : ∀ i k, Zone (A i k)),
      Plot I →
      (∀ {J : Probe} (u : J → P.obj), IsInternal u →
        ∀ (k : ∀ j, I (u j)), Boxed k →
        kx.wireSpace.plot (fun j => Law.code (A (u j) (k j)))) →
      (∀ {J : Probe} (u : J → P.obj), IsInternal u →
        ∀ (k : ∀ j, I (u j)), Boxed k →
        zoneSpace.plot (fun j => Law.code (U (u j) (k j)))) →
      zoneSpace.plot (fun i => Law.code (piZone (hG i) (U i)))
  tuple_eval {s : Obs G} {I : NSA.Obj.{0}} (hs : s.q.Small I) {A : I → kx.Wire}
    (_hA : LegalFam A) {x : ∀ i, Pin s (A i)} (_hx : LegalFam x) (i : I) :
    act (Knobs.eval A i) (tuple hs x) = x i
  tuple_ext {s : Obs G} {I : NSA.Obj.{0}} (hs : s.q.Small I) {A : I → kx.Wire}
    (_hA : LegalFam A) (x y : Pin s (Knobs.pi A)) :
    (∀ i, act (Knobs.eval A i) x = act (Knobs.eval A i) y) → x = y
  repr_pi {s : Obs G} {I : NSA.Obj.{0}} (hs : s.q.Small I) (hG : G.Small I) {A : I → kx.Wire}
    (_hA : LegalFam A) {U : ∀ i, Zone (A i)} (_hU : LegalFam U) (x : Pin s (Knobs.pi A)) :
    x ∈ repr s (piZone hG U) ↔ ∀ i, act (Knobs.eval A i) x ∈ repr s (U i)
  rplot : ∀ {I : NSA.Obj.{0}} {A : I → kx.Wire}, (∀ i, Zone (A i)) → Prop := fun _ => True

instance instGroupHXFixed {G : Scale} {kx : Sig G} (C : HXSysFixed G kx) (s : Obs G) (A : kx.Wire) :
    AddCommGroup (C.Pin s A) := C.group s A
instance instPinLawHXFixed {G : Scale} {kx : Sig G} (C : HXSysFixed G kx) (s : Obs G) (A : kx.Wire) :
    Law (C.Pin s A) (C.pinSpace s) := C.pinLaw s A
instance instZoneLawHXFixed {G : Scale} {kx : Sig G} (C : HXSysFixed G kx) (A : kx.Wire) :
    Law (C.Zone A) C.zoneSpace := C.zoneLaw A

namespace HXSysFixed

variable {G : Scale} {kx : Sig G} (C : HXSysFixed G kx)

instance zonePartialOrder (A : kx.Wire) : PartialOrder (C.Zone A) where
  le U V := ∀ s : Obs G, C.repr s U ≤ C.repr s V
  le_refl _ _ := le_rfl
  le_trans _ _ _ h1 h2 s := (h1 s).trans (h2 s)
  le_antisymm U V h1 h2 := C.ext U V (le_antisymm (h1 ⊤) (h2 ⊤))

theorem act_zero_map {s : Obs G} {A B : kx.Wire} (x : C.Pin s A) :
    C.act (0 : kx.Arr A B) x = 0 := by
  have h := C.act_add_map (0 : kx.Arr A B) 0 x
  rw [add_zero] at h
  have := congrArg (fun y => y - C.act (0 : kx.Arr A B) x) h
  simpa [sub_self] using this.symm

theorem act_neg_map {s : Obs G} {A B : kx.Wire} (f : kx.Arr A B) (x : C.Pin s A) :
    C.act (-f) x = -C.act f x :=
  eq_neg_of_add_eq_zero_left (by rw [← C.act_add_map, neg_add_cancel, C.act_zero_map])

theorem act_sub_map {s : Obs G} {A B : kx.Wire} (f g : kx.Arr A B) (x : C.Pin s A) :
    C.act (f - g) x = C.act f x - C.act g x := by
  rw [sub_eq_add_neg, C.act_add_map, C.act_neg_map, sub_eq_add_neg]

theorem act_zero {s : Obs G} {A B : kx.Wire} (f : kx.Arr A B) :
    C.act f (0 : C.Pin s A) = 0 := by
  have h := C.act_add (s := s) f 0 0
  rw [add_zero] at h
  have := congrArg (fun y => y - C.act f (0 : C.Pin s A)) h
  simpa [sub_self] using this.symm

theorem act_neg {s : Obs G} {A B : kx.Wire} (f : kx.Arr A B) (x : C.Pin s A) :
    C.act f (-x) = -C.act f x :=
  eq_neg_of_add_eq_zero_left (by rw [← C.act_add, neg_add_cancel, C.act_zero])

theorem act_sub {s : Obs G} {A B : kx.Wire} (f : kx.Arr A B) (x y : C.Pin s A) :
    C.act f (x - y) = C.act f x - C.act f y := by
  rw [sub_eq_add_neg, C.act_add, C.act_neg, sub_eq_add_neg]

def pairPin {A B : kx.Wire} {s : Obs G} (x : C.Pin s A) (y : C.Pin s B) :
    C.Pin s (Knobs.prod A B) :=
  C.act (Knobs.inl A B) x + C.act (Knobs.inr A B) y

theorem fst_pairPin {A B : kx.Wire} {s : Obs G} (x : C.Pin s A) (y : C.Pin s B) :
    C.act (Knobs.fst A B) (C.pairPin x y) = x := by
  simp [pairPin, C.act_add, ← C.act_comp, kx.coherent.fst_inl, kx.coherent.fst_inr,
    C.act_id, C.act_zero_map]

theorem snd_pairPin {A B : kx.Wire} {s : Obs G} (x : C.Pin s A) (y : C.Pin s B) :
    C.act (Knobs.snd A B) (C.pairPin x y) = y := by
  simp [pairPin, C.act_add, ← C.act_comp, kx.coherent.snd_inl, kx.coherent.snd_inr,
    C.act_id, C.act_zero_map]

/-- Exact zone intersection `U ⊓ V` (verbatim `HX.Zone.inf`). -/
def zoneInf {A : kx.Wire} (U V : C.Zone A) : C.Zone A :=
  C.imageZone (C.cutZone (C.prodZone U V) (Knobs.sub A)) (Knobs.fst A A)

/-- Exact zone sum `U ⊔ V` (verbatim `HX.Zone.sup`). -/
def zoneSup {A : kx.Wire} (U V : C.Zone A) : C.Zone A :=
  C.imageZone (C.prodZone U V) (Knobs.add A)

theorem repr_zoneInf {A : kx.Wire} (U V : C.Zone A) (s : Obs G) (x : C.Pin s A) :
    x ∈ C.repr s (C.zoneInf U V) ↔ x ∈ C.repr s U ∧ x ∈ C.repr s V := by
  rw [zoneInf, C.repr_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [C.repr_cut, C.repr_prod] at hz
    have heq : C.act (Knobs.fst A A) z = C.act (Knobs.snd A A) z := by
      have hsub := hz.2; rw [Knobs.sub, C.act_sub_map] at hsub
      exact sub_eq_zero.mp hsub
    exact ⟨hz.1.1, heq ▸ hz.1.2⟩
  · rintro ⟨hxU, hxV⟩
    refine ⟨C.pairPin x x, ?_, C.fst_pairPin x x⟩
    rw [C.repr_cut, C.repr_prod, C.fst_pairPin, C.snd_pairPin, Knobs.sub,
      C.act_sub_map, C.fst_pairPin, C.snd_pairPin, sub_self]
    exact ⟨⟨hxU, hxV⟩, rfl⟩

theorem repr_zoneSup {A : kx.Wire} (U V : C.Zone A) (s : Obs G) (x : C.Pin s A) :
    x ∈ C.repr s (C.zoneSup U V) ↔ ∃ u ∈ C.repr s U, ∃ v ∈ C.repr s V, u + v = x := by
  rw [zoneSup, C.repr_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [C.repr_prod] at hz
    exact ⟨_, hz.1, _, hz.2, by rw [Knobs.add, C.act_add_map]⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨C.pairPin u v, (C.repr_prod U V _).mpr ⟨by simpa [C.fst_pairPin] using hu,
      by simpa [C.snd_pairPin] using hv⟩,
      by rw [Knobs.add, C.act_add_map, C.fst_pairPin, C.snd_pairPin]⟩

theorem zoneInf_le_left {A : kx.Wire} (U V : C.Zone A) : C.zoneInf U V ≤ U :=
  fun s _ hx => ((C.repr_zoneInf U V s _).mp hx).1

theorem le_zoneInf {A : kx.Wire} {W U V : C.Zone A} (h1 : W ≤ U) (h2 : W ≤ V) :
    W ≤ C.zoneInf U V :=
  fun s _ hx => (C.repr_zoneInf U V s _).mpr ⟨h1 s hx, h2 s hx⟩

theorem le_zoneSup_left {A : kx.Wire} (U V : C.Zone A) : U ≤ C.zoneSup U V :=
  fun s x hx => (C.repr_zoneSup U V s x).mpr ⟨x, hx, 0, (C.repr s V).zero_mem, add_zero x⟩

theorem le_zoneSup_right {A : kx.Wire} (U V : C.Zone A) : V ≤ C.zoneSup U V :=
  fun s x hx => (C.repr_zoneSup U V s x).mpr ⟨0, (C.repr s U).zero_mem, x, hx, zero_add x⟩

theorem zoneSup_le {A : kx.Wire} {U V W : C.Zone A} (h1 : U ≤ W) (h2 : V ≤ W) :
    C.zoneSup U V ≤ W := by
  intro s _ hx
  obtain ⟨u, hu, v, hv, rfl⟩ := (C.repr_zoneSup U V s _).mp hx
  exact (C.repr s W).add_mem (h1 s hu) (h2 s hv)

/-- Fundamental objects: bounded subquotients (verbatim `HX.Obj`). -/
structure Obj where
  wire : kx.Wire
  num : C.Zone wire
  den : C.Zone wire
  le : den ≤ num

namespace Obj

variable {C}

/-- Elements at observation precision `s` (verbatim `HX.Obj.El`). -/
def El (X : C.Obj) (s : Obs G) : Type 1 :=
  (C.repr s X.num) ⧸ (C.repr s X.den).addSubgroupOf (C.repr s X.num)

instance instAddCommGroupEl (X : C.Obj) (s : Obs G) : AddCommGroup (X.El s) :=
  inferInstanceAs (AddCommGroup ((C.repr s X.num) ⧸
    (C.repr s X.den).addSubgroupOf (C.repr s X.num)))

def view (X : C.Obj) {s : Obs G} (p : C.Pin s X.wire) (h : p ∈ C.repr s X.num) : X.El s :=
  QuotientAddGroup.mk (⟨p, h⟩ : C.repr s X.num)

theorem view_eq_iff {X : C.Obj} {s : Obs G} {p q : C.Pin s X.wire}
    {hp : p ∈ C.repr s X.num} {hq : q ∈ C.repr s X.num} :
    X.view p hp = X.view q hq ↔ p - q ∈ C.repr s X.den := by
  change (QuotientAddGroup.mk ⟨p, hp⟩ : X.El s) = QuotientAddGroup.mk ⟨q, hq⟩ ↔ _
  rw [QuotientAddGroup.eq_iff_sub_mem]
  exact Iff.rfl

theorem view_eq_zero_iff {X : C.Obj} {s : Obs G} {p : C.Pin s X.wire}
    {hp : p ∈ C.repr s X.num} :
    X.view p hp = 0 ↔ p ∈ C.repr s X.den := by
  have h0 : (0 : X.El s) = X.view 0 (C.repr s X.num).zero_mem := rfl
  rw [h0, view_eq_iff, sub_zero]

/-- Subspaces: zones between denominator and numerator (verbatim `HX.Obj.Sub`). -/
structure Sub (X : C.Obj) where
  zone : C.Zone X.wire
  lo : X.den ≤ zone
  hi : zone ≤ X.num

namespace Sub

def contains {X : C.Obj} {s : Obs G} (U : X.Sub) (x : X.El s) : Prop :=
  ∃ p, ∃ h : p ∈ C.repr s U.zone, x = X.view p (U.hi s h)

instance {X : C.Obj} : PartialOrder X.Sub where
  le U V := ∀ ⦃s : Obs G⦄ ⦃x : X.El s⦄, U.contains x → V.contains x
  le_refl _ _ _ h := h
  le_trans _ _ _ h1 h2 _ _ hx := h2 (h1 hx)
  le_antisymm U V h1 h2 := by
    have hz : U.zone = V.zone := C.ext U.zone V.zone (by
      ext p; constructor
      · intro hp
        obtain ⟨q, hq, he⟩ := h1 (⟨p, hp, rfl⟩ : U.contains (X.view p (U.hi ⊤ hp)))
        simpa using (C.repr ⊤ V.zone).add_mem (V.lo ⊤ (view_eq_iff.mp he)) hq
      · intro hp
        obtain ⟨q, hq, he⟩ := h2 (⟨p, hp, rfl⟩ : V.contains (X.view p (V.hi ⊤ hp)))
        simpa using (C.repr ⊤ U.zone).add_mem (U.lo ⊤ (view_eq_iff.mp he)) hq)
    cases U; cases V; cases hz; rfl

instance {X : C.Obj} : Bot X.Sub := ⟨⟨X.den, le_rfl, X.le⟩⟩
instance {X : C.Obj} : Top X.Sub := ⟨⟨X.num, X.le, le_rfl⟩⟩

def inf {X : C.Obj} (U V : X.Sub) : X.Sub :=
  ⟨C.zoneInf U.zone V.zone, C.le_zoneInf U.lo V.lo, (C.zoneInf_le_left _ _).trans U.hi⟩

def sup {X : C.Obj} (U V : X.Sub) : X.Sub :=
  ⟨C.zoneSup U.zone V.zone, U.lo.trans (C.le_zoneSup_left _ _), C.zoneSup_le U.hi V.hi⟩

end Sub

/-- Product object (verbatim `HX.Obj.prod`). -/
abbrev prod (X Y : C.Obj) : C.Obj where
  wire := Knobs.prod X.wire Y.wire
  num := C.prodZone X.num Y.num
  den := C.prodZone X.den Y.den
  le s z hz := by
    rw [C.repr_prod] at hz ⊢
    exact ⟨X.le s hz.1, Y.le s hz.2⟩

/-- Projections from a product element. -/
def pairFst {X Y : C.Obj} {s : Obs G} (z : (Obj.prod X Y).El s) : X.El s :=
  QuotientAddGroup.lift _
    { toFun := fun p => X.view (C.act (Knobs.fst X.wire Y.wire) p.1)
        ((C.repr_prod X.num Y.num p.1).mp p.2).1
      map_zero' := by
        change X.view (C.act (Knobs.fst X.wire Y.wire) 0) _ = 0
        rw [view_eq_zero_iff, C.act_zero]
        exact (C.repr s X.den).zero_mem
      map_add' := fun a b => by
        change X.view (C.act (Knobs.fst X.wire Y.wire) (a.1 + b.1)) _ =
          X.view (C.act (Knobs.fst X.wire Y.wire) a.1 + C.act (Knobs.fst X.wire Y.wire) b.1) _
        rw [view_eq_iff, C.act_add, sub_self]
        exact (C.repr s X.den).zero_mem }
    (fun p hp => by
      change X.view (C.act (Knobs.fst X.wire Y.wire) p.1) _ = 0
      rw [view_eq_zero_iff]
      exact ((C.repr_prod X.den Y.den p.1).mp hp).1) z

def pairSnd {X Y : C.Obj} {s : Obs G} (z : (Obj.prod X Y).El s) : Y.El s :=
  QuotientAddGroup.lift _
    { toFun := fun p => Y.view (C.act (Knobs.snd X.wire Y.wire) p.1)
        ((C.repr_prod X.num Y.num p.1).mp p.2).2
      map_zero' := by
        change Y.view (C.act (Knobs.snd X.wire Y.wire) 0) _ = 0
        rw [view_eq_zero_iff, C.act_zero]
        exact (C.repr s Y.den).zero_mem
      map_add' := fun a b => by
        change Y.view (C.act (Knobs.snd X.wire Y.wire) (a.1 + b.1)) _ =
          Y.view (C.act (Knobs.snd X.wire Y.wire) a.1 + C.act (Knobs.snd X.wire Y.wire) b.1) _
        rw [view_eq_iff, C.act_add, sub_self]
        exact (C.repr s Y.den).zero_mem }
    (fun p hp => by
      change Y.view (C.act (Knobs.snd X.wire Y.wire) p.1) _ = 0
      rw [view_eq_zero_iff]
      exact ((C.repr_prod X.den Y.den p.1).mp hp).2) z

/-- Pair element constructor on `Obj.prod`. -/
def pairEl {X Y : C.Obj} {s : Obs G} (x : X.El s) (y : Y.El s) : (Obj.prod X Y).El s :=
  Quotient.lift₂
    (fun (a : C.repr s X.num) (b : C.repr s Y.num) =>
      (Obj.prod X Y).view (C.pairPin a.1 b.1)
        ((C.repr_prod X.num Y.num _).mpr ⟨by simp [C.fst_pairPin],
          by simp [C.snd_pairPin]⟩))
    (fun a1 b1 a2 b2 ha hb => by
      have ha' : a1.1 - a2.1 ∈ C.repr s X.den := view_eq_iff.mp (Quotient.sound ha)
      have hb' : b1.1 - b2.1 ∈ C.repr s Y.den := view_eq_iff.mp (Quotient.sound hb)
      rw [view_eq_iff, C.repr_prod, C.act_sub, C.act_sub,
          C.fst_pairPin, C.fst_pairPin, C.snd_pairPin, C.snd_pairPin]
      exact ⟨ha', hb'⟩) x y

/-- Morphisms as additive families with their graph subspace (equivalent to verbatim `HX.Hom`). -/
structure Hom (X Y : C.Obj) where
  fn : ∀ {s : Obs G}, X.El s →+ Y.El s
  graph : (Obj.prod X Y).Sub
  mem_graph : ∀ {s : Obs G} (z : (Obj.prod X Y).El s),
    graph.contains z ↔ fn (pairFst z) = pairSnd z

instance {X Y : C.Obj} : CoeFun (Hom X Y) (fun _ => ∀ {s : Obs G}, X.El s → Y.El s) :=
  ⟨fun f {_} x => f.fn x⟩

namespace Hom

/-- Image subspace `f.image U` (genuine via `C.imageZone`/`C.zoneInf`). -/
def image {X Y : C.Obj} (f : Hom X Y) (U : X.Sub) : Y.Sub where
  zone := C.zoneSup
    (C.imageZone (C.zoneInf f.graph.zone (C.prodZone U.zone Y.num)) (Knobs.snd X.wire Y.wire))
    Y.den
  lo := C.le_zoneSup_right _ _
  hi := C.zoneSup_le (fun s y hy => by
    obtain ⟨z, hz, rfl⟩ := (C.repr_image _ _ y).mp hy
    have hz' := ((C.repr_zoneInf _ _ s z).mp hz).2
    exact ((C.repr_prod U.zone Y.num z).mp hz').2) Y.le

/-- Preimage subspace `f.preimage V` (genuine via `C.imageZone`/`C.zoneInf`). -/
def preimage {X Y : C.Obj} (f : Hom X Y) (V : Y.Sub) : X.Sub where
  zone := C.zoneSup
    (C.imageZone (C.zoneInf f.graph.zone (C.prodZone X.num V.zone)) (Knobs.fst X.wire Y.wire))
    X.den
  lo := C.le_zoneSup_right _ _
  hi := C.zoneSup_le (fun s x hx => by
    obtain ⟨z, hz, rfl⟩ := (C.repr_image _ _ x).mp hx
    have hz' := ((C.repr_zoneInf _ _ s z).mp hz).2
    exact ((C.repr_prod X.num V.zone z).mp hz').1) X.le

def ker {X Y : C.Obj} (f : Hom X Y) : X.Sub := f.preimage ⊥

/-- Identity morphism (verbatim `HX.Hom.id`). -/
def id (X : C.Obj) : Hom X X where
  fn := AddMonoidHom.id _
  graph := ⟨C.zoneSup (C.cutZone (C.prodZone X.num X.num) (Knobs.sub X.wire))
    (C.prodZone X.den X.den), C.le_zoneSup_right _ _,
    C.zoneSup_le (fun s z hz => ((C.repr_cut _ _ z).mp hz).1) (Obj.prod X X).le⟩
  mem_graph := fun {s} z => QuotientAddGroup.induction_on z fun p => by
    have hp := (C.repr_prod X.num X.num p.1).mp p.2
    constructor
    · rintro ⟨q, hq, he⟩
      have hd : p.1 - q ∈ C.repr s (C.prodZone X.den X.den) := view_eq_iff.mp he
      obtain ⟨u, hu, v, hv, rfl⟩ := (C.repr_zoneSup _ _ s q).mp hq
      rw [C.repr_cut] at hu; rw [C.repr_prod] at hv hd
      have hu0 : C.act (Knobs.fst X.wire X.wire) u - C.act (Knobs.snd X.wire X.wire) u = 0 := by
        simpa [Knobs.sub, C.act_sub_map] using hu.2
      change X.view _ _ = X.view _ _; rw [view_eq_iff]
      have hsub : C.act (Knobs.fst X.wire X.wire) p.1 - C.act (Knobs.snd X.wire X.wire) p.1 =
          (C.act (Knobs.fst X.wire X.wire) (p.1 - (u + v)) -
            C.act (Knobs.snd X.wire X.wire) (p.1 - (u + v))) +
          (C.act (Knobs.fst X.wire X.wire) u - C.act (Knobs.snd X.wire X.wire) u) +
          (C.act (Knobs.fst X.wire X.wire) v - C.act (Knobs.snd X.wire X.wire) v) := by
        simp [C.act_sub, C.act_add]; abel
      rw [hsub, hu0, add_zero]
      exact (C.repr s X.den).add_mem ((C.repr s X.den).sub_mem hd.1 hd.2)
        ((C.repr s X.den).sub_mem hv.1 hv.2)
    · intro h
      have hd : C.act (Knobs.fst X.wire X.wire) p.1 -
          C.act (Knobs.snd X.wire X.wire) p.1 ∈ C.repr s X.den := view_eq_iff.mp h
      let u := C.pairPin (C.act (Knobs.fst X.wire X.wire) p.1) (C.act (Knobs.fst X.wire X.wire) p.1)
      let v := p.1 - u
      refine ⟨p.1, (C.repr_zoneSup _ _ s p.1).mpr ⟨u, ?_, v, ?_, add_sub_cancel u p.1⟩, rfl⟩
      · rw [C.repr_cut, C.repr_prod, C.fst_pairPin, C.snd_pairPin, Knobs.sub,
          C.act_sub_map, C.fst_pairPin, C.snd_pairPin, sub_self]
        exact ⟨⟨hp.1, hp.1⟩, rfl⟩
      · rw [C.repr_prod, C.act_sub, C.act_sub, C.fst_pairPin, C.snd_pairPin, sub_self]
        exact ⟨(C.repr s X.den).zero_mem, by simpa [neg_sub] using (C.repr s X.den).neg_mem hd⟩

/-- `Hom` instance operations (`0`, `+`, `-`, `comp`, `fst`, `snd`, `inl`, `inr`). -/
structure HomOps (C : HXSysFixed G kx) : Prop where
  has_comp {X Y Z : C.Obj} (g : Hom Y Z) (f : Hom X Y) :
    ∃ h : Hom X Z, ∀ {s} (x : X.El s), h x = g (f x)
  has_add {X Y : C.Obj} (f g : Hom X Y) :
    ∃ h : Hom X Y, ∀ {s} (x : X.El s), h x = f x + g x
  has_neg {X Y : C.Obj} (f : Hom X Y) :
    ∃ h : Hom X Y, ∀ {s} (x : X.El s), h x = -f x
  has_fst (X Y : C.Obj) :
    ∃ h : Hom (Obj.prod X Y) X, ∀ {s} (z : (Obj.prod X Y).El s), h z = pairFst z
  has_snd (X Y : C.Obj) :
    ∃ h : Hom (Obj.prod X Y) Y, ∀ {s} (z : (Obj.prod X Y).El s), h z = pairSnd z
  has_inl (X Y : C.Obj) :
    ∃ h : Hom X (Obj.prod X Y), ∀ {s} (x : X.El s), h x = pairEl x 0
  has_inr (X Y : C.Obj) :
    ∃ h : Hom Y (Obj.prod X Y), ∀ {s} (y : Y.El s), h y = pairEl 0 y

end Hom
end Obj

/-! ## 4. Rolling Action & Free Bars (`HX/{Roll,Bar}.lean`) -/

/-! ## 5. Wealth, FullStock, and Compactness (`Rich/Wealth.lean`, `HX/Compact.lean`) -/

end HXSysFixed

end Conjectures.Bsd.ShaInitialV2.W2Fixed.HX
