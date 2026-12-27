import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.RcPortalVerbatim.R12HxSysGlobal
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore
/- SPDX-License-Identifier: Apache-2.0
   Copyright (c) 2026 Contributors. All rights reserved.
   openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
   HX subquotients and dimension calculus adapted from X01XtrDepsClean. -/
noncomputable section
namespace Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ShaInitialV2.W1 (Scale)
open Conjectures.Bsd.ShaInitialV2.W2.HX (Obs Knobs Sig)
namespace HXSysGlobal

variable {G : Scale} {kx : Sig G} (C : HXSysGlobal G kx)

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

theorem pairPin_fst_snd {A B : kx.Wire} {s : Obs G} (z : C.Pin s (Knobs.prod A B)) :
    C.pairPin (C.act (Knobs.fst A B) z) (C.act (Knobs.snd A B) z) = z := by
  have hact := congrFun (congrArg (fun m => C.act (s := s) m) (kx.coherent.sum_id A B)) z
  rw [C.act_add_map, C.act_comp, C.act_comp, C.act_id] at hact
  exact hact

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

def dim {X : C.Obj} (U : X.Sub) : G.R := C.length U.zone - C.length X.den

end Sub

def dim (X : C.Obj) : G.R := (⊤ : X.Sub).dim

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

end Hom
end Obj
end HXSysGlobal
namespace HXSysGlobal
section
variable {G : Scale} {kx : Sig G} {C : HXSysGlobal G kx}
namespace Obj.Sub
theorem cut5_zone_le {X : C.Obj} {U V : X.Sub} : U.zone ≤ V.zone ↔ U ≤ V := by
  constructor
  · intro h s x hx
    obtain ⟨p,hp,rfl⟩ := hx
    exact ⟨p,h s hp,rfl⟩
  · intro h s p hp
    obtain ⟨q,hq,he⟩ := h (⟨p,hp,rfl⟩ : U.contains (X.view p (U.hi s hp)))
    simpa using (C.repr s V.zone).add_mem (V.lo s (view_eq_iff.mp he)) hq

end Obj.Sub
end
variable {G : W1.Scale} {kx : Sig G} {C : HXSysGlobal G kx}

namespace Obj.Sub
variable {X : C.Obj} {U V W : X.Sub}

theorem cut5_dim_mono (h : U ≤ V) : U.dim ≤ V.dim :=
  sub_le_sub (C.length_mono U.zone V.zone (cut5_zone_le.mpr h ⊤)) le_rfl
theorem cut5_inf_le_left (U V : X.Sub) : U.inf V ≤ U :=
  cut5_zone_le.mp (C.zoneInf_le_left _ _)
theorem cut5_inf_le_right (U V : X.Sub) : U.inf V ≤ V :=
  cut5_zone_le.mp fun s x h => ((C.repr_zoneInf U.zone V.zone s x).mp h).2
theorem cut5_le_inf (h : W ≤ U) (k : W ≤ V) : W ≤ U.inf V :=
  cut5_zone_le.mp (C.le_zoneInf (cut5_zone_le.mpr h) (cut5_zone_le.mpr k))
theorem cut5_le_sup_left (U V : X.Sub) : U ≤ U.sup V :=
  cut5_zone_le.mp (C.le_zoneSup_left _ _)
theorem cut5_le_sup_right (U V : X.Sub) : V ≤ U.sup V :=
  cut5_zone_le.mp (C.le_zoneSup_right _ _)
theorem cut5_sup_le (h : U ≤ W) (k : V ≤ W) : U.sup V ≤ W :=
  cut5_zone_le.mp (C.zoneSup_le (cut5_zone_le.mpr h) (cut5_zone_le.mpr k))

end Obj.Sub
end HXSysGlobal
end Conjectures.Bsd.RcPortalVerbatim.HXGlobal
end
