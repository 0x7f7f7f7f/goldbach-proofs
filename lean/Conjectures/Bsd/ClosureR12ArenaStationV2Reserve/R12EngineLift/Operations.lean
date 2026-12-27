import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XW07EngineHxLaws
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.R12EngineLift.Xtr
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.RcPortalVerbatim.R12HxSysGlobal
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.RcPortalVerbatim.R15Objects
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore
/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
   RankCircuits/HX, NSA/ResidueLaw and EllipticRank/HX, Geo.
   Source ranges in audit/lift_sources.tsv. -/

noncomputable section
open Filter Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open W1 (Scale)
open W2
open W2.HX (Obs Sig Knobs)
open scoped Classical

namespace Conjectures.Bsd.R12EngineLift
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ}

namespace EnginePlot

/-- Pullback form of legal_tuple. The row tests range over legal selectors,
    with the guard BoxedU k of ErXtrClean.XTR.EnginePlot.Row (V2 selector fix). -/
def LegalTupleU (C : HXSysGlobal G κ) : Prop :=
  ∀ {s : Obs G} {P : Probe} {I : P → Obj.{0}}, IndexPlot I →
    ∀ (hs : ∀ p, s.q.Small (I p)) {A : ∀ p, I p → κ.Wire} {x : ∀ p i, C.Pin s (A p i)},
    (∀ (Q : Probe) (u : Arr Q.obj P.obj) (k : ∀ q, I (ieval u q)),
      Conjectures.Bsd.ErXtrClean.XTR.EnginePlot.BoxedU (P := Q) (I := fun q => I (ieval u q)) k →
      Plot (I := Q) (fun q => A (ieval u q) (k q))) →
    (∀ (Q : Probe) (u : Arr Q.obj P.obj) (k : ∀ q, I (ieval u q)),
      Conjectures.Bsd.ErXtrClean.XTR.EnginePlot.BoxedU (P := Q) (I := fun q => I (ieval u q)) k →
      Plot (I := Q) (fun q => x (ieval u q) (k q))) →
    Plot (I := P) (fun p => C.tuple (hs p) (x p))

/-- Pullback form of legal_piZone, with the same selector guard. -/
def LegalPiZoneU (C : HXSysGlobal G κ) : Prop :=
  ∀ {P : Probe} {I : P → Obj.{0}}, IndexPlot I →
    ∀ (hG : ∀ p, G.Small (I p)) {A : ∀ p, I p → κ.Wire} {U : ∀ p i, C.Zone (A p i)},
    (∀ (Q : Probe) (u : Arr Q.obj P.obj) (k : ∀ q, I (ieval u q)),
      Conjectures.Bsd.ErXtrClean.XTR.EnginePlot.BoxedU (P := Q) (I := fun q => I (ieval u q)) k →
      Plot (I := Q) (fun q => A (ieval u q) (k q))) →
    (∀ (Q : Probe) (u : Arr Q.obj P.obj) (k : ∀ q, I (ieval u q)),
      Conjectures.Bsd.ErXtrClean.XTR.EnginePlot.BoxedU (P := Q) (I := fun q => I (ieval u q)) k →
      Plot (I := Q) (fun q => U (ieval u q) (k q))) →
    Plot (I := P) (fun p => C.piZone (hG p) (U p))

theorem tuplePullbacks (C : HXSysGlobal G κ) : LegalTupleU C :=
  fun {_ _ _} h hs {A x} w z => C.legal_tuple h hs (A := A) (x := x) w z

theorem piPullbacks (C : HXSysGlobal G κ) : LegalPiZoneU C :=
  fun {_ _} h hg {A U} w z => C.legal_piZone h hg (A := A) (U := U) w z

end EnginePlot

class EngineHxLaws {G : Scale} {kx : Sig G} (C : HXSysGlobal G kx) : Prop
    extends ErXtrClean.XTR.EnginePlot.Coherent kx.toKnobs where
  legalTupleU : EnginePlot.LegalTupleU C
  legalPiZoneU : EnginePlot.LegalPiZoneU C

theorem EngineHxLaws.ofCoherent (h : ErXtrClean.XTR.EnginePlot.Coherent κ.toKnobs) : EngineHxLaws C where
  toCoherent := h
  legalTupleU := EnginePlot.tuplePullbacks C
  legalPiZoneU := EnginePlot.piPullbacks C

end Conjectures.Bsd.R12EngineLift

namespace Conjectures.Bsd.RcPortalVerbatim.HXGlobal.HXSysGlobal.Obj
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} {s : Obs G} {X Y Z : C.Obj}

namespace Hom
variable (f : Hom X Y)

theorem apply_zero : f (0 : X.El s) = 0 := (f.fn (s := s)).map_zero

theorem graph_iff {x : C.Pin s X.wire} {y : C.Pin s Y.wire}
    (hx : x ∈ C.repr s X.num) (hy : y ∈ C.repr s Y.num) :
    C.pairPin x y ∈ C.repr s f.graph.zone ↔ f (X.view x hx) = Y.view y hy := by
  have hxy : C.pairPin x y ∈ C.repr s (X.prod Y).num :=
    (C.repr_prod X.num Y.num _).mpr ⟨by simpa only [C.fst_pairPin] using hx,
      by simpa only [C.snd_pairPin] using hy⟩
  rw [← Sub.view_mem f.graph hxy,f.mem_graph]
  have e : pairFst ((X.prod Y).view _ hxy) = X.view x hx := by
    change X.view (C.act (Knobs.fst X.wire Y.wire) (C.pairPin x y)) _ = _
    rw [view_eq_iff,C.fst_pairPin,sub_self]
    exact (C.repr s X.den).zero_mem
  have d : pairSnd ((X.prod Y).view _ hxy) = Y.view y hy := by
    change Y.view (C.act (Knobs.snd X.wire Y.wire) (C.pairPin x y)) _ = _
    rw [view_eq_iff,C.snd_pairPin,sub_self]
    exact (C.repr s Y.den).zero_mem
  rw [e,d]

def leftGraph (U : X.Sub) :=
  C.zoneInf f.graph.zone (C.prodZone U.zone Y.num)
def rightGraph (V : Y.Sub) :=
  C.zoneInf f.graph.zone (C.prodZone X.num V.zone)

theorem pair_left {U : X.Sub} {x : C.Pin s X.wire} {y : C.Pin s Y.wire} :
    C.pairPin x y ∈ C.repr s (f.leftGraph U) ↔
      ∃ (hx : x ∈ C.repr s U.zone) (hy : y ∈ C.repr s Y.num),
        f (X.view x (U.hi s hx)) = Y.view y hy := by
  rw [leftGraph,C.repr_zoneInf,C.repr_prod,C.fst_pairPin,C.snd_pairPin]
  exact ⟨fun ⟨h,hx,hy⟩ => ⟨hx,hy,(f.graph_iff (U.hi s hx) hy).mp h⟩,
    fun ⟨hx,hy,e⟩ => ⟨(f.graph_iff (U.hi s hx) hy).mpr e,hx,hy⟩⟩

theorem pair_right {V : Y.Sub} {x : C.Pin s X.wire} {y : C.Pin s Y.wire} :
    C.pairPin x y ∈ C.repr s (f.rightGraph V) ↔
      ∃ (hx : x ∈ C.repr s X.num) (hy : y ∈ C.repr s V.zone),
        f (X.view x hx) = Y.view y (V.hi s hy) := by
  rw [rightGraph,C.repr_zoneInf,C.repr_prod,C.fst_pairPin,C.snd_pairPin]
  exact ⟨fun ⟨h,hx,hy⟩ => ⟨hx,hy,(f.graph_iff hx (V.hi s hy)).mp h⟩,
    fun ⟨hx,hy,e⟩ => ⟨(f.graph_iff hx (V.hi s hy)).mpr e,hx,hy⟩⟩

theorem proj_snd {Z : C.Zone (Knobs.prod X.wire Y.wire)} {y : C.Pin s Y.wire} :
    y ∈ C.repr s (C.imageZone Z (Knobs.snd X.wire Y.wire)) ↔
      ∃ x : C.Pin s X.wire, C.pairPin x y ∈ C.repr s Z := by
  rw [C.repr_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,(C.pairPin_fst_snd z).symm ▸ hz⟩
  · rintro ⟨x,h⟩
    exact ⟨_,h,C.snd_pairPin _ _⟩

theorem proj_fst {Z : C.Zone (Knobs.prod X.wire Y.wire)} {x : C.Pin s X.wire} :
    x ∈ C.repr s (C.imageZone Z (Knobs.fst X.wire Y.wire)) ↔
      ∃ y : C.Pin s Y.wire, C.pairPin x y ∈ C.repr s Z := by
  rw [C.repr_image]
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,(C.pairPin_fst_snd z).symm ▸ hz⟩
  · rintro ⟨y,h⟩
    exact ⟨_,h,C.fst_pairPin _ _⟩

theorem image_zone (U : X.Sub) :
    (f.image U).zone = C.imageZone (f.leftGraph U) (Knobs.snd X.wire Y.wire) := by
  refine le_antisymm (C.zoneSup_le le_rfl ?_) (C.le_zoneSup_left _ _)
  intro s y hy
  refine (proj_snd (X := X) (Y := Y)).mpr ⟨0, f.pair_left.mpr
    ⟨(C.repr s U.zone).zero_mem,Y.le s hy,?_⟩⟩
  rw [view_eq_zero_iff.mpr hy,view_eq_zero_iff.mpr (C.repr s X.den).zero_mem,f.apply_zero]

theorem preimage_zone (V : Y.Sub) :
    (f.preimage V).zone = C.imageZone (f.rightGraph V) (Knobs.fst X.wire Y.wire) := by
  refine le_antisymm (C.zoneSup_le le_rfl ?_) (C.le_zoneSup_left _ _)
  intro s x hx
  refine (proj_fst (X := X) (Y := Y)).mpr ⟨0, f.pair_right.mpr
    ⟨X.le s hx,(C.repr s V.zone).zero_mem,?_⟩⟩
  rw [view_eq_zero_iff.mpr hx,view_eq_zero_iff.mpr (C.repr s Y.den).zero_mem,f.apply_zero]

theorem mem_image (U : X.Sub) (y : Y.El s) :
    (f.image U).contains y ↔ ∃ x, U.contains x ∧ f x = y := by
  obtain ⟨q,hq,rfl⟩ := view_exists y
  rw [Sub.view_mem, f.image_zone, proj_snd (X := X) (Y := Y)]
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨hp,_,he⟩ := f.pair_left.mp h
    exact ⟨_,⟨p,hp,rfl⟩,he⟩
  · rintro ⟨x,⟨p,hp,rfl⟩,e⟩
    exact ⟨p,f.pair_left.mpr ⟨hp,hq,e⟩⟩

theorem mem_preimage (V : Y.Sub) (x : X.El s) :
    (f.preimage V).contains x ↔ V.contains (f x) := by
  obtain ⟨p,hp,rfl⟩ := view_exists x
  rw [Sub.view_mem, f.preimage_zone, proj_fst (X := X) (Y := Y)]
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨_,hq,he⟩ := f.pair_right.mp h
    exact ⟨q,hq,he⟩
  · rintro ⟨q,hq,e⟩
    exact ⟨q,f.pair_right.mpr ⟨hp,hq,e⟩⟩

def descend (X Y : C.Obj) (f : κ.Arr X.wire Y.wire)
    (n : ∀ {s} {p : C.Pin s X.wire}, p ∈ C.repr s X.num → C.act f p ∈ C.repr s Y.num)
    (d : ∀ {s} {p : C.Pin s X.wire}, p ∈ C.repr s X.den → C.act f p ∈ C.repr s Y.den) :
    Hom X Y :=
  (show Descends X Y f from ⟨fun _ h => n h, fun _ h => d h⟩).hom

def zero (X Y : C.Obj) : Hom X Y where
  fn := 0
  graph := ⟨C.prodZone X.num Y.den,
    fun s _ hz => by
      change _ ∈ C.repr s (C.prodZone X.den Y.den) at hz
      rw [C.repr_prod] at hz ⊢; exact ⟨X.le s hz.1, hz.2⟩,
    fun s _ hz => by
      change _ ∈ C.repr s (C.prodZone X.num Y.num)
      rw [C.repr_prod] at hz ⊢; exact ⟨hz.1, Y.le s hz.2⟩⟩
  mem_graph := fun {s} z => QuotientAddGroup.induction_on z fun p => by
    constructor
    · rintro ⟨q, hq, he⟩
      have hd := (C.repr_prod X.den Y.den (p.1 - q)).mp (view_eq_iff.mp he)
      have hq' := (C.repr_prod X.num Y.den q).mp hq
      change (0 : Y.El s) = Y.view _ _; rw [eq_comm, view_eq_zero_iff]
      have hsum : C.act (Knobs.snd X.wire Y.wire) (p.1 - q) + C.act (Knobs.snd X.wire Y.wire) q ∈
          C.repr s Y.den := (C.repr s Y.den).add_mem hd.2 hq'.2
      simpa [← C.act_add, sub_add_cancel] using hsum
    · intro h
      have hp := (C.repr_prod X.num Y.num p.1).mp p.2
      exact ⟨p.1, (C.repr_prod X.num Y.den p.1).mpr ⟨hp.1, view_eq_zero_iff.mp h.symm⟩, rfl⟩

end Hom
namespace Sub

variable {U V : X.Sub} {x : X.El s}

theorem mem_inf : (U ⊓ V).contains x ↔ U.contains x ∧ V.contains x := by
  obtain ⟨p,hp,rfl⟩ := view_exists x
  rw [view_mem,view_mem,view_mem]
  exact C.repr_zoneInf U.zone V.zone s p

end Sub

end Conjectures.Bsd.RcPortalVerbatim.HXGlobal.HXSysGlobal.Obj

namespace Conjectures.Bsd.RcPortalVerbatim.HXGlobal.HXSysGlobal.Obj

variable {G : W1.Scale} {κ : Sig G} {C : HXSysGlobal G κ} {s : Obs G}
  {X Y Z T : C.Obj}

theorem fst_pair (x : X.El s) (y : Y.El s) : pairFst (pairEl x y) = x := by
  obtain ⟨p,hp,rfl⟩ := view_exists x
  obtain ⟨q,hq,rfl⟩ := view_exists y
  change X.view (C.act (Knobs.fst X.wire Y.wire) (C.pairPin p q)) _ = _
  erw [view_eq_iff,C.fst_pairPin,sub_self]
  exact (C.repr s X.den).zero_mem

theorem snd_pair (x : X.El s) (y : Y.El s) : pairSnd (pairEl x y) = y := by
  obtain ⟨p,hp,rfl⟩ := view_exists x
  obtain ⟨q,hq,rfl⟩ := view_exists y
  change Y.view (C.act (Knobs.snd X.wire Y.wire) (C.pairPin p q)) _ = _
  erw [view_eq_iff,C.snd_pairPin,sub_self]
  exact (C.repr s Y.den).zero_mem

theorem pair_eta (z : (X.prod Y).El s) : pairEl (pairFst z) (pairSnd z) = z := by
  obtain ⟨p,hp,rfl⟩ := view_exists z
  change (X.prod Y).view (C.pairPin (C.act (Knobs.fst X.wire Y.wire) p)
    (C.act (Knobs.snd X.wire Y.wire) p)) _ = _
  erw [view_eq_iff,C.pairPin_fst_snd,sub_self]
  exact (C.repr s (X.prod Y).den).zero_mem

theorem prod_ext {u v : (X.prod Y).El s}
    (a : pairFst u = pairFst v) (b : pairSnd u = pairSnd v) : u = v :=
  (pair_eta u).symm.trans ((congrArg₂ pairEl a b).trans (pair_eta v))

structure WireMap (X Y : C.Obj) where
  op : κ.Arr X.wire Y.wire
  n : ∀ {s} {p : C.Pin s X.wire}, p ∈ C.repr s X.num → C.act op p ∈ C.repr s Y.num
  d : ∀ {s} {p : C.Pin s X.wire}, p ∈ C.repr s X.den → C.act op p ∈ C.repr s Y.den

namespace WireMap
def hom (f : WireMap X Y) := Hom.descend X Y f.op f.n f.d
def fst (X Y : C.Obj) : WireMap (X.prod Y) X :=
  ⟨Knobs.fst X.wire Y.wire, fun {_ z} h => ((C.repr_prod X.num Y.num z).mp h).1,
    fun {_ z} h => ((C.repr_prod X.den Y.den z).mp h).1⟩
def snd (X Y : C.Obj) : WireMap (X.prod Y) Y :=
  ⟨Knobs.snd X.wire Y.wire, fun {_ z} h => ((C.repr_prod X.num Y.num z).mp h).2,
    fun {_ z} h => ((C.repr_prod X.den Y.den z).mp h).2⟩

def comp (g : WireMap Y Z) (f : WireMap X Y) : WireMap X Z :=
  ⟨Knobs.Arr.comp g.op f.op,fun h => by rw [C.act_comp]; exact g.n (f.n h),
    fun h => by rw [C.act_comp]; exact g.d (f.d h)⟩

def pair (f : WireMap X Y) (g : WireMap X Z) : WireMap X (Y.prod Z) :=
  ⟨Knobs.Arr.pair f.op g.op,
    fun {_ z} h => by
      apply (C.repr_prod Y.num Z.num _).mpr
      rw [← C.act_comp,← C.act_comp,κ.coherent.fst_pair,κ.coherent.snd_pair]
      exact ⟨f.n h,g.n h⟩,
    fun {_ z} h => by
      apply (C.repr_prod Y.den Z.den _).mpr
      rw [← C.act_comp,← C.act_comp,κ.coherent.fst_pair,κ.coherent.snd_pair]
      exact ⟨f.d h,g.d h⟩⟩

def plus (X : C.Obj) : WireMap (X.prod X) X :=
  ⟨Knobs.add X.wire,
    fun {s z} h => by
      obtain ⟨a,b⟩ := (C.repr_prod X.num X.num z).mp h
      rw [Knobs.add,C.act_add_map]
      exact (C.repr s X.num).add_mem a b,
    fun {s z} h => by
      obtain ⟨a,b⟩ := (C.repr_prod X.den X.den z).mp h
      rw [Knobs.add,C.act_add_map]
      exact (C.repr s X.den).add_mem a b⟩

def opp (X : C.Obj) : WireMap X X :=
  ⟨-Knobs.id X.wire,
    fun {s _} h => by rw [C.act_neg_map,C.act_id]; exact (C.repr s X.num).neg_mem h,
    fun {s _} h => by rw [C.act_neg_map,C.act_id]; exact (C.repr s X.den).neg_mem h⟩

theorem fst_apply (z : (X.prod Y).El s) : (fst X Y).hom z = pairFst z := by
  obtain ⟨p,hp,rfl⟩ := view_exists z
  rfl

theorem snd_apply (z : (X.prod Y).El s) : (snd X Y).hom z = pairSnd z := by
  obtain ⟨p,hp,rfl⟩ := view_exists z
  rfl

theorem comp_apply (g : WireMap Y Z) (f : WireMap X Y) (x : X.El s) :
    (g.comp f).hom x = g.hom (f.hom x) := by
  obtain ⟨p,hp,rfl⟩ := view_exists x
  change Z.view (C.act (Knobs.Arr.comp g.op f.op) p) _ = Z.view (C.act g.op (C.act f.op p)) _
  erw [view_eq_iff,C.act_comp,sub_self]
  exact (C.repr s Z.den).zero_mem

theorem pair_apply (f : WireMap X Y) (g : WireMap X Z) (x : X.El s) :
    (f.pair g).hom x = pairEl (f.hom x) (g.hom x) := by
  obtain ⟨p,hp,rfl⟩ := view_exists x
  apply prod_ext
  · rw [fst_pair]
    change Y.view (C.act (Knobs.fst Y.wire Z.wire) (C.act (Knobs.Arr.pair f.op g.op) p)) _ =
      Y.view (C.act f.op p) _
    erw [view_eq_iff,← C.act_comp,κ.coherent.fst_pair,sub_self]
    exact (C.repr s Y.den).zero_mem
  · rw [snd_pair]
    change Z.view (C.act (Knobs.snd Y.wire Z.wire) (C.act (Knobs.Arr.pair f.op g.op) p)) _ =
      Z.view (C.act g.op p) _
    erw [view_eq_iff,← C.act_comp,κ.coherent.snd_pair,sub_self]
    exact (C.repr s Z.den).zero_mem

end WireMap

theorem fst_add (u v : (X.prod Y).El s) : pairFst (u+v) = pairFst u + pairFst v := by
  simp only [← WireMap.fst_apply]
  exact map_add (WireMap.fst X Y).hom.fn _ _

theorem snd_add (u v : (X.prod Y).El s) : pairSnd (u+v) = pairSnd u + pairSnd v := by
  simp only [← WireMap.snd_apply]
  exact map_add (WireMap.snd X Y).hom.fn _ _

namespace Hom
open WireMap

def comp (g : Hom Y Z) (f : Hom X Y) : Hom X Z where
  fn := g.fn.comp f.fn
  graph :=
    let a := fst X (Y.prod Z)
    let b := snd X (Y.prod Z)
    let c := (fst Y Z).comp b
    let d := (snd Y Z).comp b
    (a.pair d).hom.image ((a.pair c).hom.preimage f.graph ⊓ b.hom.preimage g.graph)
  mem_graph := by
    intro s z
    dsimp only
    rw [mem_image]
    simp only [Sub.mem_inf,mem_preimage,Hom.mem_graph,WireMap.pair_apply,WireMap.comp_apply,
      WireMap.fst_apply,WireMap.snd_apply,fst_pair,snd_pair, AddMonoidHom.comp_apply]
    constructor
    · rintro ⟨w,⟨a,b⟩,rfl⟩
      rw [fst_pair,snd_pair,a,b]
    · intro h
      refine ⟨pairEl (pairFst z) (pairEl (f (pairFst z)) (pairSnd z)),?_⟩
      simp only [fst_pair,snd_pair,pair_eta]
      exact ⟨⟨trivial,h⟩,trivial⟩

def pair (f : Hom X Y) (g : Hom X Z) : Hom X (Y.prod Z) where
  fn {s} := {
    toFun x := pairEl (f x) (g x)
    map_zero' := by
      rw [f.apply_zero,g.apply_zero]
      exact (show pairEl (0 : Y.El s) (0 : Z.El s) = 0 from
        by simpa only [← fst_apply,← snd_apply,(fst Y Z).hom.apply_zero,
          (snd Y Z).hom.apply_zero] using (pair_eta (0 : (Y.prod Z).El s)))
    map_add' x y := by
      apply prod_ext
      · rw [fst_add,fst_pair,fst_pair,fst_pair]
        exact map_add f.fn x y
      · rw [snd_add,snd_pair,snd_pair,snd_pair]
        exact map_add g.fn x y }
  graph :=
    let a := fst X (Y.prod Z)
    let b := snd X (Y.prod Z)
    (a.pair ((fst Y Z).comp b)).hom.preimage f.graph ⊓
      (a.pair ((snd Y Z).comp b)).hom.preimage g.graph
  mem_graph := by
    intro s z
    dsimp only
    simp only [Sub.mem_inf,mem_preimage,Hom.mem_graph,WireMap.pair_apply,WireMap.comp_apply,
      WireMap.fst_apply,WireMap.snd_apply,fst_pair,snd_pair]
    constructor
    · rintro ⟨a,b⟩
      change pairEl (f (pairFst z)) (g (pairFst z)) = pairSnd z
      exact (congrArg₂ pairEl a b).trans (pair_eta _)
    · intro h
      change pairEl (f (pairFst z)) (g (pairFst z)) = pairSnd z at h
      exact ⟨(fst_pair _ _).symm.trans (congrArg pairFst h),
        (snd_pair _ _).symm.trans (congrArg pairSnd h)⟩

def sum (f g : Hom X Y) := (plus Y).hom.comp (f.pair g)

def opposite (f : Hom X Y) := (opp Y).hom.comp f

end Hom
end Conjectures.Bsd.RcPortalVerbatim.HXGlobal.HXSysGlobal.Obj

namespace Conjectures.Bsd.RcPortalVerbatim.HXGlobal.HXSysGlobal.Obj.Hom
variable {G : Scale} {kx : Sig G} {C : HXSysGlobal G kx} {X Y Z : C.Obj}

instance : Zero (Hom X Y) := ⟨zero X Y⟩
instance : Add (Hom X Y) := ⟨sum⟩
instance : Neg (Hom X Y) := ⟨opposite⟩
instance : Law (Hom X Y) C.zoneSpace := ⟨fun f => Law.code f.graph.zone⟩

end Conjectures.Bsd.RcPortalVerbatim.HXGlobal.HXSysGlobal.Obj.Hom
end
