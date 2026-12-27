import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X05Stack
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X06Iteration
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Average
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Line
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Tape
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Lane
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08ReefAndFieldsClean
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Sampling
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Scripts
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X08Uniform
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X10Decode
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X10Grain
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X11Capacity
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X11Scale
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X11Seating
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X14AfterLocationPlayback
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XP02Reset
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XP04Locate
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XP21SampleBudget
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XP22SampleSize
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XP23SeatedSample
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XP24TokenBounds
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XP25WritePairs
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XP26TransferLadder
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XP27TokenRequest
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XP28Playback
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.XW03WritesAndCarries
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.RcPortalVerbatim.R12HxSysGlobal
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.RcPortalVerbatim.R15Objects
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore
import Conjectures.Bsd.ClosureShaInitialV2.W3_FlagsPodXtr
import Conjectures.Bsd.ClosureShaInitialV2.W3_W1Leaves
/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
   RankCircuits/HX, NSA/ResidueLaw and EllipticRank/XTR.
   Source ranges in audit/lift_sources.tsv. -/

noncomputable section

/- The product and view fragment of R15. There is no dependency on the portal. -/

namespace Conjectures.Bsd.RcPortalVerbatim.HXGlobal.HXSysGlobal
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaInitialV2
open W1 W2
open W2.HX (Obs Knobs Sig)
open Conjectures.Bsd.RcPortalVerbatim.HXGlobal

open Conjectures.Bsd.ErXtrClean
variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} {I : NSA.Obj.{0}}

instance instObjLaw : Law C.Obj (plotProd κ.wireSpace (plotProd C.zoneSpace C.zoneSpace)) :=
  ⟨fun X => (Law.code X.wire,Law.code X.num,Law.code X.den)⟩

instance instSubLaw {X : C.Obj} : Law X.Sub C.zoneSpace := ⟨fun U => Law.code U.zone⟩

theorem legal_obj_iff {X : I → C.Obj} :
    Legal X ↔ LegalFam (fun i => (X i).wire) ∧ LegalFam (fun i => (X i).num) ∧
      LegalFam (fun i => (X i).den) := by
  rw [legal_iff]
  exact ⟨fun h => ⟨fun P r => (h P r).1, fun P r => (h P r).2.1, fun P r => (h P r).2.2⟩,
    fun h P r => ⟨h.1 P r,h.2.1 P r,h.2.2 P r⟩⟩

namespace Obj
variable {X Y : C.Obj}

theorem legal_const (X : C.Obj) : Legal (fun _ : I => X) := by
  rw [legal_obj_iff]
  exact ⟨fun P _ => κ.allWire.legal_all X.wire P,
    fun P _ => (C.zoneAll _).legal_all X.num P, fun P _ => (C.zoneAll _).legal_all X.den P⟩

namespace Sub

instance : Lattice X.Sub where
  sup := Sub.sup
  inf := Sub.inf
  le_sup_left := cut5_le_sup_left
  le_sup_right := cut5_le_sup_right
  sup_le _ _ _ := cut5_sup_le
  inf_le_left := cut5_inf_le_left
  inf_le_right := cut5_inf_le_right
  le_inf _ _ _ := cut5_le_inf

instance : BoundedOrder X.Sub where
  le_top U := cut5_zone_le.mp U.hi
  bot_le U := cut5_zone_le.mp U.lo

end Sub

namespace Hom

def Injective (f : Hom X Y) : Prop :=
  ∀ ⦃s⦄ ⦃x x' : X.El s⦄, f x = f x' → x = x'
def Surjective (f : Hom X Y) : Prop :=
  ∀ ⦃s⦄ (y : Y.El s), ∃ x, f x = y
def Bijective (f : Hom X Y) : Prop := f.Injective ∧ f.Surjective
end Hom

structure Iso (X Y : C.Obj) extends hom : Hom X Y where
  bijective : hom.Bijective

section Product
variable (sm : G.Small I) (F : I → C.Obj)

def piDen : C.Zone (Knobs.pi fun i => (F i).wire) := by
  classical
  exact if LegalFam (fun i => (F i).wire) ∧ LegalFam (fun i => (F i).den) then
    C.piZone sm (fun i => (F i).den) else C.botZone _

def piNum : C.Zone (Knobs.pi fun i => (F i).wire) := by
  classical
  exact if Legal F then C.piZone sm (fun i => (F i).num) else piDen sm F

theorem piDen_eq (l : Legal F) : piDen sm F = C.piZone sm (fun i => (F i).den) := by
  have h := legal_obj_iff.mp l
  exact ite_eq_left ⟨h.1,h.2.2⟩
theorem piNum_eq (l : Legal F) : piNum sm F = C.piZone sm (fun i => (F i).num) :=
  ite_eq_left l

theorem subzone_top {A : κ.Wire} {U V : C.Zone A}
    (le : C.repr ⊤ U ≤ C.repr ⊤ V) : U ≤ V := by
  have eq : C.zoneInf U V = U := by
    apply C.ext
    ext x
    rw [C.repr_zoneInf]
    exact ⟨And.left, fun h => ⟨h,le h⟩⟩
  intro s x hx
  rw [← eq, C.repr_zoneInf] at hx
  exact hx.2

def pi : C.Obj where
  wire := Knobs.pi fun i => (F i).wire
  den := piDen sm F
  num := piNum sm F
  le := by
    classical
    by_cases l : Legal F
    · rw [piNum_eq sm F l,piDen_eq sm F l]
      apply subzone_top
      have h := legal_obj_iff.mp l
      intro x hx
      exact (C.repr_pi (s := ⊤) sm sm h.1 h.2.1 x).mpr
        fun i => (F i).le ⊤ ((C.repr_pi (s := ⊤) sm sm h.1 h.2.2 x).mp hx i)
    · unfold piNum
      rw [ite_eq_right l]

theorem pi_num_mem (l : Legal F) {s : Obs G} (hs : s.q.Small I)
    (x : C.Pin s (Knobs.pi fun i => (F i).wire)) :
    x ∈ C.repr s (pi sm F).num ↔ ∀ i, C.act (Knobs.eval (fun j => (F j).wire) i) x ∈ C.repr s (F i).num := by
  change x ∈ C.repr s (piNum sm F) ↔ _
  rw [piNum_eq sm F l]
  exact C.repr_pi hs sm (legal_obj_iff.mp l).1 (legal_obj_iff.mp l).2.1 x

theorem pi_den_mem (l : Legal F) {s : Obs G} (hs : s.q.Small I)
    (x : C.Pin s (Knobs.pi fun i => (F i).wire)) :
    x ∈ C.repr s (pi sm F).den ↔ ∀ i, C.act (Knobs.eval (fun j => (F j).wire) i) x ∈ C.repr s (F i).den := by
  change x ∈ C.repr s (piDen sm F) ↔ _
  rw [piDen_eq sm F l]
  exact C.repr_pi hs sm (legal_obj_iff.mp l).1 (legal_obj_iff.mp l).2.2 x

theorem tuple_eval (l : Legal F) {s : Obs G} (hs : s.q.Small I)
    {x : ∀ i, C.Pin s (F i).wire} (lx : LegalFam x) (i : I) :
    C.act (Knobs.eval (fun j => (F j).wire) i) (C.tuple hs x) = x i :=
  C.tuple_eval hs (legal_obj_iff.mp l).1 lx i

end Product
end Obj
end Conjectures.Bsd.RcPortalVerbatim.HXGlobal.HXSysGlobal

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open W1 W2
open W2.HX (Obs Knobs Sig)

namespace Conjectures.Bsd.RcPortalVerbatim.HXGlobal.HXSysGlobal.Obj

variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} {X Y : C.Obj} {s : Obs G}

theorem view_exists (x : X.El s) : ∃ p, ∃ hp, X.view p hp = x :=
  QuotientAddGroup.induction_on x fun p => ⟨p.1,p.2,rfl⟩

theorem Sub.view_mem (U : X.Sub) {p : C.Pin s X.wire} (h : p ∈ C.repr s X.num) :
    U.contains (X.view p h) ↔ p ∈ C.repr s U.zone := by
  constructor
  · rintro ⟨q,hq,e⟩
    simpa using (C.repr s U.zone).add_mem (U.lo s (view_eq_iff.mp e)) hq
  · intro hp
    exact ⟨p,hp,rfl⟩

end Conjectures.Bsd.RcPortalVerbatim.HXGlobal.HXSysGlobal.Obj
end

noncomputable section
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open Conjectures.Bsd.ErXtrClean (Solo solo solo_eq solo_small)
open W1 (Scale)
open W2
open W2.HX (Sig Obs Knobs)
namespace Conjectures.Bsd.RcPortalVerbatim.HXGlobal.HXSysGlobal.Obj

variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} {X Y : C.Obj} {s : Obs G}

/-- Wire map preserving the two zones at each observation. -/
structure Descends (X Y : C.Obj) (f : κ.Arr X.wire Y.wire) : Prop where
  num {s : Obs G} (p : C.Pin s X.wire) :
    p ∈ C.repr s X.num → C.act f p ∈ C.repr s Y.num
  den {s : Obs G} (p : C.Pin s X.wire) :
    p ∈ C.repr s X.den → C.act f p ∈ C.repr s Y.den

namespace Descends
variable {f : κ.Arr X.wire Y.wire} (h : Descends X Y f)

def linear (h : Descends X Y f) (s : Obs G) : X.El s →+ Y.El s :=
  QuotientAddGroup.lift _
    { toFun := fun p => Y.view (C.act f p.1) (h.num _ p.2)
      map_zero' := by
        change Y.view (C.act f 0) _ = 0
        rw [view_eq_zero_iff, C.act_zero]
        exact (C.repr s Y.den).zero_mem
      map_add' := fun a b => by
        change Y.view (C.act f (a.1 + b.1)) _ =
          Y.view (C.act f a.1 + C.act f b.1) _
        rw [view_eq_iff,C.act_add,sub_self]
        exact (C.repr s Y.den).zero_mem }
    (fun p hp => by
      change Y.view (C.act f p.1) _ = 0
      exact view_eq_zero_iff.mpr (h.den _ hp))

def equation (X Y : C.Obj) (f : κ.Arr X.wire Y.wire) :
    κ.Arr (Knobs.prod X.wire Y.wire) Y.wire :=
  Knobs.Arr.comp f (Knobs.fst X.wire Y.wire) - Knobs.snd X.wire Y.wire

theorem eqn (f : κ.Arr X.wire Y.wire) (p : C.Pin s (X.prod Y).wire) :
    C.act (equation X Y f) p =
      C.act f (C.act (Knobs.fst X.wire Y.wire) p) - C.act (Knobs.snd X.wire Y.wire) p := by
  rw [equation,C.act_sub_map,C.act_comp]

def graph (X Y : C.Obj) (f : κ.Arr X.wire Y.wire) : (X.prod Y).Sub where
  zone := C.zoneSup (C.cutZone (X.prod Y).num (equation X Y f)) (X.prod Y).den
  lo := C.le_zoneSup_right _ _
  hi := C.zoneSup_le (fun _ z hz => ((C.repr_cut _ _ z).mp hz).1) (X.prod Y).le

def hom (h : Descends X Y f) : Hom X Y where
  fn := h.linear _
  graph := graph X Y f
  mem_graph := fun {s} z => QuotientAddGroup.induction_on z fun p => by
    have hp := (C.repr_prod X.num Y.num p.1).mp p.2
    change (graph X Y f).contains ((X.prod Y).view p.1 p.2) ↔
      Y.view (C.act f (C.act (Knobs.fst X.wire Y.wire) p.1)) _ =
      Y.view (C.act (Knobs.snd X.wire Y.wire) p.1) _
    rw [Sub.view_mem,view_eq_iff,← eqn (X := X) (Y := Y)]
    constructor
    · intro hp'
      obtain ⟨u, hu, v, hv, e⟩ := (C.repr_zoneSup _ _ s p.1).mp hp'
      have hu0 := ((C.repr_cut _ _ u).mp hu).2
      have hv' := (C.repr_prod X.den Y.den v).mp hv
      rw [← e, C.act_add, hu0, zero_add, eqn]
      exact (C.repr s Y.den).sub_mem (h.den _ hv'.1) hv'.2
    · intro t
      let x := C.act (Knobs.fst X.wire Y.wire) p.1
      let u := C.pairPin x (C.act f x)
      refine (C.repr_zoneSup _ _ s p.1).mpr ⟨u, ?_, p.1-u, ?_, add_sub_cancel _ _⟩
      · rw [C.repr_cut,C.repr_prod,eqn,C.fst_pairPin,C.snd_pairPin,sub_self]
        exact ⟨⟨hp.1,h.num _ hp.1⟩,rfl⟩
      · rw [C.repr_prod,C.act_sub,C.act_sub,C.fst_pairPin,C.snd_pairPin]
        rw [eqn] at t
        exact ⟨by rw [show C.act (Knobs.fst X.wire Y.wire) p.1 = x from rfl,sub_self]
                  exact (C.repr s X.den).zero_mem,
          by simpa only [x,neg_sub] using (C.repr s Y.den).neg_mem t⟩

theorem hom_view (p : C.Pin s X.wire) (hp : p ∈ C.repr s X.num) :
    h.hom (X.view p hp) = Y.view (C.act f p) (h.num _ hp) := rfl

end Descends

variable (X : C.Obj)
abbrev singletonPower := pi (solo_small G) (fun _ : Solo => X)

def soloEval : κ.Arr X.singletonPower.wire X.wire :=
  Knobs.eval (fun _ : Solo => X.wire) solo

theorem desc_singleton : Descends X.singletonPower X X.soloEval where
  num := fun {s} p hp =>
    (pi_num_mem (solo_small G) (fun _ : Solo => X) (legal_const X) (solo_small s.q) p).mp hp solo
  den := fun {s} p hp =>
    (pi_den_mem (solo_small G) (fun _ : Solo => X) (legal_const X) (solo_small s.q) p).mp hp solo

def powUnit : Iso X.singletonPower X where
  hom := X.desc_singleton.hom
  bijective := by
    constructor
    · intro s p q e
      obtain ⟨x,hx,rfl⟩ := view_exists p
      obtain ⟨y,hy,rfl⟩ := view_exists q
      rw [Descends.hom_view, Descends.hom_view,view_eq_iff,← C.act_sub] at e
      refine view_eq_iff.mpr ((pi_den_mem (solo_small G) (fun _ : Solo => X)
        (legal_const X) (solo_small s.q) _).mpr ?_)
      intro i
      rw [solo_eq i]
      exact e
    · intro s p
      obtain ⟨x,hx,rfl⟩ := view_exists p
      let a : Solo → C.Pin s X.wire := fun _ => x
      have la : LegalFam a := fun P _ => (C.pinAll s X.wire).legal_all x P
      let y := C.tuple (A := fun _ : Solo => X.wire) (solo_small s.q) a
      have hy (i : Solo) : C.act (Knobs.eval (fun _ : Solo => X.wire) i) y = x :=
        tuple_eval (fun _ : Solo => X) (legal_const X) (solo_small s.q) la i
      have mem : y ∈ C.repr s X.singletonPower.num :=
        (pi_num_mem (solo_small G) (fun _ : Solo => X) (legal_const X)
          (solo_small s.q) _).mpr fun i => (hy i).symm ▸ hx
      refine ⟨X.singletonPower.view y mem,?_⟩
      change X.view (C.act X.soloEval y) (X.desc_singleton.num y mem) = X.view x hx
      rw [view_eq_iff,show C.act X.soloEval y = x from hy solo,sub_self]
      exact (C.repr s X.den).zero_mem

end Conjectures.Bsd.RcPortalVerbatim.HXGlobal.HXSysGlobal.Obj

namespace Conjectures.Bsd.R12EngineLift
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Filter GermKit HXSysGlobal.Obj
open W3.XTR (Packet Tape Lane Menu Preserves Pure hpermApply Temp htail accuracy certRadius lanes)
open Conjectures.Bsd.ErXtrClean (Approx approx_const const_eval idEval internalComp internalConst internalId legalMap_of_internal legal_iff ravg ravg_const plotHom)

open Conjectures.Bsd.ErXtrClean.XTR (ledgerD iterCap tempZero align relay indicator sigma oppSet sew spin himage emptySet oneSet Rect LocStep locPrice locTier rowCap ceilR int_neg integer_grain le_ceilR mod_up RepresentativeScripts firstLane)

open Conjectures.Bsd.ErXtrClean.XTR.Player (Ask Dot LegalResidue Performs ProductChart Questions RollSpace Sampling Seating Tok addressOf ask_nonempty ask_test bound_path bound_twice code_questions compile dot_finite dot_mod has_token in_address in_left in_right internal_equal internal_eval internal_le left left_zip maxRad maxRad_fits minus nat_z_nn nat_z_real pathRad pathRad_fits peak plus polish q_bound q_ge_two q_mod real_nat_nn right right_zip sample sample_cloud sampler scaled_points seat short_time signs_ne tracks truth_eq weather zip)

variable {G H : Scale} {κ : Sig G} {μ : Sig H} {C : HXSysGlobal G κ} {E : HXSysGlobal H μ}
variable {O W : C.Obj} {V : E.Obj} {I J K : Obj.{0}}

section
variable {A : κ.Wire}

theorem zone_const (U : C.Zone A) : LegalFam (fun _ : I => U) :=
  fun P _ => (C.zoneAll _).legal_all U P

theorem legal_sub {x : I → O.Sub} : Legal x ↔ LegalFam (fun j => (x j).zone) := legal_iff

end

section

variable {G : Scale} {κ : Sig G} {C : HXSysGlobal G κ} {V : C.Obj}

structure Sector (V : C.Obj) where
  lo : V.Sub
  hi : V.Sub
  le : lo ≤ hi

namespace Sector

lemma sub_zone_le {U W : V.Sub} : U ≤ W ↔ U.zone ≤ W.zone := by
  constructor
  · intro h s p hp
    obtain ⟨q, hq, he⟩ := h (⟨p, hp, rfl⟩ : U.contains (V.view p (U.hi s hp)))
    have hdiff : p - q ∈ C.repr s V.den := HXSysGlobal.Obj.view_eq_iff.mp he
    simpa using (C.repr s W.zone).add_mem (W.lo s hdiff) hq
  · intro h s x ⟨p, hp, hx⟩
    exact ⟨p, h s hp, hx⟩

def obj (s : Sector V) : C.Obj :=
  ⟨V.wire, s.hi.zone, s.lo.zone, sub_zone_le.mp s.le⟩

end Sector
end

namespace XTR.Vertical

theorem sub_bot_dim (X : C.Obj) : (⊥ : X.Sub).dim = 0 :=
  sub_self (C.length X.den)

theorem dim_nonneg (X : C.Obj) : 0 ≤ X.dim := by
  rw [← sub_bot_dim X]
  exact Sub.cut5_dim_mono (U := ⊥) (V := ⊤) (Sector.sub_zone_le.mpr X.le)

theorem unit_large (D : Scale) (unit : O.dim = 1) : ¬ D.Tiny O.dim.val := by
  rw [unit]
  intro h
  have e := ScaleExt.tiny_iff.mp h 0
  change |(1 : Hy ℝ)| < (D.v ^ 0)⁻¹ at e
  simp at e

end XTR.Vertical

def Sector.full (X : C.Obj) : Sector X := ⟨⊥,⊤,bot_le⟩

namespace XTR

def Stack (O W : C.Obj) : Prop :=
  ∃ (I : NSA.Obj.{0}) (_ : ledgerD.Small I) (sm : G.Small I)
    (s : Sector (HXSysGlobal.Obj.pi sm (fun _ : I => O))), Nonempty (Iso s.obj W)

theorem Stack.refl (O : C.Obj) : Stack O O :=
  ⟨Solo,solo_small ledgerD,solo_small G,Sector.full _,⟨O.powUnit⟩⟩

end XTR

section

variable {G H : Scale} {κ : Sig G} {μ : Sig H} {C : HXSysGlobal G κ} {E : HXSysGlobal H μ}
  {V : C.Obj} {W : E.Obj}

structure Grained (f : Hy ℝ → V.Sub) (s : W3.Grain G) : Prop where
  le {t u : Hy ℝ} (h : ∀ x : Hy ℝ, HFinset.mem x s.points → t ≤ x → u ≤ x) : f t ≤ f u
  full {t : Hy ℝ} (h : ∀ x : Hy ℝ, HFinset.mem x s.points → t ≤ x) : f t = ⊤
  empty {t : Hy ℝ} (h : ∀ x : Hy ℝ, HFinset.mem x s.points → x < t) : f t = ⊥

structure Flag (V : C.Obj) where
  cut : Hy ℝ → V.Sub
  legal : Legal (fun t : fixed ℝ => cut t)
  support : ∃ s, Grained cut s

namespace Flag

structure Within (X : Flag V) (a b : Hy ℝ) : Prop where
  low {t : Hy ℝ} (h : t ≤ a) : X.cut t = ⊤
  high {t : Hy ℝ} (h : b < t) : X.cut t = ⊥

abbrev box (X : Flag V) (a : Hy ℝ) := X.Within (-a) a

def zeroCut (V : C.Obj) (t : Hy ℝ) : V.Sub := if t ≤ 0 then ⊤ else ⊥

def IsZero (X : Flag V) := ∀ t, X.cut t = zeroCut V t

theorem ext {X Y : Flag V} (e : ∀ t, X.cut t = Y.cut t) : X = Y := by
  cases X
  cases Y
  congr
  exact funext e

theorem antitone (X : Flag V) : Antitone X.cut := by
  obtain ⟨_,h⟩ := X.support
  exact fun _ _ l => h.le fun _ _ h' => l.trans h'

theorem Within.mono {X : Flag V} {a b c d : Hy ℝ}
    (h : X.Within a b) (l : c ≤ a) (r : b ≤ d) : X.Within c d :=
  ⟨fun e => h.low (e.trans l), fun e => h.high (r.trans_lt e)⟩

/-- Plot presentation of the flag space. Both the grain and the cuts must
    have simultaneous representatives for every internal pair of probes. -/
def LegalField {I J : Obj.{0}} (f : I → J → Flag V) : Prop :=
  ∀ (Q : Probe) (v : Q → I) (l : Q → J),
    IsInternal (A := Q.obj) v → IsInternal (A := Q.obj) l →
    Plot (I := Q) (fun q => fun t : fixed ℝ => (f (v q) (l q)).cut t) ∧
    ∃ s : Q → W3.Grain G, IsInternal (A := Q.obj) (B := HFinset (fixed ℝ))
      (fun q => (s q).points) ∧ ∀ q, Grained (f (v q) (l q)).cut (s q)

end Flag

namespace XTR

def apart (a a' : V.Sub) := (a ⊓ a').dim + (V.dim - (a ⊔ a').dim)
def bad (a a' b b' c : V.Sub) :=
  apart a a' + apart b b' + (V.dim - (a' ⊔ (a ⊓ b') ⊔ (a ⊓ b ⊓ c)).dim)

variable {I : Type}

def lit (X : I → Flag V) (a : I × Hy ℝ) := (X a.1).cut a.2
def litLen (X : I → Flag V) (a : I × Hy ℝ) := (lit X a).dim / V.dim
def litBad (X : I → Flag V) (a a' b b' c : I × Hy ℝ) :=
  bad (lit X a) (lit X a') (lit X b) (lit X b') (lit X c) / V.dim

structure FlagTransfer (T : Scale) (L : Hy ℝ) (X : I → Flag V) (Y : I → Flag W) : Prop where
  len (a : I × Hy ℝ) : T.LeMod (litLen Y a).val (L * (litLen X a).val)
  good (a a' b b' c : I × Hy ℝ) :
    T.Tiny (litBad X a a' b b' c).val → T.Tiny (litBad Y a a' b b' c).val

end XTR
end

section
open ScaleExt

namespace Flag

abbrev Cuts (V : E.Obj) := Hy ℝ → V.Sub

def liftCuts (X : Cuts V) (h : V.Sub → H.R) : H.R :=
  ErXtrClean.Mesh.integral (fun t => h (X t) - h (zeroCut V t))

def pairCuts (X Y : Cuts V) : H.R :=
  liftCuts X (fun a => liftCuts Y (fun b => (a ⊓ b).dim))

def distCuts (X Y : Cuts V) : H.R :=
  res H (hsqrt (pairCuts X X + pairCuts Y Y - 2 * pairCuts X Y).val)

def d (X Y : Flag V) : H.R := distCuts X.cut Y.cut

/-- The cut of the shifted first flag joined with the second. -/
def shiftedSup (X Y : Flag V) (a : H.R) : Cuts V :=
  fun t => X.cut (t - a.val) ⊔ Y.cut t

def tail (X Y : Flag V) (a : H.R) : H.R := distCuts (X.shiftedSup Y a) Y.cut

theorem distCuts_self (X : Cuts V) : distCuts X X = 0 := by
  unfold distCuts
  rw [show pairCuts X X + pairCuts X X - 2 * pairCuts X X = 0 by ring]
  have h : hsqrt (0 : Hy ℝ) = 0 := by
    change hyMap Real.sqrt (std 0) = std 0
    rw [hyMap_std,Real.sqrt_zero]
  change res H (hsqrt (0 : Hy ℝ)) = 0
  rw [h]
  exact res_val (0 : H.R)

theorem d_self (X : Flag V) : X.d X = 0 := distCuts_self _

theorem tail_vanish (X Y : Flag V) (a : H.R)
    (h : ∀ t, X.cut (t - a.val) ≤ Y.cut t) : X.tail Y a = 0 := by
  have e : X.shiftedSup Y a = Y.cut := funext fun t => sup_eq_right.mpr (h t)
  rw [tail,e,distCuts_self]

theorem tail_self_nonpos (X : Flag V) (a : H.R) (h : a ≤ 0) : X.tail X a = 0 :=
  tail_vanish X X a fun _ => X.antitone (le_sub_iff_add_le.mpr
    (add_le_of_nonpos_right (show a.val ≤ 0 from h)))

end Flag

end

section
variable {V : C.Obj} {U R : Obj.{0}}

def Flag.LegalFamily (f : I → Flag V) : Prop :=
  ∀ (Q : Probe) (u : Arr Q.obj I),
    Plot (I := Q) (fun q => fun t : fixed ℝ => (f (ieval u q)).cut t) ∧
    ∃ s : Q → W3.Grain G, IsInternal (A := Q.obj) (B := HFinset (fixed ℝ))
      (fun q => (s q).points) ∧ ∀ q, Grained (f (ieval u q)).cut (s q)

namespace Flag

def integral (X : Flag V) :=
  ∀ t : Hy ℝ, X.cut (hintToReal (hyMap (fun r : ℝ => ⌈r⌉) t)) = X.cut t

structure ZOn (X : Flag V) (a b : Hy ℤ) : Prop where
  integral : X.integral
  within : X.Within (hintToReal a) (hintToReal b)

/-- Least upper bound description of addition, from Flags/Cone.cut_add_le. -/
def Adds (X Y Z : Flag V) : Prop :=
  ∀ (t : Hy ℝ) (u : V.Sub), Z.cut t ≤ u ↔
    ∀ x y : Hy ℝ, t ≤ x + y → X.cut x ⊓ Y.cut y ≤ u

theorem Adds.left_zero {X Y Z : Flag V} (h : Adds X Y Z) (z : X.IsZero) : Z = Y := by
  apply Flag.ext
  intro t
  apply le_antisymm
  · refine (h t _).mpr ?_
    intro a b k
    rw [z,zeroCut]
    split
    · rename_i l
      exact inf_le_right.trans (Y.antitone (k.trans (add_le_of_nonpos_left l)))
    · exact inf_le_left.trans bot_le
  · have k := (h t _).mp le_rfl 0 t (by simp)
    rwa [z,zeroCut,ite_eq_left le_rfl,top_inf_eq] at k

def quadGap (X Y Z W : Flag V) :=
  X.d Y^2 + Y.d Z^2 + Z.d W^2 + W.d X^2 - X.d Z^2 - Y.d W^2

def excess (X Y : Flag V) (r : G.R) := X.tail Y (-r)^2 + Y.tail X (-r)^2

end Flag

namespace XTR

def Flat (T : Scale) (m : G.R) (X : HFinset U → I → Flag V) : Prop :=
  ∀ ⦃a b c d⦄, Rect a b c d →
    T.Tiny (ravg (fun i => (X a i).quadGap (X b i) (X c i) (X d i)) / m).val

/-- The zero reference for all three estimates is the empty packet field,
    whose cuts are fixed by the zero condition. -/
structure Located [HFinite U] [HFinite R] (D L T : Scale) (steps : Scale → Hy ℝ → Prop)
    (W : C.Obj) (menu : Menu U) (X : HFinset U → Tape U R → Flag W) : Prop where
  mass : D.Mod W.dim.val
  large : ¬ D.Tiny W.dim.val
  legal_X : Flag.LegalField (I := HFinset U) (J := Tape U R) X
  reads (S : HFinset U) (x y : Tape U R)
      (h : ∀ (r : R) (i : U), HFinset.mem i S →
        ieval (ieval x r) i = ieval (ieval y r) i) : X S x = X S y
  zero (x : Tape U R) : (X (emptySet U) x).IsZero
  gate (S : HFinset U) (g : HPerm (Packet U)) (hg : HFinset.mem g menu) (ok : Pure g S) :
    T.Tiny (ravg (fun x => (X S x).d (X S (hpermApply (align g) x)) ^ 2) / W.dim).val
  perm (S : HFinset U) (p : HPerm U) :
    T.Tiny (ravg (fun x => (X S x).d
      (X (himage p S) (hpermApply (align (sew p)) x)) ^ 2) / W.dim).val
  flat : Flat (U := U) (I := Tape U R) T W.dim X
  signal (i : U) : ¬ L.Tiny (ravg (fun x =>
    (X (oneSet i) x).d (X (emptySet U) x) ^ 2) / W.dim).val
  growth (S : HFinset U) : W1.Grow L.v
    ((ravg (fun x => (X S x).d (X (emptySet U) x) ^ 2) / W.dim).val ^ 2)
    ((hnatToReal (HFinset.card S) + 1)^3)
  tails (S : HFinset U) {A : Scale} {b : Hy ℝ} (step : steps A b)
      (small : A.Mod (hnatToReal (HFinset.card S))) :
    A.Tiny (ravg (fun x =>
      (X S x).excess (X (emptySet U) x) (ScaleExt.res G b)) / W.dim).val

def Produces (O : C.Obj) : Prop :=
  ∀ (U : Obj.{0}) [HFinite U], locTier.Mod (hnatToReal (hcard U)) →
  ∀ m : Menu U, locTier.Mod (hnatToReal (HFinset.card m)) →
  ∃ (W : C.Obj) (R : Obj.{0}) (_ : HFinite R) (X : HFinset U → Tape U R → Flag W),
    Stack O W ∧ hnatToReal (hcard R) ≤ rowCap ∧
    Located ledgerD locPrice locTier LocStep W m X

def Writes (O : C.Obj) : Prop :=
  ∀ (W : C.Obj), Stack O W →
  ∀ (I : Obj.{0}) [Testable I] (n : Hy ℕ) (r : Hy ℤ), n ≤ iterCap → 0 ≤ r →
    G.Mod (hintToReal r) →
  ∀ F : I → Hy ℕ → Flag W, Flag.LegalField (I := I) (J := fixed ℕ) F →
    (∀ i t, (F i t).ZOn (-r) r) →
  ∃ X : I → Hy ℕ → Flag W, Flag.LegalField (I := I) (J := fixed ℕ) X ∧
    (∀ i t, (X i t).ZOn (-(hnatToInt n*r)) (hnatToInt n*r)) ∧
    (∀ i, (X i 0).IsZero) ∧
    ∀ i t, t < n → Flag.Adds (X i t) (F i t) (X i (t+1))

end XTR
end

theorem Flag.legalField_const (X : Flag V) (A B : Obj.{0}) :
    LegalField (I := A) (J := B) (fun _ _ => X) := by
  intro Q _ _ _ _
  obtain ⟨s,h⟩ := X.support
  exact ⟨X.legal Q,fun _ => s,internalConst Q.obj s.points,fun _ => h⟩

theorem Flag.LegalField.restrict {X : I → J → Flag W} (l : Flag.LegalField X)
    {a : K → I} {b : K → J} (ia : IsInternal a) (ib : IsInternal b) :
    Flag.LegalFamily (fun k : K => X (a k) (b k)) :=
  fun Q u => l Q _ _ (legalMap_of_internal ia Q u) (legalMap_of_internal ib Q u)

/-- Recover a jointly legal two-parameter flag field from a legal family
    by addressing it with an internal choice on every pair of probes. -/
theorem Flag.LegalFamily.field {X : I → Flag W} (l : Flag.LegalFamily X)
    (f : J → K → I)
    (hf : ∀ (Q : Probe) (a : Q → J) (b : Q → K), IsInternal (A := Q.obj) a →
      IsInternal (A := Q.obj) b → IsInternal (A := Q.obj) (fun q => f (a q) (b q))) :
    Flag.LegalField (I := J) (J := K) (fun j k => X (f j k)) := by
  intro Q a b ha hb
  obtain ⟨u,e⟩ := hf Q a b ha hb
  have z (q : Q) : f (a q) (b q) = ieval u q := congrFun e q
  simp only [z]
  exact l Q u

namespace XTR
section
open ScaleExt
variable {r : Hy ℤ}

/-- Integer cuts at a common radius require only one internal grid,
    uniformly over the family of flags. -/
theorem decode_integer (nn : 0 ≤ r) (mr : H.Mod (hintToReal r))
    (y : I → Hy ℝ → V.Sub)
    (leg : LegalFam (fun i : I => fun t : fixed ℝ => y i t))
    (anti : ∀ i, Antitone (y i))
    (step : ∀ i t, y i (ceilR t) = y i t)
    (lo : ∀ i t, t ≤ hintToReal (-r) → y i t = ⊤)
    (hi : ∀ i t, hintToReal r < t → y i t = ⊥) :
    ∃ Y : I → Flag V, Flag.LegalFamily Y ∧ (∀ i, (Y i).ZOn (-r) r) ∧
      ∀ i t, (Y i).cut t = y i t := by
  obtain ⟨s,top,bot,inside⟩ := integer_grain nn mr
  have gr (i : I) : Grained (y i) s := by
    constructor
    · intro t u h
      by_cases a : hintToReal r < t
      · rw [hi i t a]
        exact bot_le
      by_cases b : t ≤ -hintToReal r
      · rw [lo i u (by rw [int_neg]; exact h _ bot b)]
        exact le_top
      rw [← step i t]
      exact anti i (h _ (inside t (le_of_not_ge b) (le_of_not_gt a)) (le_ceilR t))
    · intro t h
      exact lo i t (by rw [int_neg]; exact h _ bot)
    · intro t h
      exact hi i t (h _ top)
  have l (i : I) : Legal (fun t : fixed ℝ => y i t) := by
    intro Q
    have p := leg Q (iconst Q.obj i)
    simp only [const_eval] at p
    exact p
  let Y (i : I) : Flag V := ⟨y i,l i,⟨s,gr i⟩⟩
  exact ⟨Y,fun Q u => ⟨leg Q u,fun _ => s,internalConst Q.obj s.points,fun _ => gr _⟩,
    fun i => ⟨step i,fun a => lo i _ a,fun a => hi i _ a⟩,fun _ _ => rfl⟩

end

namespace Reef
open ScaleExt
open Conjectures.Bsd.ErXtrClean.XTR.Reef (Agree Focus Grid Off align_row fin_finite insert locStep_pos low_test one_row project_insert projection_mean res_nonneg tape_finite tape_inhabited vanishing)

variable {U A R : Obj.{0}}

theorem zero_legal (O : C.Obj) : Legal (fun t : fixed ℝ => Flag.zeroCut O t) := by
  apply ErXtrClean.legal_iff.mpr
  intro Q u
  obtain ⟨p,h⟩ := low_test u
  have a : Legal (fun _ : Q.obj => (⊤ : O.Sub)) :=
    legal_sub.mpr (zone_const _)
  have b : Legal (fun _ : Q.obj => (⊥ : O.Sub)) :=
    legal_sub.mpr (zone_const _)
  have atp := ErXtrClean.legal_iff.mp a Q (iid Q.obj)
  have abp := ErXtrClean.legal_iff.mp b Q (iid Q.obj)
  refine Space.patch _ p atp abp ?_ ?_
  · intro i hi
    simp only [Flag.zeroCut,ite_eq_left ((h i).mp hi)]
  · intro i hi
    simp only [Flag.zeroCut,ite_eq_right (mt (h i).mpr hi)]

theorem zero_flag (O : C.Obj) : ∃ z : Flag O, z.IsZero := by
  have e : hintToReal 0 = 0 := by
    change hyMap (fun x : ℤ => (x : ℝ)) (std 0) = std 0
    rw [hyMap_std,Int.cast_zero]
  obtain ⟨s,hs,_⟩ := integer_grain (le_refl (0 : Hy ℤ)) (e.symm ▸ mod_zero G : G.Mod (hintToReal 0))
  rw [e] at hs
  have g : Grained (Flag.zeroCut O) s := by
    constructor
    · intro t u h
      unfold Flag.zeroCut
      split
      · rename_i l
        rw [ite_eq_left (h _ hs l)]
      · exact bot_le
    · intro t h
      exact ite_eq_left (h _ hs)
    · intro t h
      exact ite_eq_right (not_le.mpr (h _ hs))
  exact ⟨⟨_,zero_legal O,s,g⟩,fun _ => rfl⟩

/-- Empty columns support a genuine located field with any hyperfinite row set. -/
theorem empty_located [HFinite U] (e : ¬ Nonempty U) (m : Menu U)
    (dim : O.dim = 1) [HFinite R] :
    ∃ X : HFinset U → Tape U R → Flag O, Located ledgerD locPrice locTier LocStep O m X := by
  let _ := tape_finite U R
  let _ := tape_inhabited U R
  obtain ⟨z,hz⟩ := zero_flag O
  refine ⟨fun _ _ => z,?_,Vertical.unit_large ledgerD dim,
    Flag.legalField_const z _ _,fun _ _ _ _ => rfl,fun _ => hz,?_,?_,?_,?_,?_,?_⟩
  · rw [dim]; exact mod_one _
  · intro _ _ _ _
    exact vanishing _ _ fun _ => by rw [Flag.d_self]; norm_num
  · intro _ _
    exact vanishing _ _ fun _ => by rw [Flag.d_self]; norm_num
  · intro _ _ _ _ _
    exact vanishing _ _ fun _ => by unfold Flag.quadGap; rw [Flag.d_self]; norm_num
  · exact fun i => (e ⟨i⟩).elim
  · intro S
    rw [Flag.d_self,zero_pow (by decide : 2 ≠ 0),ravg_const,zero_div]
    refine ⟨0,?_⟩
    change |(0 : Hy ℝ)^2| ≤ _
    rw [zero_pow (by decide : 2 ≠ 0),abs_zero,pow_zero,one_mul]
    exact abs_nonneg _
  · intro _ A b step _
    have l : -(res G b) ≤ 0 := neg_nonpos.mpr (res_nonneg (locStep_pos step))
    exact vanishing _ _ fun _ => by unfold Flag.excess; rw [Flag.tail_self_nonpos _ _ l]; norm_num

/-- Remove only the empty domain from the remaining construction.
    No menu or cardinal restrictions are added on inhabited domains. -/
theorem produces_inhabited (dim : O.dim = 1) :
    Produces O ↔
    ∀ (U : Obj.{0}) [HFinite U] [Nonempty U], locTier.Mod (hnatToReal (hcard U)) →
    ∀ m : Menu U, locTier.Mod (hnatToReal (HFinset.card m)) →
    ∃ (W : C.Obj) (R : Obj.{0}) (_ : HFinite R) (X : HFinset U → Tape U R → Flag W),
      Stack O W ∧ hnatToReal (hcard R) ≤ rowCap ∧
      Located ledgerD locPrice locTier LocStep W m X := by
  constructor
  · exact fun h U _ _ => h U
  intro h U hu small m fee
  by_cases e : Nonempty U
  · exact h U small m fee
  let _ := fin_finite 1
  obtain ⟨X,hX⟩ := empty_located (R := HFin 1) e m dim
  exact ⟨O,HFin 1,inferInstance,X,Stack.refl _,one_row,hX⟩

def Reads (X : HFinset U → Tape U R → Flag W) : Prop :=
  ∀ (S : HFinset U) (x y : Tape U R),
    (∀ (r : R) (i : U), HFinset.mem i S →
      ieval (ieval x r) i = ieval (ieval y r) i) → X S x = X S y

def Gate (T : Scale) (X : HFinset U → Tape U R → Flag W)
    (s : HFinset U) (p : HPerm (Packet U)) : Prop :=
  T.Tiny (ravg (fun x => (X s x).d (X s (hpermApply (align p) x)) ^ 2) / W.dim).val

theorem gate_of_focus [HFinite U] [HFinite R] {T : Scale}
    {X : HFinset U → Tape U R → Flag W} (rd : Reads X)
    {s : HFinset U} {p : HPerm (Packet U)} (pure : Pure p s)
    (active : Focus p s → Gate T X s p) : Gate T X s p := by
  rcases pure with ⟨pr,fix|move⟩
  · let _ := tape_finite U R
    let _ := tape_inhabited U R
    apply vanishing
    intro x
    have eq : X s (hpermApply (align p) x) = X s x := by
      apply rd
      intro r i hi
      rw [align_row]
      exact fix _ i hi
    rw [eq,Flag.d_self]
    norm_num
  · exact active ⟨pr,move⟩

namespace Grid

variable (w : Grid U A R K) (X : HFinset A → Tape A R → Flag W)

def drag (s : HFinset U) (x : Tape U R) := X (ieval w.block s) (ieval (insert w.chart) x)

theorem legal_drag (l : Flag.LegalField X) : Flag.LegalField (Grid.drag w X) := by
  intro Q a b ia ib
  exact l Q _ _ (internalComp (show IsInternal (ieval w.block) from ⟨_,rfl⟩) ia)
    (internalComp (show IsInternal (ieval (insert w.chart)) from ⟨_,rfl⟩) ib)

theorem drag_reads (rd : Reads X) : Reads (Grid.drag w X) := by
  intro a x y h
  apply rd
  apply w.read
  rw [project_insert,project_insert]
  exact h

theorem drag_apply (rd : Reads X) (a : HFinset U) (x : Tape A R) :
    Grid.drag w X a (ieval w.chart.projection x) = X (ieval w.block a) x := by
  apply rd
  apply w.read
  rw [project_insert]
  exact fun _ _ _ => rfl

variable [HFinite U] [HFinite R]

theorem drag_mean (rd : Reads X) (f : (HFinset U → Flag W) → G.R) :
    ravg (I := Tape U R) (fun x => f (fun a => Grid.drag w X a x)) =
      ravg (I := Tape A R) (fun x => f (fun a => X (ieval w.block a) x)) := by
  let _ := tape_finite U R
  let _ := tape_inhabited U R
  rw [← projection_mean w.chart (fun x => f (fun a => Grid.drag w X a x))]
  simp only [Grid.drag_apply w X rd]

theorem drag_move (rd : Reads X) (a b : HFinset U)
    {g : HPerm (Packet U)} {p : HPerm (Packet A)} (e : w.Intertwines g p) :
    ravg (fun x => (Grid.drag w X a x).d (Grid.drag w X b (hpermApply (align g) x)) ^ 2) =
    ravg (fun x => (X (ieval w.block a) x).d
      (X (ieval w.block b) (hpermApply (align p) x)) ^ 2) := by
  let _ := tape_finite U R
  let _ := tape_inhabited U R
  rw [← projection_mean w.chart (fun x =>
    (Grid.drag w X a x).d (Grid.drag w X b (hpermApply (align g) x)) ^ 2)]
  simp only [e _,Grid.drag_apply w X rd]

end Grid

/-- Estimates after the empty column has been reset. Rectangular estimates
    are required only off the pivot set. The remaining measurements use
    the full board before restricting to a copy of the requested columns. -/
structure ResetBoard (X : HFinset A → Tape A R → Flag W) (f : Menu A)
    (s : HFinset A) : Prop where
  mass : ledgerD.Mod W.dim.val
  large : ¬ ledgerD.Tiny W.dim.val
  legal : Flag.LegalField X
  reads : Reads X
  zero (x) : (X (emptySet A) x).IsZero
  gate (a g) : HFinset.mem g f → Focus g a → Gate locTier X a g
  perm (a : HFinset A) (p : HPerm A) :
    locTier.Tiny (ravg (fun x => (X a x).d
      (X (himage p a) (hpermApply (align (sew p)) x)) ^ 2) / W.dim).val
  smooth (a b c d : HFinset A) : Rect a b c d → Off s a → Off s b → Off s c → Off s d →
    locTier.Tiny (ravg (fun x => (X a x).quadGap (X b x) (X c x) (X d x)) / W.dim).val
  active (i : A) : ¬ locPrice.Tiny (ravg (fun x =>
    (X (oneSet i) x).d (X (emptySet A) x) ^ 2) / W.dim).val
  growth (a : HFinset A) : W1.Grow locPrice.v
    ((ravg (fun x => (X a x).d (X (emptySet A) x) ^ 2) / W.dim).val ^ 2)
    ((hnatToReal (HFinset.card a) + 1)^3)
  tail (a : HFinset A) {T : Scale} {b : Hy ℝ} (step : LocStep T b)
      (small : T.Mod (hnatToReal (HFinset.card a))) :
    T.Tiny (ravg (fun x =>
      (X a x).excess (X (emptySet A) x) (ScaleExt.res G b)) / W.dim).val

set_option maxHeartbeats 1500000 in
theorem ResetBoard.locate [HFinite U] [HFinite R] {l : Menu U} {f : Menu A}
    {s : HFinset A} {X : HFinset A → Tape A R → Flag W} (h : ResetBoard X f s)
    (w : Grid U A R K) (route : w.Routes l f s) :
    Located ledgerD locPrice locTier LocStep W l (Grid.drag w X) := by
  have dist (a : HFinset U) :
      ravg (fun x => (Grid.drag w X a x).d (Grid.drag w X (emptySet U) x)^2) =
      ravg (fun x => (X (ieval w.block a) x).d (X (emptySet A) x)^2) := by
    simpa only [w.empty] using Grid.drag_mean w X h.reads
      (fun F => (F a).d (F (emptySet U))^2)
  refine ⟨h.mass,h.large,Grid.legal_drag w X h.legal,Grid.drag_reads w X h.reads,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    unfold Grid.drag
    rw [w.empty]
    exact h.zero _
  · intro a g hg pure
    apply gate_of_focus (Grid.drag_reads w X h.reads) pure
    intro focus
    obtain ⟨p,mem,ok,e⟩ := route.push a g hg focus
    unfold Gate
    rw [Grid.drag_move w X h.reads a a e]
    exact h.gate _ _ mem ok
  · intro a p
    obtain ⟨q,eq,e⟩ := route.rename a p
    rw [Grid.drag_move w X h.reads a (himage p a) e,eq]
    exact h.perm _ _
  · intro a b c d r
    have eq := Grid.drag_mean w X h.reads (fun F => (F a).quadGap (F b) (F c) (F d))
    dsimp only at eq
    rw [eq]
    exact h.smooth _ _ _ _ (w.rect r) (route.off _) (route.off _) (route.off _) (route.off _)
  · intro i
    rw [dist,w.single]
    exact h.active _
  · intro a
    rw [dist,← w.card a]
    exact h.growth _
  · intro a T b step small
    have eq := Grid.drag_mean w X h.reads
      (fun F => (F a).excess (F (emptySet U)) (ScaleExt.res G b))
    simp only [w.empty] at eq
    rw [eq]
    exact h.tail _ step (by rw [w.card]; exact small)

/-- Eliminate the terminal selection and restriction steps, retaining the
    actual sampled tape, row bound, stack and routing data. -/
def Routed (O : C.Obj) : Prop :=
  ∀ (U : Obj.{0}) [HFinite U] [Nonempty U], locTier.Mod (hnatToReal (hcard U)) →
  ∀ m : Menu U, locTier.Mod (hnatToReal (HFinset.card m)) →
    ∃ (W : C.Obj) (A R K : Obj.{0}) (_ : HFinite R)
      (X : HFinset A → Tape A R → Flag W) (f : Menu A) (s : HFinset A) (w : Grid U A R K),
      Stack O W ∧ hnatToReal (hcard R) ≤ rowCap ∧ ResetBoard X f s ∧ w.Routes m f s

theorem produces_of_routed (dim : O.dim = 1) (h : Routed O) : Produces O := by
  apply (produces_inhabited dim).mpr
  intro U hu nu small m fee
  obtain ⟨W,A,R,K,r,X,f,s,w,st,b,board,route⟩ := h U small m fee
  exact ⟨W,R,r,Grid.drag w X,st,b,board.locate w route⟩

end Reef

namespace Player
variable {Ω A : Obj.{0}} {r : Hy ℤ}
local instance : HFinite Dot := dot_finite

def tailSq (X Y : Ω → Flag V) (a : H.R) (w : Ω) := (X w).tail (Y w) a ^ 2
def moveSq (p : HPerm Ω) (X Y : Ω → Flag V) (w : Ω) := (X (hpermApply p w)).d (Y w) ^ 2

def Close (T : Scale) (p : HPerm Ω) (X Y : Ω → Flag V) :=
  LegalResidue (moveSq p X Y) ∧ T.Tiny (ravg (moveSq p X Y) / V.dim).val

/-- The final field estimates on the sample space, before pullback to lanes.
    The action, field and precision are fixed uniformly in all queries. -/
structure Estimates (T : Scale) (act : HPerm (Packet I) → HPerm Ω) [HFinite I]
    (menu : Menu I) (ok : V.Sub → Prop) (F : Temp I → Ω → Flag V) : Prop where
  precision : accuracy ≤ T
  legal : Flag.LegalField (I := Temp I) (J := Ω) F
  safe (v : Temp I) (w : Ω) (t : Hy ℝ) : ok ((F v w).cut t)
  zero (w : Ω) : (F (tempZero I) w).IsZero
  box (v : Temp I) (w : Ω) : (F v w).box certRadius
  law {v w : Temp I} {a : Hy ℝ}
      (mv : ∀ i : I, accuracy.Mod (ieval v i)) (mw : ∀ i : I, accuracy.Mod (ieval w i))
      (ma : accuracy.Mod a) :
    LegalResidue (tailSq (F v) (F w) (ScaleExt.res H a)) ∧
    W1.AlmostEq accuracy.v
      (ravg (tailSq (F v) (F w) (ScaleExt.res H a)) / V.dim).val (htail (sigma v w) a ^ 2)
  rotates {v : Temp I} (mv : ∀ i : I, accuracy.Mod (ieval v i)) (g : HPerm I) :
    Close T (act (sew g)) (F (spin g v)) (F v)
  plus (s : HFinset I) (g : HPerm (Packet I)) (m : HFinset.mem g menu) (k : Preserves g s) :
    Close T (act g) (F (indicator s 1)) (F (indicator s 1))
  minus (s : HFinset I) (g : HPerm (Packet I)) (m : HFinset.mem g menu)
      (k : Preserves g (oppSet s)) :
    Close T (act g) (F (indicator s (-1))) (F (indicator s (-1)))

/-- All data submitted to the vertical channel, on the source side. -/
structure Request (O : C.Obj) where
  W : C.Obj
  stack : Stack O W
  large : ¬ ledgerD.Tiny W.dim.val
  A : Obj.{0}
  test : Testable A
  size : hnatToReal (hcard A) ≤ W3.ScaleSeq.Cloud 685000000
  r : Hy ℤ
  nn : 0 ≤ r
  fits : ledgerD.Mod (hintToReal r)
  X : A → Flag W
  leg : Flag.LegalFamily X
  integral (i : A) : (X i).ZOn (-r) r

/-- Conditions on the received flags, excluding the recipient predicate.
    The sample space, product chart and action are fixed before transfer. -/
structure Playback (E : HXSysGlobal H μ) [HFinite I] (m : Menu I) (d : Request O) where
  Ω : Obj.{0}
  finite : HFinite Ω
  test : Testable Ω
  populated : Nonempty Ω
  Z : Obj.{0}
  chart : ProductChart (Lane I lanes) Ω Z
  act : HPerm (Packet I) → HPerm Ω
  equivariant (p : HPerm (Packet I)) (x : Lane I lanes) :
    ieval chart.projection (hpermApply (relay p) x) =
    hpermApply (act p) (ieval chart.projection x)
  estimates (V : E.Obj) (ok : V.Sub → Prop) (Y : d.A → Flag V) :
    0 < V.dim → Flag.LegalFamily Y → (∀ i, (Y i).ZOn (-d.r) d.r) →
    (∀ i t, ok ((Y i).cut t)) →
    (∀ T : Scale, locPrice ≤ T → T ≤ locTier → FlagTransfer T (W1.ScaleSeq.Q 0) d.X Y) →
    ∃ (T : Scale) (F : Temp I → Ω → Flag V), Estimates T act m ok F

/-- A concrete location problem after compiling the input menu.
    Its width, tag positions and address length are fixed before location. -/
structure Prepared (O : C.Obj) (m : Menu I) where
  seats : Seating I
  menu : Menu Dot
  scripts : RepresentativeScripts m menu tracks
  cost : locTier.Mod (hnatToReal (HFinset.card menu))
  W : C.Obj
  R : Obj.{0}
  finite : HFinite R
  X : HFinset Dot → Tape Dot R → Flag W
  stack : Stack O W
  positive : 0 < W.dim
  row : hnatToReal (hcard R) ≤ rowCap
  located : letI := finite
            Located ledgerD locPrice locTier LocStep W menu X

theorem prepare [HFinite I] (prod : Produces O) (small : accuracy.Mod (hnatToReal (hcard I)))
    (m : Menu I) (fee : accuracy.Mod (hlog (hnatToReal (HFinset.card m) + 1))) :
    Nonempty (Prepared O m) := by
  obtain ⟨k⟩ := seat small
  obtain ⟨menu,sc,cost⟩ := compile small m fee
  obtain ⟨W,R,fr,X,st,row,loc⟩ := prod Dot dot_mod menu cost
  have pos : 0 < W.dim := by
    refine lt_of_le_of_ne (Vertical.dim_nonneg W) ?_
    intro e
    apply loc.large
    rw [← e]
    change ledgerD.Tiny 0
    exact ScaleExt.tiny_iff.mpr fun n => by
      rw [abs_zero]
      exact inv_pos.mpr (pow_pos (ScaleExt.v_pos ledgerD) n)
  exact ⟨⟨k,menu,sc,cost,W,R,fr,X,st,pos,row,loc⟩⟩

/-- The remaining part of the nonempty construction, after address
    allocation, compression and seating. -/
def AfterLocation (O : C.Obj) (E : HXSysGlobal H μ) : Prop :=
  ∀ (I : Obj.{0}) [HFinite I] [Nonempty I] (m : Menu I),
    accuracy.Mod (hlog (hnatToReal (HFinset.card m) + 1)) →
    Prepared O m → Writes O → ∃ d : Request O, Nonempty (Playback E m d)

/-- Bundle a single legal family on the located object for simultaneous transfer. -/
def Prepared.request {m : Menu I} (p : Prepared O m)
    (A : Obj.{0}) [f : Testable A]
    (size : hnatToReal (hcard A) ≤ W3.ScaleSeq.Cloud 685000000)
    (r : Hy ℤ) (nn : 0 ≤ r) (fits : ledgerD.Mod (hintToReal r))
    (Y : A → Flag p.W) (leg : Flag.LegalFamily Y)
    (integral : ∀ i, (Y i).ZOn (-r) r) : Request O :=
  letI := p.finite
  ⟨p.W, p.stack, p.located.large, A, f, size, r, nn, fits, Y, leg, integral⟩

theorem patch_le {Q : Probe} {a b : Q → fixed ℝ}
    (ha : IsInternal (A := Q.obj) a) (hb : IsInternal (A := Q.obj) b)
    {x y : Q → W.Sub} (hx : Plot (I := Q) x) (hy : Plot (I := Q) y) :
    Plot (I := Q) (fun i => if (a i : Hy ℝ) ≤ b i then x i else y i) := by
  obtain ⟨u,e⟩ := internal_le ha hb
  exact C.zoneSpace.patch u hx hy
    (fun i h => by simp only [ite_eq_left ((e i).mp h)])
    (fun i h => by simp only [ite_eq_right (mt (e i).mpr h)])

/-- The after-location residual, stated on the located object of a
    prepared problem: one legal integral family of flags on `p.W` with a
    playback for its bundled request. -/
def PlaysPrepared (O : C.Obj) (E : HXSysGlobal H μ) : Prop :=
  ∀ (I : Obj.{0}) [HFinite I] [Nonempty I] (m : Menu I),
    accuracy.Mod (hlog (hnatToReal (HFinset.card m) + 1)) →
    ∀ p : Prepared O m, Writes O →
    ∃ (A : Obj.{0}) (f : Testable A)
      (size : hnatToReal (hcard A) ≤ W3.ScaleSeq.Cloud 685000000)
      (r : Hy ℤ) (nn : 0 ≤ r) (fits : ledgerD.Mod (hintToReal r))
      (Y : A → Flag p.W) (leg : Flag.LegalFamily Y)
      (integral : ∀ i, (Y i).ZOn (-r) r),
      Nonempty (Playback E m (p.request A (f := f) size r nn fits Y leg integral))

theorem afterLocation_of_plays {O : C.Obj} (h : PlaysPrepared O E) :
    AfterLocation O E := by
  intro I _ _ m fee p writes
  obtain ⟨A,f,size,r,nn,fits,Y,leg,integral,play⟩ := h I m fee p writes
  exact ⟨_,play⟩

open ScaleExt
open scoped Classical
open W3.XTR (Bit)

theorem Prepared.sample [HFinite I] {m : Menu I} (p : Prepared O m) :
    HFinite (RollSpace p.R) ∧ Testable (RollSpace p.R) ∧ Nonempty (RollSpace p.R) ∧
      hnatToReal (hcard (RollSpace p.R)) ≤ W3.ScaleSeq.Cloud 685000000 ∧
    ∃ (act : HPerm (Packet I) → HPerm (RollSpace p.R)) (Z : Obj.{0})
      (z : ProductChart (Lane I lanes) (RollSpace p.R) Z),
      Performs p.seats act ∧ (∀ g x, ieval z.projection (hpermApply (relay g) x) =
        hpermApply (act g) (ieval z.projection x)) ∧ Nonempty (Sampling act) := by
  let _ := p.finite
  obtain ⟨f,t,b⟩ := weather p.row
  obtain ⟨act,Z,z,h,eq⟩ := ErXtrClean.XTR.Player.sample p.row p.seats
  let pop : Nonempty (RollSpace p.R) := ⟨ieval z.projection (firstLane I lanes)⟩
  exact ⟨f,t,pop,b,act,Z,z,h,eq,⟨sampler z eq⟩⟩

theorem family_comp {X : I → Flag W} (l : Flag.LegalFamily X)
    {a : J → I} (h : IsInternal a) : Flag.LegalFamily (fun i => X (a i)) := by
  intro Q u
  obtain ⟨v,hv⟩ := legalMap_of_internal h Q u
  have e (q : Q) : a (ieval u q) = ieval v q := congrFun hv q
  simp only [e]
  exact l Q v

theorem widen {s : Hy ℤ} {X : Flag W} (h : X.ZOn (-r) r)
    (le : hintToReal r ≤ hintToReal s) : X.ZOn (-s) s :=
  ⟨h.integral,h.within.mono (by rw [int_neg,int_neg]; exact neg_le_neg le) le⟩

/-- Build a field by an internal case split with a common integer support. -/
theorem choose_flags {D : Type} {B : Obj.{0}}
    (nn : 0 ≤ r) (mr : G.Mod (hintToReal r))
    {X Y : B → Flag W} (lx : Flag.LegalFamily X) (ly : Flag.LegalFamily Y)
    (bx : ∀ i, (X i).ZOn (-r) r) (by' : ∀ i, (Y i).ZOn (-r) r)
    {f : B → fixed D} (hf : IsInternal f) (a : fixed D) :
    Flag.LegalFamily (I := B) (fun i => if f i = a then X i else Y i) := by
  let U := fun i : B => if f i = a then X i else Y i
  have zu (i : B) : (U i).ZOn (-r) r := by
    dsimp only [U]
    split
    · exact bx i
    · exact by' i
  have lu : LegalFam (fun i : B => fun t : fixed ℝ => (U i).cut t) := by
    intro Q v
    have m := ErXtrClean.XTR.Scan.binaryInternal (fun x y : D => x = y) (legalMap_of_internal hf Q v)
      (internalConst Q.obj a)
    obtain ⟨w,hw⟩ := m
    have eq (i : Q) : Truth (ieval w i) ↔ f (ieval v i) = a := by
      rw [← congrFun hw i]
      exact truth_eq _ _
    apply (plotHom (fixed ℝ) C.zoneSpace).patch w (lx Q v).1 (ly Q v).1
    · intro i h
      simp only [U,ite_eq_left ((eq i).mp h)]
    · intro i h
      simp only [U,ite_eq_right (mt (eq i).mpr h)]
  obtain ⟨Z,l,_,k⟩ := decode_integer nn mr (fun i : B => (U i).cut) lu
    (fun i => (U i).antitone) (fun i => (zu i).integral)
    (fun i _ h => (zu i).within.low h) (fun i _ h => (zu i).within.high h)
  have eq : Z = U := funext fun i => Flag.ext (k i)
  rw [eq] at l
  exact l

/-- All pairwise sums from one application of the writing law. -/
theorem write_pairs (coarse : ledgerD ≤ G) (w : Writes O) (st : Stack O W)
    [Testable A] {X Y : A → Flag W}
    (lx : Flag.LegalFamily X) (ly : Flag.LegalFamily Y)
    (bx : ∀ i, (X i).ZOn (-pathRad) pathRad) (by' : ∀ i, (Y i).ZOn (-pathRad) pathRad) :
    ∃ Z : A → Flag W, Flag.LegalFamily Z ∧
      (∀ i, (Z i).ZOn (-maxRad) maxRad) ∧ ∀ i, Flag.Adds (X i) (Y i) (Z i) := by
  let F := fun (i : A) (n : Hy ℕ) => if n = 0 then X i else Y i
  have m := mod_up coarse pathRad_fits
  have l : Flag.LegalField (I := A) (J := fixed ℕ) F := by
    intro Q a b ha hb
    have t := choose_flags (nat_z_nn _) m (family_comp lx ha) (family_comp ly ha)
      (fun i => bx (a i)) (fun i => by' (a i)) hb (show fixed ℕ from 0)
    have y := t Q (iid Q.obj)
    simp only [idEval] at y
    exact y
  have bound (i : A) (n : Hy ℕ) : (F i n).ZOn (-pathRad) pathRad := by
    unfold F
    split
    · exact bx i
    · exact by' i
  obtain ⟨z,h,b,e,d⟩ := w W st A (1+1) pathRad short_time (nat_z_nn _) m F l bound
  refine ⟨fun i => z i (1+1),h.restrict (internalId A)
    (internalConst A (B := fixed ℕ) (1+1)),fun i => widen (b i _) bound_twice,?_⟩
  intro i
  have a : (0 : Hy ℕ) < 1 := by
    change std (0 : ℕ) < std 1
    rw [← germ_const Stage.first (0 : ℕ),← germ_const Stage.first (1 : ℕ)]
    exact (hyPred₂_iff (· < ·)).mpr (Eventually.of_forall fun _ => Nat.zero_lt_one)
  have c : (1 : Hy ℕ) < 1+1 := by
    change std (1 : ℕ) < hyMap₂ (· + ·) (std 1) (std 1)
    rw [hyMap₂_std,← germ_const Stage.first (1 : ℕ),← germ_const Stage.first (1+1 : ℕ)]
    exact (hyPred₂_iff (· < ·)).mpr (Eventually.of_forall fun _ => by decide)
  have first := (d i 0 (a.trans c)).left_zero (e i)
  simp only [F,ite_eq_left rfl,zero_add] at first
  have second := d i 1 c
  rw [first,show F i 1 = Y i from ite_eq_right a.ne'] at second
  exact second

end Player

namespace Lab
open ScaleExt
open Conjectures.Bsd.ErXtrClean.XTR.Lab (change_growth mod_horizon)
variable {T : Scale} {p : G.R} {q : H.R} {L : Hy ℝ}

structure Ladder (W : C.Obj) (p : G.R) (V : E.Obj) (q : H.R) (L : Hy ℝ) where
  aligned : W1.Grow q.val p.val 1 ∧ W1.Grow p.val q.val 1
  budget : 0 ≤ L ∧ W1.Grow p.val L 1
  step : W.Sub → V.Sub → Prop
  top : step ⊤ ⊤
  bot : step ⊥ ⊥
  len {a u} : step a u →
    W1.AlmostLE p.val (u.dim / V.dim).val (L * (a.dim / W.dim).val)
  imp : ∀ {a a' b b' c u u' v v' w}, step a u → step a' u' → step b v → step b' v' →
    step c w → W1.Much p.val (bad a a' b b' c / W.dim).val 1 →
      W1.Much p.val (bad u u' v v' w / V.dim).val 1

theorem horizon_low (X : Flag W) : X.cut (-W1.horizonH) = ⊤ := by
  obtain ⟨s,h⟩ := X.support
  exact h.full fun x hx => (abs_le.mp (mod_horizon (s.mod hx)).le).1

theorem horizon_high (X : Flag W) : X.cut W1.horizonH = ⊥ := by
  obtain ⟨s,h⟩ := X.support
  exact h.empty fun x hx => (le_abs_self x).trans_lt (mod_horizon (s.mod hx))

theorem Ladder.of_transfer {A : Type} {X : A → Flag W} {Y : A → Flag V}
    (a : W1.Grow T.v p.val 1 ∧ W1.Grow p.val T.v 1)
    (b : W1.Grow T.v q.val 1 ∧ W1.Grow q.val T.v 1)
    (m : 0 ≤ L ∧ T.Mod L) (h : FlagTransfer T L X Y) [Nonempty A] :
    ∃ k : Ladder W p V q L, ∀ i t, k.step ((X i).cut t) ((Y i).cut t) := by
  obtain ⟨i⟩ := ‹Nonempty A›
  refine ⟨⟨⟨change_growth b.2 a.1,change_growth a.2 b.1⟩,
    ⟨m.1,change_growth a.2 m.2⟩,fun x y => ∃ j, lit X j = x ∧ lit Y j = y,?_,?_,?_,?_⟩,
    fun j t => ⟨(j,t),rfl,rfl⟩⟩
  · exact ⟨(i,-W1.horizonH),horizon_low _,horizon_low _⟩
  · exact ⟨(i,W1.horizonH),horizon_high _,horizon_high _⟩
  · rintro _ _ ⟨j,rfl,rfl⟩ bad
    exact h.len j (change_growth a.1 bad)
  · rintro _ _ _ _ _ _ _ _ _ _ ⟨d,rfl,rfl⟩ ⟨e,rfl,rfl⟩ ⟨f,rfl,rfl⟩ ⟨g,rfl,rfl⟩
      ⟨r,rfl,rfl⟩ s bad
    exact h.good d e f g r (fun x => s (change_growth a.2 x)) (change_growth a.1 bad)

end Lab
namespace Player
open ScaleExt Lab
open Conjectures.Bsd.ErXtrClean.XTR.Lab (qscale_order res_growth scale_moderate)
open W3.XTR (Bit)
open scoped Classical
variable {Ω R : Obj.{0}} {r : Hy ℤ}

theorem ladder_at_polish {A : Type} [Nonempty A] {X : A → Flag W} {Y : A → Flag V}
    (l : ledgerD ≤ G) (u : G ≤ H)
    (h : ∀ T : Scale, locPrice ≤ T → T ≤ locTier → FlagTransfer T (W1.ScaleSeq.Q 0) X Y) :
    ∃ k : Ladder W (peak G) V (peak H) (W1.ScaleSeq.Q 0),
      ∀ i t, k.step ((X i).cut t) ((Y i).cut t) := by
  have g : polish ≤ G := mod_up l (qscale_order (i := 509000000) (j := 510000000)
    (hi := by decide) (hj := by decide) (by decide))
  have e : polish ≤ H := mod_up u g
  exact Ladder.of_transfer (res_growth g) (res_growth e)
    ⟨le_trans (by norm_num) (q_ge_two 0),q_mod (by decide)⟩
    (h polish (qscale_order (by decide)) (qscale_order (by decide)))

set_option maxHeartbeats 2500000 in
/-- Issue direct questions and all two-token sums at once. -/
theorem write_questions (l : ledgerD ≤ G) (w : Writes O) (st : Stack O W)
    [Testable Ω] {X : Tok → Ω → Flag W} (lx : Flag.LegalField X)
    (bx : ∀ t i, (X t i).ZOn (-pathRad) pathRad) :
    ∃ F : Ask Ω → Flag W, Flag.LegalFamily F ∧ (∀ i, (F i).ZOn (-maxRad) maxRad) ∧
      (∀ t u i, F (addressOf plus t u i) = X t i) ∧
      (∀ t u i, Flag.Adds (X t i) (X u i) (F (addressOf minus t u i))) := by
  let _ : Testable (Ask Ω) := ask_test
  let a := fun i : Ask Ω => left (right (left i))
  let b := fun i : Ask Ω => right (right (left i))
  let s := fun i : Ask Ω => left (left i)
  have ia : IsInternal a := internalComp in_left (internalComp in_right in_left)
  have ib : IsInternal b := internalComp in_right (internalComp in_right in_left)
  have is : IsInternal s := internalComp in_left in_left
  have h1 := lx.restrict ia (in_right (I := Questions) (J := Ω))
  have h2 := lx.restrict ib (in_right (I := Questions) (J := Ω))
  obtain ⟨Z,hz,bz,e⟩ := write_pairs l w st h1 h2
    (fun i => bx _ _) (fun i => bx _ _)
  have b1 (i : Ask Ω) := widen (bx (a i) (right i)) bound_path
  refine ⟨_,choose_flags (nat_z_nn _) (mod_up l maxRad_fits) h1 hz b1 bz is plus,?_,?_,?_⟩
  · intro i
    split
    · exact b1 _
    · exact bz _
  · intro t u i
    simp only [s,a,addressOf,left_zip,right_zip,ite_true]
  · intro t u i
    have y := e (addressOf minus t u i)
    simp only [s,a,b,addressOf,left_zip,right_zip,ite_eq_right signs_ne] at y ⊢
    exact y

/-- A single slice of the returned array is a joint legal field of tokens. -/
theorem read_questions {Y : Ask Ω → Flag V} (ly : Flag.LegalFamily Y) :
    Flag.LegalField (I := Tok) (J := Ω)
      (fun t i => Y (addressOf plus t t i)) := by
  apply ly.field (fun t i => addressOf plus t t i)
  intro Q a b ha hb
  exact in_address (internalConst Q.obj plus) ha ha hb

theorem read_sums {Y : Ask Ω → Flag V} (ly : Flag.LegalFamily Y) :
    Flag.LegalField (I := ProdObj Tok Tok) (J := Ω)
      (fun t i => Y (addressOf minus (left t) (right t) i)) := by
  apply ly.field (fun t i => addressOf minus (left t) (right t) i)
  intro Q a b ha hb
  exact in_address (internalConst Q.obj minus) (internalComp in_left ha)
    (internalComp in_right ha) hb

/-- The same ladder relates direct tokens and all sum witnesses, even at
    different levels, indices and sample points. -/
theorem receive_questions [Nonempty Ω] (l : ledgerD ≤ G) (h : G ≤ H)
    {X : Tok → Ω → Flag W} {F : Ask Ω → Flag W}
    (direct : ∀ t u i, F (addressOf plus t u i) = X t i)
    (sums : ∀ t u i, Flag.Adds (X t i) (X u i) (F (addressOf minus t u i)))
    {Y : Ask Ω → Flag V}
    (tr : ∀ T : Scale, locPrice ≤ T → T ≤ locTier →
      FlagTransfer T (W1.ScaleSeq.Q 0) F Y) :
    ∃ k : Ladder W (peak G) V (peak H) (W1.ScaleSeq.Q 0),
      (∀ t i a, k.step ((X t i).cut a) ((Y (addressOf plus t t i)).cut a)) ∧
      (∀ t u i, ∃ S : Flag W, Flag.Adds (X t i) (X u i) S ∧
        ∀ a, k.step (S.cut a) ((Y (addressOf minus t u i)).cut a)) := by
  let _ : Nonempty (Ask Ω) := ask_nonempty (Classical.choice has_token)
  obtain ⟨k,e⟩ := ladder_at_polish l h tr
  refine ⟨k,?_,fun t u i => ⟨_,sums t u i,e _⟩⟩
  intro t i a
  have z := e (addressOf plus t t i) a
  rw [direct] at z
  exact z

theorem output_range {Y : Flag V} (z : Y.ZOn (-maxRad) maxRad) :
    Y.box certRadius := by
  have e : hintToReal maxRad ≤ certRadius := by
    rw [maxRad,nat_z_real]
    exact (le_abs_self _).trans (q_bound (i := 507400001) (j := 508000000)
      (hi := by decide) (by decide) (q_mod (i := 507400000) (by decide)))
  exact z.within.mono (by rw [int_neg]; exact neg_le_neg e) e

theorem scaled_support {c : Hy ℝ} (p : 0 < c) (m : H.Mod c)
    (mr : H.Mod (hintToReal maxRad)) (V : E.Obj) :
    ∃ d : W3.Grain H, Grained (Flag.zeroCut V) d ∧
    ∀ Y : Flag V, Y.ZOn (-maxRad) maxRad → Grained (fun t => Y.cut (t/c)) d := by
  obtain ⟨s,high,low,covers⟩ := integer_grain (nat_z_nn _) mr
  obtain ⟨d,inside⟩ := scaled_points s p m
  have z : HFinset.mem (0 : Hy ℝ) d.points := by
    have b : 0 ≤ hintToReal maxRad := by rw [maxRad,nat_z_real]; exact real_nat_nn _
    have ez : ceilR 0 = 0 := by
      change hyMap (fun i : ℤ => (i : ℝ)) (hyMap (fun y : ℝ => ⌈y⌉) (std 0)) = std 0
      rw [hyMap_std,hyMap_std,Int.ceil_zero,Int.cast_zero]
    have h := inside _ (covers _ (neg_nonpos.mpr b) b)
    rwa [ez,zero_mul] at h
  refine ⟨d,⟨?_,?_,?_⟩,?_⟩
  · intro t u h
    unfold Flag.zeroCut
    split
    · rename_i e
      rw [ite_eq_left (h _ z e)]
    · exact bot_le
  · intro t h
    exact ite_eq_left (h _ z)
  · intro t h
    exact ite_eq_right (not_le.mpr (h _ z))
  · intro Y b
    constructor
    · intro t u h
      by_cases a : hintToReal maxRad < t/c
      · rw [b.within.high a]
        exact bot_le
      by_cases k : t/c ≤ -hintToReal maxRad
      · rw [b.within.low (show u/c ≤ hintToReal (-maxRad) by
          rw [int_neg]
          exact (div_le_iff₀ p).mpr (h _ (inside _ low) ((div_le_iff₀ p).mp k)))]
        exact le_top
      have v := inside _ (covers _ (le_of_not_ge k) (le_of_not_gt a))
      have d' := h _ v ((div_le_iff₀ p).mp (le_ceilR _))
      have e : Y.cut (ceilR (t/c)) = Y.cut (t/c) := b.integral _
      rw [← e]
      exact Y.antitone ((div_le_iff₀ p).mpr d')
    · intro t h
      exact b.within.low (by rw [int_neg]; exact (div_le_iff₀ p).mpr (h _ (inside _ low)))
    · intro t h
      exact b.within.high ((lt_div_iff₀ p).mpr (h _ (inside _ high)))

def fieldCut (Y : Tok → Ω → Flag V) (a : Arr (Temp I) Tok)
    (c : Hy ℝ) (v : Temp I) (w : Ω) (t : Hy ℝ) : V.Sub :=
  if v = tempZero I then Flag.zeroCut V t else (Y (ieval a v) w).cut (t/c)

theorem plotted_field {Y : Tok → Ω → Flag V} (ly : Flag.LegalField Y)
    (a : Arr (Temp I) Tok) (c : Hy ℝ) (Q : Probe) (u : Q → Temp I) (w : Q → Ω)
    (hu : IsInternal (A := Q.obj) u) (hw : IsInternal (A := Q.obj) w) :
    Plot (I := Q) (fun i => fun t : fixed ℝ => fieldCut Y a c (u i) (w i) t) := by
  intro P v t ht
  have dt := ErXtrClean.XTR.Scan.binaryInternal (fun x y : ℝ => x/y) ht
    (internalConst P.obj (B := fixed ℝ) c)
  have h := (ly Q _ w (internalComp (internal_eval a) hu) hw).1 P v _ dt
  have top : Plot (I := P) (fun _ => (⊤ : V.Sub)) :=
    (E.zoneAll _).legal_all (⊤ : V.Sub).zone P
  have bot : Plot (I := P) (fun _ => (⊥ : V.Sub)) :=
    (E.zoneAll _).legal_all (⊥ : V.Sub).zone P
  have z := patch_le ht (internalConst P.obj (B := fixed ℝ) 0) top bot
  obtain ⟨b,hb⟩ := internal_equal (Q := P) (internalComp hu (internal_eval v)) (tempZero I)
  apply E.zoneSpace.patch b z h
  · intro i k
    simp only [fieldCut,ite_eq_left ((hb i).mp k),Flag.zeroCut]
    rfl
  · intro i k
    simp only [fieldCut,ite_eq_right (mt (hb i).mpr k)]
    rfl

theorem build_field {Y : Tok → Ω → Flag V} (ly : Flag.LegalField Y)
    (by' : ∀ t i, (Y t i).ZOn (-maxRad) maxRad)
    {ok : V.Sub → Prop} (safe : ∀ t i x, ok ((Y t i).cut x))
    (l : ledgerD ≤ H) (a : Arr (Temp I) Tok) {c : Hy ℝ} (p : 0 < c) (u : c ≤ 1) :
    ∃ F : Temp I → Ω → Flag V, Flag.LegalField F ∧
      (∀ v w t, (F v w).cut t = fieldCut Y a c v w t) ∧
      (∀ v w t, ok ((F v w).cut t)) ∧
      (∀ w, (F (tempZero I) w).IsZero) ∧
      (∀ v w, (F v w).box certRadius) := by
  have mc : H.Mod c := mod_iff.mpr ⟨0,by rw [pow_zero,abs_of_pos p]; exact u⟩
  obtain ⟨d,z,gr⟩ := scaled_support p mc (mod_up l maxRad_fits) V
  have h (v : Temp I) (w : Ω) : Grained (fieldCut Y a c v w) d := by
    by_cases e : v = tempZero I
    · unfold fieldCut
      simp only [ite_eq_left e]
      exact z
    · unfold fieldCut
      simp only [ite_eq_right e]
      exact gr _ (by' _ _)
  have pl (v : Temp I) (w : Ω) : Legal (fun t : fixed ℝ => fieldCut Y a c v w t) :=
    fun Q => plotted_field ly a c Q _ _ (internalConst Q.obj v) (internalConst Q.obj w)
  let F := fun (v : Temp I) (w : Ω) => (⟨fieldCut Y a c v w,pl v w,⟨d,h v w⟩⟩ : Flag V)
  have leg : Flag.LegalField F := fun Q x y hx hy =>
    ⟨plotted_field ly a c Q x y hx hy,fun _ => d,internalConst Q.obj d.points,fun i => h _ _⟩
  refine ⟨F,leg,fun _ _ _ => rfl,?_,?_,?_⟩
  · intro v w t
    change ok (fieldCut Y a c v w t)
    unfold fieldCut
    split
    · unfold Flag.zeroCut
      split
      · rw [← horizon_low (Y (ieval a v) w)]
        exact safe ..
      · rw [← horizon_high (Y (ieval a v) w)]
        exact safe ..
    · exact safe ..
  · intro w t
    change fieldCut Y a c (tempZero I) w t = _
    simp only [fieldCut,ite_true]
  · intro v w
    have nn : 0 ≤ certRadius := le_trans (by norm_num) (q_ge_two 508000000)
    have b := output_range (by' (ieval a v) w)
    have k := mul_le_of_le_one_right nn u
    constructor
    · intro t ht
      change fieldCut Y a c v w t = _
      unfold fieldCut
      split
      · exact ite_eq_left (ht.trans (neg_nonpos.mpr nn))
      · exact b.low ((div_le_iff₀ p).mpr (by rw [neg_mul]; exact ht.trans (neg_le_neg k)))
    · intro t ht
      change fieldCut Y a c v w t = _
      unfold fieldCut
      split
      · exact ite_eq_right (not_le.mpr (nn.trans_lt ht))
      · exact b.high ((lt_div_iff₀ p).mpr (k.trans_lt ht))

/-- The statistical obligations on a concrete cut formula. There is no
    free field, recipient predicate, vertical request or sampling choice. -/
def cutTail (D : Temp I → Ω → Flag.Cuts V) (v w : Temp I) (a : Hy ℝ) (i : Ω) : H.R :=
  Flag.distCuts (fun t => D v i (t - (res H a).val) ⊔ D w i t) (D w i) ^ 2

def cutMove (D : Temp I → Ω → Flag.Cuts V) (p : HPerm Ω) (v w : Temp I) (i : Ω) : H.R :=
  Flag.distCuts (D v (hpermApply p i)) (D w i) ^ 2

def aligned (D : Temp I → Ω → Flag.Cuts V) (p : HPerm Ω) (v w : Temp I) : Prop :=
  LegalResidue (cutMove D p v w) ∧ accuracy.Tiny (ravg (cutMove D p v w) / V.dim).val

def FieldStatistics [HFinite I] (act : HPerm (Packet I) → HPerm Ω)
    (m : Menu I) (D : Temp I → Ω → Flag.Cuts V) : Prop :=
  (∀ (v w : Temp I) (a : Hy ℝ),
    (∀ i : I, accuracy.Mod (ieval v i)) → (∀ i : I, accuracy.Mod (ieval w i)) →
      accuracy.Mod a →
      LegalResidue (cutTail D v w a) ∧
      W1.AlmostEq accuracy.v (ravg (cutTail D v w a) / V.dim).val (htail (sigma v w) a ^ 2)) ∧
  (∀ v : Temp I, (∀ i : I, accuracy.Mod (ieval v i)) → ∀ g : HPerm I,
    aligned D (act (sew g)) (spin g v) v) ∧
  (∀ (s : HFinset I) (g : HPerm (Packet I)), HFinset.mem g m → Preserves g s →
    aligned D (act g) (indicator s 1) (indicator s 1)) ∧
  (∀ (s : HFinset I) (g : HPerm (Packet I)), HFinset.mem g m → Preserves g (oppSet s) →
    aligned D (act g) (indicator s (-1)) (indicator s (-1)))

theorem field_estimates [HFinite I] {act : HPerm (Packet I) → HPerm Ω}
    {m : Menu I} {Y : Tok → Ω → Flag V} (ly : Flag.LegalField Y)
    (by' : ∀ t i, (Y t i).ZOn (-maxRad) maxRad)
    {ok : V.Sub → Prop} (safe : ∀ t i x, ok ((Y t i).cut x))
    (l : ledgerD ≤ H) {a : Arr (Temp I) Tok} {c : Hy ℝ} (p : 0 < c) (u : c ≤ 1)
    (e : FieldStatistics act m (fieldCut Y a c)) :
    ∃ F : Temp I → Ω → Flag V, Estimates accuracy act m ok F := by
  obtain ⟨F,leg,eq,safe',z,b⟩ := build_field ly by' safe l a p u
  have h : (fun v i => (F v i).cut) = fieldCut Y a c :=
    funext fun v => funext fun i => funext (eq v i)
  rw [← h] at e
  obtain ⟨law,rot,pos,neg⟩ := e
  exact ⟨F,scale_moderate accuracy,leg,safe',z,b,
    fun {v w a} => law v w a,fun {v} => rot v,pos,neg⟩

/-- Source obligations after the two projections. The same ladder must
    carry the individual tokens and the witnesses of all addition equations. -/
def ScoredTokens [HFinite I] (E : HXSysGlobal H μ) (act : HPerm (Packet I) → HPerm Ω)
    (m : Menu I) (X : Tok → Ω → Flag W) : Prop :=
  ∀ (V : E.Obj) (Y : Tok → Ω → Flag V) (U : ProdObj Tok Tok → Ω → Flag V),
    0 < V.dim → Flag.LegalField Y → (∀ t i, (Y t i).ZOn (-maxRad) maxRad) →
    Flag.LegalField U → (∀ t i, (U t i).ZOn (-maxRad) maxRad) →
    ∀ k : Ladder W (peak G) V (peak H) (W1.ScaleSeq.Q 0),
    (∀ t i a, k.step ((X t i).cut a) ((Y t i).cut a)) →
    (∀ t u i, ∃ S : Flag W, Flag.Adds (X t i) (X u i) S ∧
      ∀ a, k.step (S.cut a) ((U (zip t u) i).cut a)) →
    ∃ (a : Arr (Temp I) Tok) (c : Hy ℝ), 0 < c ∧ c ≤ 1 ∧
      FieldStatistics act m (fieldCut Y a c)

set_option maxHeartbeats 2300000 in
theorem playback_of_tokens [HFinite I] [f : HFinite Ω] [t : Testable Ω] [pop : Nonempty Ω]
    {m : Menu I} {act : HPerm (Packet I) → HPerm Ω} {Z : Obj.{0}}
    (z : ProductChart (Lane I lanes) Ω Z)
    (eq : ∀ g x, ieval z.projection (hpermApply (relay g) x) =
      hpermApply (act g) (ieval z.projection x))
    (size : hnatToReal (hcard (Ask Ω)) ≤ W3.ScaleSeq.Cloud 685000000)
    (l : ledgerD ≤ G) (h : G ≤ H) (w : Writes O) (st : Stack O W)
    (big : ¬ledgerD.Tiny W.dim.val) {X : Tok → Ω → Flag W}
    (lx : Flag.LegalField X) (bx : ∀ t i, (X t i).ZOn (-pathRad) pathRad)
    (score : ScoredTokens E act m X) :
    ∃ (F : Ask Ω → Flag W) (leg : Flag.LegalFamily F)
      (b : ∀ i, (F i).ZOn (-maxRad) maxRad),
      Nonempty (Playback E m ⟨W,st,big,Ask Ω,ask_test,size,maxRad,nat_z_nn _,maxRad_fits,F,leg,b⟩) := by
  obtain ⟨F,leg,b,direct,sums⟩ := write_questions l w st lx bx
  refine ⟨F,leg,b,⟨⟨Ω,f,t,pop,Z,z,act,eq,?_⟩⟩⟩
  intro V ok Y pos ly by' sy tr
  change Ask Ω → Flag V at Y
  change Flag.LegalFamily Y at ly
  change ∀ i, (Y i).ZOn (-maxRad) maxRad at by'
  have dy := read_questions ly
  have uy := read_sums ly
  obtain ⟨k,steps,steps'⟩ := receive_questions l h direct sums (Y := Y) tr
  have d (t : Tok) (i : Ω) := by' (addressOf plus t t i)
  obtain ⟨a,c,p,u,stats⟩ := score V _ _ pos dy d uy (fun t i => by' _) k steps
    (fun t u i => by
      simp only [left_zip,right_zip]
      exact steps' t u i)
  obtain ⟨Z',q⟩ := field_estimates dy d (ok := ok) (fun t i a => sy _ a)
    (mod_up h l) p u stats
  exact ⟨accuracy,Z',q⟩

/-- The outstanding source construction may use a projected object. -/
def ProjectedScores (O : C.Obj) (E : HXSysGlobal H μ) : Prop :=
  ∀ (I : Obj.{0}) [HFinite I] [Nonempty I] (m : Menu I),
    accuracy.Mod (hlog (hnatToReal (HFinset.card m) + 1)) →
    ∀ p : Prepared O m, Writes O →
    ∀ act : HPerm (Packet I) → HPerm (RollSpace p.R), Performs p.seats act →
    ∃ (W : C.Obj) (X : Tok → RollSpace p.R → Flag W),
      Stack O W ∧ ¬ledgerD.Tiny W.dim.val ∧ Flag.LegalField X ∧
      (∀ t i, (X t i).ZOn (-pathRad) pathRad) ∧ ScoredTokens E act m X

theorem afterLocation_of_projectedScores (l : ledgerD ≤ G) (h : G ≤ H)
    (scores : ProjectedScores O E) : AfterLocation O E := by
  intro I fi ne m fee p w
  let _ := p.finite
  obtain ⟨f,t,pop,_,act,Z,z,k,e,_⟩ := p.sample
  obtain ⟨W,X,st,big,lx,bx,stats⟩ := scores I m fee p w act k
  obtain ⟨F,leg,b,play⟩ := playback_of_tokens z e (sample_cloud p.row code_questions)
    l h w st big lx bx stats
  exact ⟨_,play⟩

end Player
end XTR
end Conjectures.Bsd.R12EngineLift
end
