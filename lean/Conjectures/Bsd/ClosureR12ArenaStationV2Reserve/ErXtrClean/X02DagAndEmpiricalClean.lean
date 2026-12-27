import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.InitialSpecs.IS01HxSysFixed
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01XtrDepsClean
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore
/- SPDX-License-Identifier: Apache-2.0
   openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted from XTR/Sector, Vertical, DAG/Tight, Transport/Through,
   W3_FlagsPodXtr and the fixed Tight and Window.
   Slack, pass and lifting laws are part of the vertical itself. -/
noncomputable section
namespace Conjectures.Bsd.ErXtrClean
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaInitialV2
open W1 W2
open W2.HX (Obs Knobs Sig)
open Conjectures.Bsd.InitialFixedIntegrator.HXFixed

open HXSysFixed.Obj
section SectorSec
variable {G : Scale} {κ : Sig G} {C : HXSysFixed G κ} {V : C.Obj}

structure Sector (V : C.Obj) where
  lo : V.Sub
  hi : V.Sub
  le : lo ≤ hi

namespace Sector

lemma ext {a b : Sector V} (hlo : a.lo = b.lo) (hhi : a.hi = b.hi) : a = b := by
  cases a; cases b; cases hlo; cases hhi; rfl

lemma zoneInf_le_right {A : κ.Wire} (U W : C.Zone A) : C.zoneInf U W ≤ W :=
  fun s _ hx => ((C.repr_zoneInf U W s _).mp hx).2

lemma sub_zone_le {U W : V.Sub} : U ≤ W ↔ U.zone ≤ W.zone := by
  constructor
  · intro h s p hp
    obtain ⟨q, hq, he⟩ := h (⟨p, hp, rfl⟩ : U.contains (V.view p (U.hi s hp)))
    have hdiff : p - q ∈ C.repr s V.den := HXSysFixed.Obj.view_eq_iff.mp he
    simpa using (C.repr s W.zone).add_mem (W.lo s hdiff) hq
  · intro h s x ⟨p, hp, hx⟩
    exact ⟨p, h s hp, hx⟩

def obj (s : Sector V) : C.Obj :=
  ⟨V.wire, s.hi.zone, s.lo.zone, sub_zone_le.mp s.le⟩

def up (s : Sector V) (U : s.obj.Sub) : V.Sub :=
  ⟨U.zone, s.lo.lo.trans U.lo, U.hi.trans s.hi.hi⟩

def down (s : Sector V) (U : V.Sub) : s.obj.Sub :=
  ⟨C.zoneSup (C.zoneInf U.zone s.hi.zone) s.lo.zone,
    C.le_zoneSup_right _ _,
    C.zoneSup_le ((zoneInf_le_right _ _)) (sub_zone_le.mp s.le)⟩

instance : Lattice (Sector V) where
  le a b := a.lo ≤ b.lo ∧ a.hi ≤ b.hi
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, h.2.trans g.2⟩
  le_antisymm _ _ h g := Sector.ext (le_antisymm h.1 g.1) (le_antisymm h.2 g.2)
  sup a b := ⟨HXSysFixed.Obj.Sub.sup a.lo b.lo, HXSysFixed.Obj.Sub.sup a.hi b.hi,
    sub_zone_le.mpr (C.zoneSup_le
      ((sub_zone_le.mp a.le).trans (C.le_zoneSup_left _ _))
      ((sub_zone_le.mp b.le).trans (C.le_zoneSup_right _ _)))⟩
  inf a b := ⟨HXSysFixed.Obj.Sub.inf a.lo b.lo, HXSysFixed.Obj.Sub.inf a.hi b.hi,
    sub_zone_le.mpr (C.le_zoneInf
      ((C.zoneInf_le_left _ _).trans (sub_zone_le.mp a.le))
      ((zoneInf_le_right _ _).trans (sub_zone_le.mp b.le)))⟩
  le_sup_left _ _ := ⟨sub_zone_le.mpr (C.le_zoneSup_left _ _), sub_zone_le.mpr (C.le_zoneSup_left _ _)⟩
  le_sup_right _ _ := ⟨sub_zone_le.mpr (C.le_zoneSup_right _ _), sub_zone_le.mpr (C.le_zoneSup_right _ _)⟩
  sup_le _ _ _ h g := ⟨sub_zone_le.mpr (C.zoneSup_le (sub_zone_le.mp h.1) (sub_zone_le.mp g.1)),
    sub_zone_le.mpr (C.zoneSup_le (sub_zone_le.mp h.2) (sub_zone_le.mp g.2))⟩
  inf_le_left _ _ := ⟨sub_zone_le.mpr (C.zoneInf_le_left _ _), sub_zone_le.mpr (C.zoneInf_le_left _ _)⟩
  inf_le_right _ _ := ⟨sub_zone_le.mpr (zoneInf_le_right _ _), sub_zone_le.mpr (zoneInf_le_right _ _)⟩
  le_inf _ _ _ h g := ⟨sub_zone_le.mpr (C.le_zoneInf (sub_zone_le.mp h.1) (sub_zone_le.mp g.1)),
    sub_zone_le.mpr (C.le_zoneInf (sub_zone_le.mp h.2) (sub_zone_le.mp g.2))⟩

end Sector
end SectorSec

namespace Sector
variable {G : Scale} {κ : Sig G} {C : HXSysFixed G κ} {V : C.Obj}
variable (s : Sector V)

@[simp] theorem up_bot : s.up ⊥ = s.lo := rfl
@[simp] theorem up_top : s.up ⊤ = s.hi := rfl
@[simp] theorem up_inf (U W) : s.up (U ⊓ W) = s.up U ⊓ s.up W := rfl
@[simp] theorem up_sup (U W) : s.up (U ⊔ W) = s.up U ⊔ s.up W := rfl

theorem up_le_up {U W} : s.up U ≤ s.up W ↔ U ≤ W :=
  sub_zone_le.trans (sub_zone_le (U := U) (W := W)).symm

theorem up_injective : Function.Injective s.up := by
  intro U W h
  exact le_antisymm (s.up_le_up.mp h.le) (s.up_le_up.mp h.ge)

theorem lo_le (U) : s.lo ≤ s.up U := s.up_le_up.mpr bot_le
theorem le_hi (U) : s.up U ≤ s.hi := s.up_le_up.mpr le_top

theorem up_down (U) : s.up (s.down U) = U ⊓ s.hi ⊔ s.lo := rfl

theorem up_down_of_between {U} (l : s.lo ≤ U) (h : U ≤ s.hi) :
    s.up (s.down U) = U := by
  rw [up_down, inf_eq_left.mpr h, sup_eq_left.mpr l]

@[simp] theorem down_up (U) : s.down (s.up U) = U :=
  s.up_injective (s.up_down_of_between (s.lo_le U) (s.le_hi U))

end Sector

section
variable {G H D : Scale} {κ : Sig G} {C : HXSysFixed G κ}
  {μ : Sig H} {E : HXSysFixed H μ} {V : E.Obj} {O : C.Obj}

instance instXtrSectorLaw : Law (Sector V) (plotProd E.zoneSpace E.zoneSpace) :=
  ⟨fun s => (Law.code s.lo, Law.code s.hi)⟩

end
namespace XTR

/-- Use the original residue presentation. A lift need only represent
    the given coefficient after taking its residue. -/
def ResiduePlot {H : Scale} {I : Probe} (x : I → H.R) : Prop :=
  ∃ r : I → Hy ℝ, IsInternal (A := I.obj) (B := NSA.HReal) r ∧
    ∀ i, H.Mod (r i) ∧ x i = ScaleExt.res H (r i)

structure Band {H : Scale} {κ : Sig H} {E : HXSysFixed H κ} (G : Scale) (V : E.Obj) where
  slack : Sector V → H.R
  legal_slack {I : Probe} {x : I → Sector V} (leg : Plot (I := I) x) :
    ResiduePlot (I := I) (fun i => slack (x i))
  sl_nn (a : Sector V) : G.Tiny (min (slack a) 0).val
  sl_inf_sup (a b : Sector V) :
    slack (a ⊓ b) + slack (a ⊔ b) ≤ slack a + slack b
  south : Sector V
  north : Sector V
  ord : south ≤ north
  sl_south : G.Tiny (slack south).val
  sl_north : G.Tiny (slack north).val

def Band.Tight {H : Scale} {κ : Sig H} {E : HXSysFixed H κ} {G : Scale} {V : E.Obj}
    (b : Band G V) (a : Sector V) : Prop :=
  b.south ≤ a ∧ a ≤ b.north ∧ G.Tiny (b.slack a).val

structure Vertical {G H : Scale} {κ : Sig G} {C : HXSysFixed G κ}
    {κ₂ : Sig H} {E : HXSysFixed H κ₂} (D : Scale) (V : E.Obj) (O : C.Obj)
    extends Band G V where
  coarse : D ≤ G
  fine : G ≤ H
  pass : Sector V → O.Sub
  pass_legal {I : Obj.{0}} [Testable I] {x : I → Sector V}
      (leg : Legal x) (tight : ∀ i, toBand.Tight (x i)) :
      Legal (fun i => pass (x i))
  onto {I : Obj.{0}} [Testable I] {y : I → O.Sub} (leg : Legal y) :
      ∃ x : I → Sector V, Legal x ∧ (∀ i, toBand.Tight (x i)) ∧
        ∀ i, pass (x i) = y i
  pass_inf {a b} (ha : toBand.Tight a) (hb : toBand.Tight b) :
    pass (a ⊓ b) = HXSysFixed.Obj.Sub.inf (pass a) (pass b)
  pass_sup {a b} (ha : toBand.Tight a) (hb : toBand.Tight b) :
    pass (a ⊔ b) = HXSysFixed.Obj.Sub.sup (pass a) (pass b)
  unit : H.R
  unit_pos : 0 < unit
  bound : D.Mod ((HXSysFixed.Obj.Sub.leak north.lo south.hi) / unit).val
  width {a b} (ha : toBand.Tight a) (hb : toBand.Tight b) (h : a ≤ b) :
    G.Tiny (max 0
      (((pass b).dim - (pass a).dim).val - ((HXSysFixed.Obj.Sub.leak b.lo a.hi) / unit).val))

structure Vertical.Window {G H D : Scale} {κ : Sig G} {C : HXSysFixed G κ}
    {κ₂ : Sig H} {E : HXSysFixed H κ₂} {V : E.Obj} {O : C.Obj}
    (v : Vertical D V O) where
  L : Sector V
  H : Sector V
  tight_L : v.Tight L
  tight_H : v.Tight H
  ord : L ≤ H
  large : ¬ D.Tiny ((v.pass H).dim - (v.pass L).dim).val

end XTR
end Conjectures.Bsd.ErXtrClean
end
