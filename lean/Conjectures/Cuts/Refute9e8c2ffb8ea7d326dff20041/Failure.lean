import Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041.Clocks
import Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041.Products
import Conjectures.Cuts.Refute9e8c2ffb8ea7d326dff20041.ForcedCost

/- A unit in the global engine on which binary writing fails. -/

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

open Conjectures.Bsd.RcPortalVerbatim.HXGlobal (HXSysGlobal)
open Conjectures.Bsd.R12EngineLift (EngineHxLaws)

namespace Deck
variable {H : Scale} (D : Deck H) {A B C : Wire H} {I : Obj.{0}} {s : Obs H}

def unit : D.system.Obj where
  wire := line H
  num := D.axisRegion
  den := D.nullRegion (line H)
  le s := D.axis_all s _

theorem unit_size : D.unit.dim = 1 := by
  change D.measure D.axisRegion - D.measure (D.nullRegion (line H)) = _
  rw [D.axis_measure,D.measure_bot,sub_zero]

def feed (t : Hy ℕ) : D.unit.Sub where
  zone := D.gate t
  lo := by
    intro s
    change D.sees s (D.nullRegion (line H)) ≤ D.sees s (D.gate t)
    rw [D.seen_bot]
    exact bot_le
  hi s := D.axis_all s _

theorem feed_legal : LegalFam (I:=fixed ℕ) D.feed :=
  D.gate_legal

def extract (U : D.unit.Sub) : D.Region (line H) := U.zone

theorem extract_add (U V : D.unit.Sub) :
    D.extract (U ⊔ V) = D.sum (D.extract U) (D.extract V) := by
  apply D.seen_ext
  rw [D.seen_sum]
  apply SetLike.ext
  intro x
  rw [AddSubgroup.mem_sup]
  exact D.system.repr_zoneSup U.zone V.zone ⊤ x

theorem extract_cap (U V : D.unit.Sub) :
    D.extract (U ⊓ V) = D.meet (D.extract U) (D.extract V) := by
  apply D.seen_ext
  rw [D.seen_meet]
  apply SetLike.ext
  exact fun x => D.system.repr_zoneInf U.zone V.zone ⊤ x

theorem extract_order {U V : D.unit.Sub} (h : U ≤ V) :
    D.sees ⊤ (D.extract U) ≤ D.sees ⊤ (D.extract V) :=
  HXSysGlobal.Obj.Sub.cut5_zone_le.mpr h ⊤

end Deck

end WriteObstruction

end

noncomputable section

open P751 Module Filter
open Conjectures.Bsd.ShaAvArenaV2 Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2 W2.HX W2.ScaleExt
open scoped Classical

namespace WriteObstruction

open Conjectures.Bsd.R12EngineLift (EngineHxLaws)
open Conjectures.Bsd.RcPortalVerbatim.HXGlobal (HXSysGlobal)

theorem fails (D : Deck XTR.ledgerD) (short : ∀ n, Short (D.z n)) (wide : Wide XTR.ledgerD D.z) :
    ¬ Conjectures.Bsd.R12EngineLift.XTR.Writes D.unit := by
  let _ : EngineHxLaws D.system := D.engine
  intro w
  obtain ⟨Y,h,init,start,base,step⟩ := binary_table w D.feed D.feed_legal
  refine D.no_table short wide cap_small (fun i j => D.extract (Y i j))
    (fun q s t a b => h q s t a b) ?_ ?_ ?_ ?_
  · intro k
    rw [init]
    rfl
  · rw [start]
    rfl
  · exact fun i hi => D.extract_order (base i hi)
  · intro t ht k
    rw [step t ht k,D.extract_add,D.extract_cap]
    rfl

/-- One unit object and a single admissible scale suffice. -/
theorem bad_carrier :
    ∃ (κ : Sig XTR.ledgerD) (C : HXSysGlobal XTR.ledgerD κ) (_ : EngineHxLaws C)
      (O : C.Obj), O.dim = 1 ∧ ¬ Conjectures.Bsd.R12EngineLift.XTR.Writes O := by
  obtain ⟨D,h,w⟩ := deck_exists pattern_exists challenge_exists weighting_exists clock_exists
  exact ⟨P751.sig _,D.system,D.engine,D.unit,D.unit_size,fails D h w⟩

end WriteObstruction

end
