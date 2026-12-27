import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.InitialSpecs.IS01HxSysFixed
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01XtrDepsClean
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X02DagAndEmpiricalClean
import Conjectures.Bsd.ClosureShaAvArenaV2.M01NsaBase
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore
import Conjectures.Bsd.ClosureShaInitialV2.W3_FlagsPodXtr
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.InitialFixedIntegrator.HXFixed
open Conjectures.Bsd.ErXtrClean
open W1 W2
open W2.HX (Obs Knobs Sig)

namespace Conjectures.Bsd.ErXtrClean

open Conjectures.Bsd.ShaAvArenaV2.ShelfModel

theorem solo_eq (i : Solo) : i = solo := by
  obtain ⟨j,x,h⟩ := NSA.hy_single_germ (α := Unit) i
  have e : x = fun _ => () := funext fun _ => Subsingleton.elim _ _
  rw [e, NSA.germ_const] at h
  exact h.symm

theorem solo_small (G : Scale) : G.Small Solo := by
  refine ⟨(smallFixed Unit).finite, ?_⟩
  have h : hcard Solo = NSA.std 1 := by
    have hx : Solo.token = NSA.GermKit.g Stage.first (fun _ => Unit) := rfl
    change NSA.hcard Solo = NSA.std 1
    rw [cardAt hx, NSA.germ_const]
    simp
  change G.Mod (hnatToReal (hcard Solo))
  rw [h]
  change G.Mod (NSA.hyMap (fun n : ℕ => (n : ℝ)) (NSA.std 1))
  rw [NSA.hyMap_std, Nat.cast_one]
  exact ScaleExt.mod_one G

end Conjectures.Bsd.ErXtrClean

namespace Conjectures.Bsd.InitialFixedIntegrator.HXFixed.HXSysFixed.Obj
variable {G : Scale} {κ : Sig G} {C : HXSysFixed G κ} {X Y : C.Obj} {s : Obs G}

/-- Wire map preserving the two zones at each observation. -/
structure Descends (X Y : C.Obj) (f : κ.Arr X.wire Y.wire) : Prop where
  num {s : Obs G} (p : C.Pin s X.wire) :
    p ∈ C.repr s X.num → C.act f p ∈ C.repr s Y.num
  den {s : Obs G} (p : C.Pin s X.wire) :
    p ∈ C.repr s X.den → C.act f p ∈ C.repr s Y.den

end Conjectures.Bsd.InitialFixedIntegrator.HXFixed.HXSysFixed.Obj

namespace Conjectures.Bsd.ErXtrClean
open HXSysFixed.Obj
variable {G : Scale} {κ : Sig G} {C : HXSysFixed G κ}

namespace XTR
abbrev ledgerD := W3.XTR.ledgerD
abbrev iterCap := W3.XTR.iterCap

def Stack (O W : C.Obj) : Prop :=
  ∃ (I : NSA.Obj.{0}) (_ : ledgerD.Small I) (sm : G.Small I)
    (s : Sector (HXSysFixed.Obj.pi sm (fun _ : I => O))), Nonempty (Iso s.obj W)

end XTR
end Conjectures.Bsd.ErXtrClean
end
