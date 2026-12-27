import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X02DagAndEmpiricalClean
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X06Iteration
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Average
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X07Tape
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
import Conjectures.Bsd.ClosureShaInitialV2.W3_FlagsPodXtr
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2. -/
noncomputable section

open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.InitialFixedIntegrator.HXFixed
open Conjectures.Bsd.ErXtrClean
open W1 (Scale)
open W2
open W2.HX (Obs Knobs Sig)

open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel
open Filter GermKit
open W3.XTR (Packet Tape Lane Menu Preserves Pure hpermApply Temp htail accuracy certRadius lanes)

namespace Conjectures.Bsd.ErXtrClean.XTR.Player

open HXSysFixed.Obj
variable {H : Scale} {μ : Sig H} {E : HXSysFixed H μ} {V : E.Obj}
variable {I Ω : Obj.{0}} {act : HPerm (Packet I) → HPerm Ω}

def LegalResidue (f : Ω → H.R) : Prop :=
  ∀ (Q : Probe) (u : Arr Q.obj Ω), ResiduePlot (I := Q) (fun q => f (ieval u q))

/-- A lawful sampling map, common to the entire menu, with its
    intertwining equation for every packet permutation. -/
structure Sampling (act : HPerm (Packet I) → HPerm Ω) where
  roll : Lane I lanes → Ω
  legal : LegalMap (P := Lane I lanes) (I := Ω) roll
  mean {G : Scale} (f : Ω → G.R) (l : LegalResidue f) :
    ravg (I := Lane I lanes) (fun x => f (roll x)) = ravg f
  follows (g : HPerm (Packet I)) (x : Lane I lanes) :
    roll (hpermApply (relay g) x) = hpermApply (act g) (roll x)

end Conjectures.Bsd.ErXtrClean.XTR.Player
end
