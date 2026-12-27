import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore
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
/-- A map of internal types preserves all internal probe plots. -/
def LegalMap {P I : NSA.Obj.{0}} (f : P → I) : Prop :=
  ∀ (Q : Probe) (u : NSA.Arr Q.obj P), IsInternal (fun j => f (u j))

theorem legalMap_of_internal {P I : NSA.Obj.{0}} {f : P → I}
    (hf : IsInternal f) : LegalMap f :=
  fun _ u => internalComp hf (show IsInternal (NSA.ieval u) from ⟨_,rfl⟩)
end Conjectures.Bsd.ErXtrClean

end
