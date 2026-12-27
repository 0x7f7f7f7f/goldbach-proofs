import Conjectures.Bsd.ClosureArenaPillarsW28Reserve.InitialSpecs.IS01HxSysFixed
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01Products
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X01XtrDepsClean
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X02DagAndEmpiricalClean
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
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
open HXSysFixed.Obj

variable {G H D : Scale} {κ : Sig G} {C : HXSysFixed G κ} {μ : Sig H} {E : HXSysFixed H μ}
    {V : E.Obj} {O W : C.Obj} {I : NSA.Obj.{0}}

namespace XTR

abbrev Recipient (B : HXSysFixed H μ) := (V : B.Obj) → (V.Sub → Prop) → Prop

namespace Vertical
variable (v : Vertical D V O)

/- XTR/DAG/Focus, via the fixed core. Both the recipient and the
   ambient object stay fixed when the target is restricted. -/

end Vertical
end XTR
end Conjectures.Bsd.ErXtrClean
end
