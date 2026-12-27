import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ErXtrClean.X05Stack
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.R12EngineLift.Xtr
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.RcPortalVerbatim.R12HxSysGlobal
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.RcPortalVerbatim.R15Objects
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W1NsaScale
import Conjectures.Bsd.ClosureShaInitialV2.W2aNsaResidue
import Conjectures.Bsd.ClosureShaInitialV2.W2cHxCore
import Conjectures.Bsd.ClosureShaInitialV2.W3_FlagsPodXtr
/- Copyright (c) 2025 OpenAI and 2026 Contributors.
   SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
   RankCircuits/HX and EllipticRank/XTR, Geo. Entry points for round seven. -/

noncomputable section
namespace Conjectures.Bsd.R12EngineLift
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaInitialV2
open Conjectures.Bsd.RcPortalVerbatim.HXGlobal
open W1 (Scale)
open W2
open W2.HX (Sig)
open HXSysGlobal.Obj
open scoped Classical 
variable {G H : Scale} {κ : Sig G} {μ : Sig H} {C : HXSysGlobal G κ} {E : HXSysGlobal H μ}

namespace XTR.Player
open W3.XTR (Menu accuracy)
open ErXtrClean.XTR (ledgerD)
variable {O : C.Obj}

/-- The request is chosen once, before the recipient flags. -/
theorem playback_of_routes_and_scores
    (dim : O.dim = 1) (routes : Reef.Routed O) (writes : Writes O)
    (lo : ledgerD ≤ G) (hi : G ≤ H) (scores : ProjectedScores O E)
    (I : Obj.{0}) [HFinite I] [Nonempty I]
    (small : accuracy.Mod (hnatToReal (hcard I))) (m : Menu I)
    (fee : accuracy.Mod (hlog (hnatToReal (HFinset.card m) + 1))) :
    ∃ d : Request O, Nonempty (Playback E m d) := by
  obtain ⟨p⟩ := prepare (Reef.produces_of_routed dim routes) small m fee
  exact afterLocation_of_projectedScores lo hi scores I m fee p writes

end XTR.Player

namespace Geo.Allocation.Calibration

end Geo.Allocation.Calibration
end Conjectures.Bsd.R12EngineLift
end
