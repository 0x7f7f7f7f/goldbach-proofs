import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ClosureShaErFoundationV2.Cut1Box
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ClosureShaErFoundationV2.Cut1Plot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
/- Adapted from openai/math, RankCircuits.NSA.{LegalRules,Present},
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Filter ShelfModel GermKit
universe u v w

instance instLawObj : Law Obj.{u} (internalSpace Dyn.{u+1}) :=
  inferInstanceAs (Law (Hy (Type u)) _)

end Conjectures.Bsd.ShaInitialV2.W2

