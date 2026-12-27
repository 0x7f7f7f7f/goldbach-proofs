import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
/- Dynamic values and recovery of dependent sections in the bounded-support
   model of openai/math, RankCircuits.NSA.InternalLaw
   25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0). -/
noncomputable section
namespace Conjectures.Bsd.ShaAvArenaV2.NSA
open Filter ShelfModel GermKit
universe u v

abbrev Dyn := fixed GermKit.D

def ibox {A : Obj.{u}} (x : A) : Dyn.{u} :=
  (germEquiv D).symm (payload x)

end Conjectures.Bsd.ShaAvArenaV2.NSA
