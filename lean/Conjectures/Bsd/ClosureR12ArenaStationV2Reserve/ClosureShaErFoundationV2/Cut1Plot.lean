import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ClosureShaErFoundationV2.Cut1Arrows
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ClosureShaErFoundationV2.Cut1Box
import Conjectures.Bsd.ClosureR12ArenaStationV2Reserve.ClosureShaErFoundationV2.Cut1Shadow
import Conjectures.Bsd.ClosureShaAvArenaV2.M02aNsaBoot
import Conjectures.Bsd.ClosureShaAvArenaV2.M02bNsaMatrix
import Conjectures.Bsd.ClosureShaInitialV2.W2bLawRichOracle
/- Internal spaces and predicates adapted from openai/math
   RankCircuits.NSA.InternalLaw, 25d68c071b4859f800ddbe07a3d51f37830104d2
   (Apache-2.0). The probes and laws here are exactly the ones in W2. -/
noncomputable section
namespace Conjectures.Bsd.ShaInitialV2.W2

universe u v
open Conjectures.Bsd.ShaAvArenaV2.NSA

def internalSpace (A : Obj.{u}) : Space where
  Carrier := A
  plot {I} x := InternalMap (A := I.obj) (B := A) x
  empty h x := InternalMap.empty h x
  reindex h r := InternalMap.comp h (internalMap_iff.mpr (isInternal_arr r))
  patch {I} p {x y z} hx hy hl hr := InternalMap.patch p hx hy hl hr

instance (A : Obj.{u}) : Law A.El (internalSpace Dyn.{u}) := ⟨ibox⟩

instance : Law Prop (internalSpace (fixed Prop)) := ⟨std⟩

end Conjectures.Bsd.ShaInitialV2.W2
