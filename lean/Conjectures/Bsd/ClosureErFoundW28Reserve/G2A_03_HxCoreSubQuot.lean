import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut4HxCoreSubQuot

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- HX core: subobjects, images, quotients and the first isomorphism theorem. -/

namespace Conjectures.Bsd.ClosureErArithmeticRoot.G2A

open Conjectures.Bsd.ShaInitialV2

theorem hx_quoMap_nonempty {G : W1.Scale} {kx : W2.HX.Sig G} {C : W2.HX.HXSys G kx}
    {X Y : C.Obj} (f : X.Hom Y) (U : X.Sub) (V : Y.Sub) (h : f.image U ≤ V) :
    Nonempty (U.quo.Hom V.quo) :=
  ⟨f.quoMap U V h⟩

end Conjectures.Bsd.ClosureErArithmeticRoot.G2A
