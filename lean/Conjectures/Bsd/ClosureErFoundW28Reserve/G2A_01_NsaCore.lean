import Conjectures.Bsd.ClosureErFoundW28Reserve.ShaInitV2.Cut1TropNsaShadow

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- NSA core of the arithmetic-root foundation: growth comparisons, internal
   laws, legality of predicates and the dependent internal families. -/

namespace Conjectures.Bsd.ClosureErArithmeticRoot.G2A

open Conjectures.Bsd.ShaAvArenaV2

theorem nsa_almostEq_mul {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {g x y z w : K} (h : Growth.AlmostEq g x y) (j : Growth.AlmostEq g z w)
    (a : Growth.Grow g x 1) (b : Growth.Grow g z 1) :
    Growth.AlmostEq g (x * z) (y * w) :=
  Growth.AlmostEq.mul h j a b

theorem nsa_almostEq_pow {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {g x y : K} (h : Growth.AlmostEq g x y) (a : Growth.Grow g x 1) (n : ℕ) :
    Growth.AlmostEq g (x ^ n) (y ^ n) :=
  Growth.AlmostEq.pow h a n

theorem nsa_predicate_legal {A : NSA.Obj} {p : A.El → Prop}
    (h : Conjectures.Bsd.ShaInitialV2.W2.IsPredicate p) :
    Conjectures.Bsd.ShaInitialV2.W2.Legal p :=
  Conjectures.Bsd.ShaInitialV2.W2.IsPredicate.legal h

end Conjectures.Bsd.ClosureErArithmeticRoot.G2A
