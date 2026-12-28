import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesIncidence
import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesDictionaries5

/-! A single fan and a single set of wall signs serve the three
projected weights. Every amplitude is expressed in units of 1/(420*800). -/
namespace AdjacentPair.Shares.Cone.Six
open Packed Five
open AdjacentPair.Shares.Cone.Expr

def e₁ : Expr 5 :=
  single 0 + single 1 + single 2 + single 3

def e₂ : Expr 5 :=
  double 0 1 + double 0 2 + double 0 3 + double 1 2 + double 1 3 + double 2 3

def e₃ : Expr 5 :=
  Five.triple 0 1 2 + Five.triple 0 1 3 + Five.triple 0 2 3 + Five.triple 1 2 3

def e₄ : Expr 5 :=
  branch (limb 4-limb 3) (select Five.hidden (basic 0)) (basic 0)

def kick (f : Form 5) (j : ℤ) : Expr 5 :=
  branch (factor (-37) 100 f) (basic (j*2880)) (basic 0) +
  branch (factor (-44) 100 f) (basic (j*(-1200))) (basic 0) +
  branch (factor (-50) 100 f) (basic (j*600)) (basic 0)

def e₅ : Expr 5 :=
  atom (factor (-21200) 63600 (limb 4)) +
  kick (limb 0+limb 1) 1 + kick (limb 0+limb 2) 1 + kick (limb 0+limb 3) 1 +
  kick (limb 1+limb 2) 1 + kick (limb 1+limb 3) 1 + kick (limb 2+limb 3) 1 +
  kick (limb 4) (-6)

structure Codes where
  a : Program
  b : Program
  c : Program
  d : Program
  e : Program

structure Basis where
  a : Form 5
  b : Form 5
  c : Form 5
  d : Form 5
  e : Form 5

def weight6 (q : Basis) : Form 5 := fun i =>
  22400 + 42*q.a i + 70*q.b i + 140*q.c i - 420*q.d i + 28*q.e i

def weight7 (q : Basis) : Form 5 := fun i =>
  9600 + 21*q.a i + 42*q.b i + 105*q.c i - 420*q.d i

def weight8 (q : Basis) : Form 5 := fun i =>
  4800 + 12*q.a i + 28*q.b i + 84*q.c i - 420*q.d i

variable (c : Chart)

def test (p : Codes) (v : List ℕ) (q : Basis) :=
  c.T.accept c.pt p.a v q.a &&
  c.T.accept c.pt p.b v q.b &&
  c.T.accept c.pt p.c v q.c &&
  c.T.accept c.pt p.d v q.d &&
  c.T.accept c.pt p.e v q.e

def y (p : Five.Point) := 9 * (p.r + 1)

def rawB (p : Five.Point) := scale * (y p - 2*den p) / den p + 1

def rawC (p : Five.Point) :=
  let t := y p
  let d := den p
  scale * d^5 * (t*(t-d)+8*d*(t-d)+d*t) / (6*t*(t-d)*prod p) + 1

def radius (p : Five.Point) := scale * y p / den p + 1

def upper (t : List ℕ) := (t.map (fun i => radius (c.pt i))).foldr max 0

def r3 (R : ℕ) := R * (R-3*scale)^2 / (12*scale*max 1 (R-2*scale)) + 1

def r4 (R : ℕ) := (R-4*scale)^3 / (6*scale^2) + 1

def cap6 (t : List ℕ) (i : ℕ) :=
  let b := (t.map (fun j => rawB (c.pt j))).sum
  let d := (t.map (fun j => rawC (c.pt j))).sum
  (rawB (c.pt i)*d + rawC (c.pt i)*b)^2 / (4*scale*b*d) + 1

def cap7 (t : List ℕ) (i : ℕ) :=
  c.grid.density i * r3 (upper c t) / scale + 1

def cap8 (t : List ℕ) (i : ℕ) :=
  c.grid.density i * r4 (upper c t) / scale + 1

def charge (a : Form 5) (t : List ℕ) (b : ℕ → ℕ) :=
  let d := (t.map c.grid.den).prod
  let s := (t.map b).sum
  let m := (t.map (fun p => c.grid.amp (fun i => (dot a (c.pt i)).natAbs) p * (s+b p))).sum
  c.grid.det t * m / d + 1

def money (q : Basis) (t : List ℕ) :=
  charge c (weight6 q) t (cap6 c t) +
  charge c (weight7 q) t (cap7 c t) +
  charge c (weight8 q) t (cap8 c t)

end AdjacentPair.Shares.Cone.Six
