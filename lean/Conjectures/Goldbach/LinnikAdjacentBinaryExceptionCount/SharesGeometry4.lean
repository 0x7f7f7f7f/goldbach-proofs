import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesFormula

/-! Four-coordinate rays. An entry n denotes the strictly positive integer n+1. -/
namespace AdjacentPair.Shares.Cone.Four
open Finset Filter MeasureTheory
open scoped Classical Topology

structure Point where
  x : ℕ
  y : ℕ
  z : ℕ
  r : ℕ
deriving DecidableEq

def coord (p : Point) : Fin 4 → ℕ := ![p.x+1,p.y+1,p.z+1,p.r+1]

def den (p : Point) := p.x + p.y + p.z + p.r + 4

def prod (p : Point) := (p.x+1)*(p.y+1)*(p.z+1)*(p.r+1)

def minor (p q r : Point) : ℤ :=
  (p.y+1:ℤ) * ((q.z+1:ℤ)*(r.r+1:ℤ) - (r.z+1:ℤ)*(q.r+1:ℤ)) -
  (q.y+1:ℤ) * ((p.z+1:ℤ)*(r.r+1:ℤ) - (r.z+1:ℤ)*(p.r+1:ℤ)) +
  (r.y+1:ℤ) * ((p.z+1:ℤ)*(q.r+1:ℤ) - (q.z+1:ℤ)*(p.r+1:ℤ))

def det : List Point → ℕ
  | [p,q,r,t] => ((p.x+1:ℤ)*minor q r t - (q.x+1:ℤ)*minor p r t +
      (r.x+1:ℤ)*minor p q t - (t.x+1:ℤ)*minor p q r).natAbs
  | _ => 0

theorem det_eq (u : Fin 4 → Point) : (det (List.ofFn u) : ℝ) =
    |(Matrix.of fun i j => (coord (u j) i : ℝ)).det| := by
  have ho : List.ofFn u = [u 0,u 1,u 2,u 3] := rfl
  rw [ho,det,Nat.cast_natAbs,Int.cast_abs,Matrix.det_succ_row_zero, Fin.sum_univ_four]
  congr 1
  simp [minor,Matrix.det_fin_three,coord,Fin.succAbove]
  ring

def grid : Grid 4 Point where
  coord := coord
  den := den
  prod := prod
  det := det
  hcoord := by intro p i; fin_cases i <;> simp [coord]
  hden := by intro p; simp [den,coord,Fin.sum_univ_four]; omega
  hpos := by intro p; unfold den; omega
  hprod := by intro p; simp [prod,coord,Fin.prod_univ_four]
  hdet := det_eq

def dot (f : Form 4) (p : Point) : ℤ :=
  f 0*(p.x+1:ℤ)+f 1*(p.y+1:ℤ)+f 2*(p.z+1:ℤ)+f 3*(p.r+1:ℤ)

theorem dot_eq (f : Form 4) (p : Point) :
    Expr.linear f (grid.vertex p) = (dot f p : ℝ)/grid.den p := by
  simp [Expr.linear,Grid.vertex,grid,dot,coord,Fin.sum_univ_four]
  ring

open AdjacentPair.Shares.Cone.Expr

def axis (i : Fin 4) : Form 4 := fun j => if i = j then 1 else 0
def aff (c b : ℤ) (t : Form 4) : Form 4 := fun j => c+b*t j
def const (c : ℤ) : Form 4 := fun _ => c
def val (c : ℤ) : Expr 4 := atom (const c)

def pairExpr (t : Form 4) (w : ℤ) : Expr 4 :=
  branch (aff (-37) 100 t)
    (branch (aff (-2) 5 t)
      (branch (aff (-9) 20 t)
        (atom (aff (400*w) (1200*w) t))
        (atom (aff (-320*w) (2800*w) t)))
      (atom (aff (-3360*w) (10400*w) t)))
    (val 0)

def middleExpr (x y z : Form 4) : Expr 4 :=
  atom (aff 1800 (-5500) x + aff 0 (-3400) y) +
  branch (aff (-9) 40 x) (atom (aff (-1665) 7400 x)) (val 0) +
  branch (aff (-7) 20 y) (atom (aff (-1330) 3800 y)) (val 0) +
  branch (aff 47 (-100) z) (atom (aff 2820 (-6000) z)) (val 0) +
  branch (aff (-27) 50 z) (atom (aff 1944 (-3600) z)) (val 0)

def tripleExpr (x y z : Form 4) : Expr 4 :=
  branch (aff 1 (-4) y)
    (branch (aff 3 (-5) z) (atom (aff (-1000) 4000 y)) (val 0))
    (branch (aff (-7) 25 y)
      (branch (aff 39 (-100) y)
        (branch (aff 7 (-25) x)
          (branch (aff (-2) 5 z) (middleExpr x y z) (val 0)) (val 0))
        (val 0)) (val 0))

def twoExpr (x y : Form 4) : Expr 4 :=
  let z := const 1 - x - y
  branch (z-y)
    (branch (aff 1 18 z + aff 0 (-27) x)
      (val 800 + pairExpr x (-1) + pairExpr y (-1) + tripleExpr x y z +
        branch (aff 1 (-2) z) (val 800 + pairExpr z (-1)) (val 0))
      (val 0))
    (val 0)

def hidden : Expr 4 :=
  val (-2400) + pairExpr (axis 0) 1 + pairExpr (axis 1) 1 +
  pairExpr (axis 2) 1 + pairExpr (axis 3) 1 +
  twoExpr (axis 0) (axis 1) + twoExpr (axis 0) (axis 2) +
  twoExpr (axis 0) (axis 3) + twoExpr (axis 1) (axis 2) +
  twoExpr (axis 1) (axis 3) + twoExpr (axis 2) (axis 3)

def gate (t : Form 4) (fallback : Expr 4) : Expr 4 :=
  branch (aff (-1) 2 (axis 3) + t)
    (branch (aff 1 18 (axis 3) + aff 0 (-27) t) (val 0) fallback)
    fallback

def main : Expr 4 :=
  branch (aff (-2) 5 (axis 3)) (val 0)
    (branch (aff (-13) 36 (axis 3))
      (gate (axis 0) (gate (axis 1) (gate (axis 2)
        (gate (axis 0 + axis 1) (gate (axis 0 + axis 2) (gate (axis 1 + axis 2) hidden))))))
      hidden)

def walls : List (Form 4) :=
  [aff (-1) 9 (axis 0),axis 1 - axis 0,axis 2 - axis 1,axis 3 - axis 2]

abbrev Cert := Sheet Point (Form 4) (Form 4)

def valid (h : List (Form 4)) (b : Cert) :=
  b.valid dot Neg.neg (accept dot main) (fun _ => grid.good) 4 h

def price (b : Cert) := b.price (cost grid dot) 4

end AdjacentPair.Shares.Cone.Four
