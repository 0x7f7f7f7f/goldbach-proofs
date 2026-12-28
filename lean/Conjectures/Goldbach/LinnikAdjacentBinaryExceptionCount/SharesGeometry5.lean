import Conjectures.Goldbach.LinnikAdjacentBinaryExceptionCount.SharesPull

/-! The five-dimensional grid and the signed score before the fourth
mark is applied. The same score reappears when the unmarked share is a sum. -/
namespace AdjacentPair.Shares.Cone.Five
open Finset Filter MeasureTheory
open AdjacentPair.Shares.Cone.Expr
open scoped Classical Topology

structure Point where
  x : ℕ
  y : ℕ
  z : ℕ
  w : ℕ
  r : ℕ
deriving DecidableEq

def coord (p : Point) : Fin 5 → ℕ := ![p.x+1,p.y+1,p.z+1,p.w+1,p.r+1]

def den (p : Point) := p.x + p.y + p.z + p.w + p.r + 5

def prod (p : Point) := (p.x+1)*(p.y+1)*(p.z+1)*(p.w+1)*(p.r+1)

def tail (p : Point) : Four.Point := ⟨p.y,p.z,p.w,p.r⟩

def minor (p q r t : Point) : ℤ :=
  (p.y+1:ℤ)*Four.minor (tail q) (tail r) (tail t) -
  (q.y+1:ℤ)*Four.minor (tail p) (tail r) (tail t) +
  (r.y+1:ℤ)*Four.minor (tail p) (tail q) (tail t) -
  (t.y+1:ℤ)*Four.minor (tail p) (tail q) (tail r)

def det : List Point → ℕ
  | [p,q,r,t,u] => ((p.x+1:ℤ)*minor q r t u - (q.x+1:ℤ)*minor p r t u +
      (r.x+1:ℤ)*minor p q t u - (t.x+1:ℤ)*minor p q r u + (u.x+1:ℤ)*minor p q r t).natAbs
  | _ => 0

theorem minor_eq (u : Fin 4 → Point) :
    (minor (u 0) (u 1) (u 2) (u 3) : ℝ) =
    (Matrix.of fun i : Fin 4 => fun j => (coord (u j) i.succ : ℝ)).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [minor,Four.minor,tail,Matrix.det_fin_three,coord,Fin.succAbove]
  ring

theorem det_eq (u : Fin 5 → Point) : (det (List.ofFn u) : ℝ) =
    |(Matrix.of fun i j => (coord (u j) i : ℝ)).det| := by
  have ho : List.ofFn u = [u 0,u 1,u 2,u 3,u 4] := rfl
  rw [ho,det,Nat.cast_natAbs,Int.cast_abs,Matrix.det_succ_row_zero, Fin.sum_univ_five]
  congr 1
  have hm (j : Fin 5) := minor_eq (u ∘ Fin.succAbove j)
  simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_one]
  have h (j : Fin 5) :
      ((Matrix.of fun i j => (coord (u j) i : ℝ)).submatrix Fin.succ j.succAbove).det =
      (minor (u (j.succAbove 0)) (u (j.succAbove 1)) (u (j.succAbove 2))
        (u (j.succAbove 3)) : ℝ) := (hm j).symm
  rw [h 0,h 1,h 2,h 3,h 4]
  norm_num [coord,Fin.succAbove]
  ring

def grid : Grid 5 Point where
  coord := coord
  den := den
  prod := prod
  det := det
  hcoord := by intro p i; fin_cases i <;> simp [coord]
  hden := by intro p; simp [den,coord,Fin.sum_univ_five]; omega
  hpos := by intro p; unfold den; omega
  hprod := by intro p; simp [prod,coord,Fin.prod_univ_five]
  hdet := det_eq

def dot (f : Form 5) (p : Point) : ℤ :=
  f 0*(p.x+1:ℤ)+f 1*(p.y+1:ℤ)+f 2*(p.z+1:ℤ)+f 3*(p.w+1:ℤ)+f 4*(p.r+1:ℤ)

theorem dot_eq (f : Form 5) (p : Point) :
    Expr.linear f (grid.vertex p) = (dot f p : ℝ)/grid.den p := by
  simp [Expr.linear,Grid.vertex,grid,dot,coord,Fin.sum_univ_five]
  ring

def other (i j : Fin 5) : Fin 5 :=
  if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2

def basic (n : ℤ) : Expr 5 := atom (fun _ => n)
def factor (c b : ℤ) (t : Form 5) : Form 5 := fun j => c+b*t j

def single (i : Fin 5) : Expr 5 :=
  let j := if i = 0 then 1 else 0
  let l := other i j
  branch (factor 1 (-2) (limb i))
    ((Four.pairExpr (Four.axis 0) 1).pull (group i j l) + basic (-800)) (basic 0)

def double (i j : Fin 5) : Expr 5 :=
  (Four.twoExpr (Four.axis 0) (Four.axis 1)).pull (group i j (other i j))

def triple (i j l : Fin 5) : Expr 5 := Four.third.pull (group i j l)

def hidden : Expr 5 :=
  basic 800 + single 0 + single 1 + single 2 + single 3 + single 4 +
  double 0 1 + double 0 2 + double 0 3 + double 0 4 + double 1 2 +
  double 1 3 + double 1 4 + double 2 3 + double 2 4 + double 3 4 +
  triple 0 1 2 + triple 0 1 3 + triple 0 1 4 + triple 0 2 3 + triple 0 2 4 +
  triple 0 3 4 + triple 1 2 3 + triple 1 2 4 + triple 1 3 4 + triple 2 3 4

def menu : List (Form 5) :=
  [limb 0,limb 1,limb 2,limb 3,
   limb 0+limb 1,limb 0+limb 2,limb 0+limb 3,limb 1+limb 2,limb 1+limb 3,limb 2+limb 3,
   limb 0+limb 1+limb 2,limb 0+limb 1+limb 3,limb 0+limb 2+limb 3,limb 1+limb 2+limb 3]

def gates (yes no : Expr 5) : List (Form 5) → Expr 5
  | [] => no
  | t :: ts =>
    branch (factor (-1) 2 (limb 4) + t)
      (branch (factor 1 18 (limb 4) + factor 0 (-27) t) yes (gates yes no ts)) (gates yes no ts)

def select (yes no : Expr 5) : Expr 5 :=
  branch (factor (-2) 5 (limb 4)) yes
    (branch (factor (-13) 36 (limb 4)) (gates yes no menu) no)

def main : Expr 5 := select (basic 0) hidden

def walls : List (Form 5) :=
  [factor (-1) 9 (limb 0),limb 1-limb 0,limb 2-limb 1,limb 3-limb 2,limb 4-limb 3]

abbrev Cert := Sheet Point (Form 5) (Form 5)

def valid (h : List (Form 5)) (b : Cert) :=
  b.valid dot Neg.neg (accept dot main) (fun _ => grid.good) 5 h

def price (b : Cert) := b.price (cost grid dot) 5

end AdjacentPair.Shares.Cone.Five
