import Mathlib
namespace D44
variable {A : Type} [CommRing A]
def W : Fin 8 → Fin 4 → ℤ := ![![1,0,0,0], ![0,-1,0,0], ![0,1,0,0], ![-1,0,0,0],
              ![0,0,1,0], ![0,0,-1,0], ![0,0,0,1], ![0,0,0,-1]]
def X := fun (r : Fin 4 → ℤ) (z : A) =>
  Matrix.of fun (p q : Fin 8) =>
    if p = q then (1 : A) else if W p = W q + r then z else 0
def E := fun (g : (Matrix (Fin 2) (Fin 2) A)) =>
  Matrix.of fun (p q : Fin 8) =>
    if p.val < 4 ∧ q.val < 4 ∧ p.val / 2 = q.val / 2 then
      g (if p.val % 2 = 0 then 0 else 1) (if q.val % 2 = 0 then 0 else 1)
    else if p = q then 1 else 0
def U (i : A) := fun (r : Fin 4 → ℤ) (u x : A) =>
  X (r + ![0,0,1,0]) u * X (r + ![0,0,0,1]) x *
  X (r - ![0,0,0,1]) x * X (r - ![0,0,1,0]) (i * u)
def P (i : A) := U i ![1,0,0,0]
def N (i : A) := U i ![0,-1,0,0]
def Z : A → (Matrix (Fin 8) (Fin 8) A) := X ![1,-1,0,0]
def H (i : A) := fun (v : (Fin 5 → A)) (g : (Matrix (Fin 2) (Fin 2) A)) =>
  P i (v 0) (v 1) * N i (v 2) (v 3) * Z (v 4) * E g
def C (i : A) := fun (M : (Matrix (Fin 8) (Fin 8) A)) =>
  ∃ (u x b v y c t : A) (a : Aˣ),
    M = N i v y * E !![1,0;b,1] * Z t * E !![(a : A),0;0,(↑(a⁻¹) : A)] *
      P i u x * E !![1,c;0,1]
def Q (i : A) := fun (u x : A) => x ^ 2 + i * u ^ 2
def act (i : A) := fun (g : (Matrix (Fin 2) (Fin 2) A)) (v : (Fin 5 → A)) =>
  ![g 0 0 * v 0 + g 0 1 * v 2, g 0 0 * v 1 + g 0 1 * v 3,
    g 1 0 * v 0 + g 1 1 * v 2, g 1 0 * v 1 + g 1 1 * v 3,
    v 4 + g 0 0 * g 1 0 * Q i (v 0) (v 1) + g 0 1 * g 1 1 * Q i (v 2) (v 3)]
def F (i : A) : (Fin 5 → A) → (Matrix (Fin 2) (Fin 2) A) → Matrix (Fin 2) (Fin 2) (DualNumber A) := fun v g =>
  let T : (Matrix (Fin 2) (Fin 2) A) := !![v 4, Q i (v 0) (v 1); Q i (v 2) (v 3), v 4]
  Matrix.of fun (p q : Fin 2) =>
    (TrivSqZeroExt.inl (g p q) : DualNumber A) +
      (TrivSqZeroExt.inr ((T * g) p q) : DualNumber A)


def hExp44 (i : A) (z : (Fin 5 → A)) (g : (Matrix (Fin 2) (Fin 2) A)) : (Matrix (Fin 8) (Fin 8) A) :=
  let a := g 0 0
  let b := g 0 1
  let c := g 1 0
  let d := g 1 1
  let u := z 0
  let x := z 1
  let v := z 2
  let y := z 3
  let t := z 4
  !![a,b,a*t+c*Q i u x,b*t+d*Q i u x,i*u,u,x,x;
     c,d,a*Q i v y+c*t,b*Q i v y+d*t,i*v,v,y,y;
     0,0,a,b,0,0,0,0;
     0,0,c,d,0,0,0,0;
     0,0,a*v+c*u,b*v+d*u,1,0,0,0;
     0,0,a*i*v+c*i*u,b*i*v+d*i*u,0,1,0,0;
     0,0,a*y+c*x,b*y+d*x,0,0,1,0;
     0,0,a*y+c*x,b*y+d*x,0,0,0,1]

private theorem ax00 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] + ![0, 0, 1, 0]) x * Y) 0 j = Y 0 j + x * Y 5 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax01 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] + ![0, 0, 1, 0]) x * Y) 1 j = Y 1 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax02 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] + ![0, 0, 1, 0]) x * Y) 2 j = Y 2 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax03 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] + ![0, 0, 1, 0]) x * Y) 3 j = Y 3 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax04 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] + ![0, 0, 1, 0]) x * Y) 4 j = x * Y 3 j + Y 4 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax05 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] + ![0, 0, 1, 0]) x * Y) 5 j = Y 5 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax06 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] + ![0, 0, 1, 0]) x * Y) 6 j = Y 6 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax07 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] + ![0, 0, 1, 0]) x * Y) 7 j = Y 7 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax10 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] + ![0, 0, 0, 1]) x * Y) 0 j = Y 0 j + x * Y 7 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax11 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] + ![0, 0, 0, 1]) x * Y) 1 j = Y 1 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax12 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] + ![0, 0, 0, 1]) x * Y) 2 j = Y 2 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax13 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] + ![0, 0, 0, 1]) x * Y) 3 j = Y 3 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax14 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] + ![0, 0, 0, 1]) x * Y) 4 j = Y 4 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax15 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] + ![0, 0, 0, 1]) x * Y) 5 j = Y 5 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax16 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] + ![0, 0, 0, 1]) x * Y) 6 j = x * Y 3 j + Y 6 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax17 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] + ![0, 0, 0, 1]) x * Y) 7 j = Y 7 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax20 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] - ![0, 0, 0, 1]) x * Y) 0 j = Y 0 j + x * Y 6 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax21 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] - ![0, 0, 0, 1]) x * Y) 1 j = Y 1 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax22 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] - ![0, 0, 0, 1]) x * Y) 2 j = Y 2 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax23 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] - ![0, 0, 0, 1]) x * Y) 3 j = Y 3 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax24 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] - ![0, 0, 0, 1]) x * Y) 4 j = Y 4 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax25 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] - ![0, 0, 0, 1]) x * Y) 5 j = Y 5 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax26 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] - ![0, 0, 0, 1]) x * Y) 6 j = Y 6 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax27 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] - ![0, 0, 0, 1]) x * Y) 7 j = x * Y 3 j + Y 7 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax30 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] - ![0, 0, 1, 0]) x * Y) 0 j = Y 0 j + x * Y 4 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax31 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] - ![0, 0, 1, 0]) x * Y) 1 j = Y 1 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax32 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] - ![0, 0, 1, 0]) x * Y) 2 j = Y 2 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax33 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] - ![0, 0, 1, 0]) x * Y) 3 j = Y 3 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax34 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] - ![0, 0, 1, 0]) x * Y) 4 j = Y 4 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax35 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] - ![0, 0, 1, 0]) x * Y) 5 j = x * Y 3 j + Y 5 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax36 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] - ![0, 0, 1, 0]) x * Y) 6 j = Y 6 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax37 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![1, 0, 0, 0] - ![0, 0, 1, 0]) x * Y) 7 j = Y 7 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax40 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] + ![0, 0, 1, 0]) x * Y) 0 j = Y 0 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax41 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] + ![0, 0, 1, 0]) x * Y) 1 j = Y 1 j + x * Y 5 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax42 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] + ![0, 0, 1, 0]) x * Y) 2 j = Y 2 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax43 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] + ![0, 0, 1, 0]) x * Y) 3 j = Y 3 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax44 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] + ![0, 0, 1, 0]) x * Y) 4 j = x * Y 2 j + Y 4 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax45 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] + ![0, 0, 1, 0]) x * Y) 5 j = Y 5 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax46 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] + ![0, 0, 1, 0]) x * Y) 6 j = Y 6 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax47 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] + ![0, 0, 1, 0]) x * Y) 7 j = Y 7 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax50 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] + ![0, 0, 0, 1]) x * Y) 0 j = Y 0 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax51 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] + ![0, 0, 0, 1]) x * Y) 1 j = Y 1 j + x * Y 7 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax52 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] + ![0, 0, 0, 1]) x * Y) 2 j = Y 2 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax53 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] + ![0, 0, 0, 1]) x * Y) 3 j = Y 3 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax54 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] + ![0, 0, 0, 1]) x * Y) 4 j = Y 4 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax55 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] + ![0, 0, 0, 1]) x * Y) 5 j = Y 5 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax56 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] + ![0, 0, 0, 1]) x * Y) 6 j = x * Y 2 j + Y 6 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax57 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] + ![0, 0, 0, 1]) x * Y) 7 j = Y 7 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax60 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] - ![0, 0, 0, 1]) x * Y) 0 j = Y 0 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax61 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] - ![0, 0, 0, 1]) x * Y) 1 j = Y 1 j + x * Y 6 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax62 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] - ![0, 0, 0, 1]) x * Y) 2 j = Y 2 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax63 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] - ![0, 0, 0, 1]) x * Y) 3 j = Y 3 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax64 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] - ![0, 0, 0, 1]) x * Y) 4 j = Y 4 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax65 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] - ![0, 0, 0, 1]) x * Y) 5 j = Y 5 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax66 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] - ![0, 0, 0, 1]) x * Y) 6 j = Y 6 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax67 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] - ![0, 0, 0, 1]) x * Y) 7 j = x * Y 2 j + Y 7 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax70 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] - ![0, 0, 1, 0]) x * Y) 0 j = Y 0 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax71 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] - ![0, 0, 1, 0]) x * Y) 1 j = Y 1 j + x * Y 4 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax72 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] - ![0, 0, 1, 0]) x * Y) 2 j = Y 2 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax73 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] - ![0, 0, 1, 0]) x * Y) 3 j = Y 3 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax74 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] - ![0, 0, 1, 0]) x * Y) 4 j = Y 4 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax75 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] - ![0, 0, 1, 0]) x * Y) 5 j = x * Y 2 j + Y 5 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax76 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] - ![0, 0, 1, 0]) x * Y) 6 j = Y 6 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax77 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X (![0, -1, 0, 0] - ![0, 0, 1, 0]) x * Y) 7 j = Y 7 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax80 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X ![1,-1,0,0] x * Y) 0 j = Y 0 j + x * Y 2 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax81 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X ![1,-1,0,0] x * Y) 1 j = Y 1 j + x * Y 3 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax82 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X ![1,-1,0,0] x * Y) 2 j = Y 2 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax83 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X ![1,-1,0,0] x * Y) 3 j = Y 3 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax84 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X ![1,-1,0,0] x * Y) 4 j = Y 4 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax85 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X ![1,-1,0,0] x * Y) 5 j = Y 5 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax86 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X ![1,-1,0,0] x * Y) 6 j = Y 6 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem ax87 (x : A) (Y : (Matrix (Fin 8) (Fin 8) A)) (j : Fin 8) :
    (X ![1,-1,0,0] x * Y) 7 j = Y 7 j := by
  simp +decide [Matrix.mul_apply, Fin.sum_univ_succ, X]

private theorem arow0 [CharP A 2] (i : A) (v : (Fin 5 → A)) (g : (Matrix (Fin 2) (Fin 2) A)) (j : Fin 8) :
    H i v g 0 j = hExp44 i v g 0 j := by
  simp only [H, P, N, Z, U, Matrix.mul_assoc]
  simp only [ax00, ax10, ax15, ax20, ax25, ax27, ax30, ax33, ax35, ax36, ax37, ax40, ax43, ax44, ax45, ax46, ax47, ax50, ax52, ax53, ax54, ax55, ax56, ax57, ax60, ax62, ax63, ax64, ax65, ax66, ax67, ax70, ax72, ax73, ax74, ax75, ax76, ax77, ax80, ax82, ax83, ax84, ax85, ax86, ax87]
  fin_cases j <;> simp +decide [E, hExp44, Q]
  all_goals ring_nf
  all_goals simp [CharTwo.two_eq_zero]

private theorem arow1 [CharP A 2] (i : A) (v : (Fin 5 → A)) (g : (Matrix (Fin 2) (Fin 2) A)) (j : Fin 8) :
    H i v g 1 j = hExp44 i v g 1 j := by
  simp only [H, P, N, Z, U, Matrix.mul_assoc]
  simp only [ax01, ax11, ax21, ax31, ax41, ax51, ax55, ax61, ax65, ax67, ax71, ax72, ax75, ax76, ax77, ax81, ax82, ax84, ax85, ax86, ax87]
  fin_cases j <;> simp +decide [E, hExp44, Q]
  all_goals ring_nf

private theorem arow2 [CharP A 2] (i : A) (v : (Fin 5 → A)) (g : (Matrix (Fin 2) (Fin 2) A)) (j : Fin 8) :
    H i v g 2 j = hExp44 i v g 2 j := by
  simp only [H, P, N, Z, U, Matrix.mul_assoc]
  simp only [ax02, ax12, ax22, ax32, ax42, ax52, ax62, ax72, ax82]
  fin_cases j <;> simp +decide [E, hExp44, Q]

private theorem arow3 [CharP A 2] (i : A) (v : (Fin 5 → A)) (g : (Matrix (Fin 2) (Fin 2) A)) (j : Fin 8) :
    H i v g 3 j = hExp44 i v g 3 j := by
  simp only [H, P, N, Z, U, Matrix.mul_assoc]
  simp only [ax03, ax13, ax23, ax33, ax43, ax53, ax63, ax73, ax83]
  fin_cases j <;> simp +decide [E, hExp44, Q]

private theorem arow4 [CharP A 2] (i : A) (v : (Fin 5 → A)) (g : (Matrix (Fin 2) (Fin 2) A)) (j : Fin 8) :
    H i v g 4 j = hExp44 i v g 4 j := by
  simp only [H, P, N, Z, U, Matrix.mul_assoc]
  simp only [ax04, ax13, ax14, ax23, ax24, ax33, ax34, ax43, ax44, ax52, ax53, ax54, ax62, ax63, ax64, ax72, ax73, ax74, ax82, ax83, ax84]
  fin_cases j <;> simp +decide [E, hExp44, Q]
  all_goals ring_nf

private theorem arow5 [CharP A 2] (i : A) (v : (Fin 5 → A)) (g : (Matrix (Fin 2) (Fin 2) A)) (j : Fin 8) :
    H i v g 5 j = hExp44 i v g 5 j := by
  simp only [H, P, N, Z, U, Matrix.mul_assoc]
  simp only [ax05, ax15, ax25, ax35, ax43, ax45, ax53, ax55, ax63, ax65, ax73, ax75, ax82, ax83, ax85]
  fin_cases j <;> simp +decide [E, hExp44, Q]
  all_goals ring_nf

private theorem arow6 [CharP A 2] (i : A) (v : (Fin 5 → A)) (g : (Matrix (Fin 2) (Fin 2) A)) (j : Fin 8) :
    H i v g 6 j = hExp44 i v g 6 j := by
  simp only [H, P, N, Z, U, Matrix.mul_assoc]
  simp only [ax06, ax16, ax23, ax26, ax33, ax36, ax43, ax46, ax53, ax56, ax62, ax63, ax66, ax72, ax73, ax76, ax82, ax83, ax86]
  fin_cases j <;> simp +decide [E, hExp44, Q]
  all_goals ring_nf

private theorem arow7 [CharP A 2] (i : A) (v : (Fin 5 → A)) (g : (Matrix (Fin 2) (Fin 2) A)) (j : Fin 8) :
    H i v g 7 j = hExp44 i v g 7 j := by
  simp only [H, P, N, Z, U, Matrix.mul_assoc]
  simp only [ax07, ax17, ax27, ax33, ax37, ax43, ax47, ax53, ax57, ax63, ax67, ax72, ax73, ax77, ax82, ax83, ax87]
  fin_cases j <;> simp +decide [E, hExp44, Q]
  all_goals ring_nf

theorem hex44 [CharP A 2] (i : A) (v : (Fin 5 → A)) (g : (Matrix (Fin 2) (Fin 2) A)) : H i v g = hExp44 i v g := by
  ext p j
  fin_cases p
  · exact arow0 i v g j
  · exact arow1 i v g j
  · exact arow2 i v g j
  · exact arow3 i v g j
  · exact arow4 i v g j
  · exact arow5 i v g j
  · exact arow6 i v g j
  · exact arow7 i v g j


private theorem prod00 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 0 0 = hExp44 i (v + act i g w) (g*h) 0 0 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod01 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 0 1 = hExp44 i (v + act i g w) (g*h) 0 1 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod02 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A)) (hg : g.det = 1) :
    (hExp44 i v g * hExp44 i w h) 0 2 = hExp44 i (v + act i g w) (g*h) 0 2 := by
  rw [Matrix.det_fin_two] at hg
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ,act,Q]
  grind only

private theorem prod03 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A)) (hg : g.det = 1) :
    (hExp44 i v g * hExp44 i w h) 0 3 = hExp44 i (v + act i g w) (g*h) 0 3 := by
  rw [Matrix.det_fin_two] at hg
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ,act,Q]
  grind only

private theorem prod04 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 0 4 = hExp44 i (v + act i g w) (g*h) 0 4 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ,act,Q]
  grind only

private theorem prod05 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 0 5 = hExp44 i (v + act i g w) (g*h) 0 5 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ,act,Q]
  grind only

private theorem prod06 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 0 6 = hExp44 i (v + act i g w) (g*h) 0 6 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ,act,Q]
  grind only

private theorem prod07 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 0 7 = hExp44 i (v + act i g w) (g*h) 0 7 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ,act,Q]
  grind only

private theorem prod10 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 1 0 = hExp44 i (v + act i g w) (g*h) 1 0 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod11 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 1 1 = hExp44 i (v + act i g w) (g*h) 1 1 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod12 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A)) (hg : g.det = 1) :
    (hExp44 i v g * hExp44 i w h) 1 2 = hExp44 i (v + act i g w) (g*h) 1 2 := by
  rw [Matrix.det_fin_two] at hg
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ,act,Q]
  grind only

private theorem prod13 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A)) (hg : g.det = 1) :
    (hExp44 i v g * hExp44 i w h) 1 3 = hExp44 i (v + act i g w) (g*h) 1 3 := by
  rw [Matrix.det_fin_two] at hg
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ,act,Q]
  grind only

private theorem prod14 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 1 4 = hExp44 i (v + act i g w) (g*h) 1 4 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ,act,Q]
  grind only

private theorem prod15 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 1 5 = hExp44 i (v + act i g w) (g*h) 1 5 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ,act,Q]
  grind only

private theorem prod16 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 1 6 = hExp44 i (v + act i g w) (g*h) 1 6 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ,act,Q]
  grind only

private theorem prod17 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 1 7 = hExp44 i (v + act i g w) (g*h) 1 7 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ,act,Q]
  grind only

private theorem prod20 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 2 0 = hExp44 i (v + act i g w) (g*h) 2 0 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod21 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 2 1 = hExp44 i (v + act i g w) (g*h) 2 1 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod22 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 2 2 = hExp44 i (v + act i g w) (g*h) 2 2 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod23 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 2 3 = hExp44 i (v + act i g w) (g*h) 2 3 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod24 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 2 4 = hExp44 i (v + act i g w) (g*h) 2 4 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod25 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 2 5 = hExp44 i (v + act i g w) (g*h) 2 5 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod26 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 2 6 = hExp44 i (v + act i g w) (g*h) 2 6 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod27 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 2 7 = hExp44 i (v + act i g w) (g*h) 2 7 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod30 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 3 0 = hExp44 i (v + act i g w) (g*h) 3 0 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod31 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 3 1 = hExp44 i (v + act i g w) (g*h) 3 1 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod32 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 3 2 = hExp44 i (v + act i g w) (g*h) 3 2 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod33 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 3 3 = hExp44 i (v + act i g w) (g*h) 3 3 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod34 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 3 4 = hExp44 i (v + act i g w) (g*h) 3 4 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod35 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 3 5 = hExp44 i (v + act i g w) (g*h) 3 5 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod36 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 3 6 = hExp44 i (v + act i g w) (g*h) 3 6 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod37 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 3 7 = hExp44 i (v + act i g w) (g*h) 3 7 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod40 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 4 0 = hExp44 i (v + act i g w) (g*h) 4 0 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod41 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 4 1 = hExp44 i (v + act i g w) (g*h) 4 1 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod42 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A)) (hg : g.det = 1) :
    (hExp44 i v g * hExp44 i w h) 4 2 = hExp44 i (v + act i g w) (g*h) 4 2 := by
  rw [Matrix.det_fin_two] at hg
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ,act,Q]
  grind only

private theorem prod43 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A)) (hg : g.det = 1) :
    (hExp44 i v g * hExp44 i w h) 4 3 = hExp44 i (v + act i g w) (g*h) 4 3 := by
  rw [Matrix.det_fin_two] at hg
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ,act,Q]
  grind only

private theorem prod44 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 4 4 = hExp44 i (v + act i g w) (g*h) 4 4 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod45 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 4 5 = hExp44 i (v + act i g w) (g*h) 4 5 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod46 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 4 6 = hExp44 i (v + act i g w) (g*h) 4 6 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod47 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 4 7 = hExp44 i (v + act i g w) (g*h) 4 7 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod50 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 5 0 = hExp44 i (v + act i g w) (g*h) 5 0 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod51 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 5 1 = hExp44 i (v + act i g w) (g*h) 5 1 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod52 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A)) (hg : g.det = 1) :
    (hExp44 i v g * hExp44 i w h) 5 2 = hExp44 i (v + act i g w) (g*h) 5 2 := by
  rw [Matrix.det_fin_two] at hg
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ,act,Q]
  grind only

private theorem prod53 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A)) (hg : g.det = 1) :
    (hExp44 i v g * hExp44 i w h) 5 3 = hExp44 i (v + act i g w) (g*h) 5 3 := by
  rw [Matrix.det_fin_two] at hg
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ,act,Q]
  grind only

private theorem prod54 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 5 4 = hExp44 i (v + act i g w) (g*h) 5 4 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod55 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 5 5 = hExp44 i (v + act i g w) (g*h) 5 5 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod56 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 5 6 = hExp44 i (v + act i g w) (g*h) 5 6 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod57 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 5 7 = hExp44 i (v + act i g w) (g*h) 5 7 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod60 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 6 0 = hExp44 i (v + act i g w) (g*h) 6 0 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod61 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 6 1 = hExp44 i (v + act i g w) (g*h) 6 1 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod62 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A)) (hg : g.det = 1) :
    (hExp44 i v g * hExp44 i w h) 6 2 = hExp44 i (v + act i g w) (g*h) 6 2 := by
  rw [Matrix.det_fin_two] at hg
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ,act,Q]
  grind only

private theorem prod63 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A)) (hg : g.det = 1) :
    (hExp44 i v g * hExp44 i w h) 6 3 = hExp44 i (v + act i g w) (g*h) 6 3 := by
  rw [Matrix.det_fin_two] at hg
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ,act,Q]
  grind only

private theorem prod64 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 6 4 = hExp44 i (v + act i g w) (g*h) 6 4 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod65 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 6 5 = hExp44 i (v + act i g w) (g*h) 6 5 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod66 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 6 6 = hExp44 i (v + act i g w) (g*h) 6 6 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod67 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 6 7 = hExp44 i (v + act i g w) (g*h) 6 7 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod70 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 7 0 = hExp44 i (v + act i g w) (g*h) 7 0 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod71 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 7 1 = hExp44 i (v + act i g w) (g*h) 7 1 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod72 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A)) (hg : g.det = 1) :
    (hExp44 i v g * hExp44 i w h) 7 2 = hExp44 i (v + act i g w) (g*h) 7 2 := by
  rw [Matrix.det_fin_two] at hg
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ,act,Q]
  grind only

private theorem prod73 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A)) (hg : g.det = 1) :
    (hExp44 i v g * hExp44 i w h) 7 3 = hExp44 i (v + act i g w) (g*h) 7 3 := by
  rw [Matrix.det_fin_two] at hg
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ,act,Q]
  grind only

private theorem prod74 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 7 4 = hExp44 i (v + act i g w) (g*h) 7 4 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod75 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 7 5 = hExp44 i (v + act i g w) (g*h) 7 5 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod76 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 7 6 = hExp44 i (v + act i g w) (g*h) 7 6 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem prod77 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A))  :
    (hExp44 i v g * hExp44 i w h) 7 7 = hExp44 i (v + act i g w) (g*h) 7 7 := by
  simp [hExp44,Matrix.mul_apply, Fin.sum_univ_succ]

theorem fullprod44 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A)) (hg : g.det = 1) :
    hExp44 i v g * hExp44 i w h = hExp44 i (v + act i g w) (g*h) := by
  ext j k
  fin_cases j <;> fin_cases k
  · exact prod00 i v w g h
  · exact prod01 i v w g h
  · exact prod02 i v w g h hg
  · exact prod03 i v w g h hg
  · exact prod04 i v w g h
  · exact prod05 i v w g h
  · exact prod06 i v w g h
  · exact prod07 i v w g h
  · exact prod10 i v w g h
  · exact prod11 i v w g h
  · exact prod12 i v w g h hg
  · exact prod13 i v w g h hg
  · exact prod14 i v w g h
  · exact prod15 i v w g h
  · exact prod16 i v w g h
  · exact prod17 i v w g h
  · exact prod20 i v w g h
  · exact prod21 i v w g h
  · exact prod22 i v w g h
  · exact prod23 i v w g h
  · exact prod24 i v w g h
  · exact prod25 i v w g h
  · exact prod26 i v w g h
  · exact prod27 i v w g h
  · exact prod30 i v w g h
  · exact prod31 i v w g h
  · exact prod32 i v w g h
  · exact prod33 i v w g h
  · exact prod34 i v w g h
  · exact prod35 i v w g h
  · exact prod36 i v w g h
  · exact prod37 i v w g h
  · exact prod40 i v w g h
  · exact prod41 i v w g h
  · exact prod42 i v w g h hg
  · exact prod43 i v w g h hg
  · exact prod44 i v w g h
  · exact prod45 i v w g h
  · exact prod46 i v w g h
  · exact prod47 i v w g h
  · exact prod50 i v w g h
  · exact prod51 i v w g h
  · exact prod52 i v w g h hg
  · exact prod53 i v w g h hg
  · exact prod54 i v w g h
  · exact prod55 i v w g h
  · exact prod56 i v w g h
  · exact prod57 i v w g h
  · exact prod60 i v w g h
  · exact prod61 i v w g h
  · exact prod62 i v w g h hg
  · exact prod63 i v w g h hg
  · exact prod64 i v w g h
  · exact prod65 i v w g h
  · exact prod66 i v w g h
  · exact prod67 i v w g h
  · exact prod70 i v w g h
  · exact prod71 i v w g h
  · exact prod72 i v w g h hg
  · exact prod73 i v w g h hg
  · exact prod74 i v w g h
  · exact prod75 i v w g h
  · exact prod76 i v w g h
  · exact prod77 i v w g h


theorem inj44 (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A)) (hg : g.det = 1)
    (e : hExp44 i v g = hExp44 i w h) : v = w ∧ g = h := by
  have p (j k : Fin 8) := congrArg (fun M : (Matrix (Fin 8) (Fin 8) A) => M j k) e
  have eg : g = h := by
    ext j k
    fin_cases j <;> fin_cases k
    · exact p 0 0
    · exact p 0 1
    · exact p 1 0
    · exact p 1 1
  subst h
  have hu : v 0 = w 0 := p 0 5
  have hx : v 1 = w 1 := p 0 6
  have hv : v 2 = w 2 := p 1 5
  have hy : v 3 = w 3 := p 1 6
  have h1 : g 0 0 * v 4 + g 1 0 * Q i (v 0) (v 1) =
      g 0 0 * w 4 + g 1 0 * Q i (w 0) (w 1) := p 0 2
  have h2 : g 0 1 * v 4 + g 1 1 * Q i (v 0) (v 1) =
      g 0 1 * w 4 + g 1 1 * Q i (w 0) (w 1) := p 0 3
  rw [hu,hx] at h1 h2
  rw [Matrix.det_fin_two] at hg
  refine ⟨?_,rfl⟩
  funext k
  fin_cases k
  · exact hu
  · exact hx
  · exact hv
  · exact hy
  · change v 4 = w 4
    linear_combination g 1 1 * h1 - g 1 0 * h2 - (v 4 - w 4) * hg

def signal44 (i : A) (v : (Fin 5 → A)) : (Matrix (Fin 2) (Fin 2) A) :=
  !![v 4, Q i (v 0) (v 1); Q i (v 2) (v 3), v 4]

theorem signal44_add [CharP A 2] (i : A) (v w : (Fin 5 → A)) :
    signal44 i (v + w) = signal44 i v + signal44 i w := by
  ext p q
  fin_cases p <;> fin_cases q <;> simp [signal44,Q,CharTwo.add_sq] <;> ring

theorem signal44_conj [CharP A 2] (i : A) (w : (Fin 5 → A)) (g : (Matrix (Fin 2) (Fin 2) A)) (hg : g.det = 1) :
    signal44 i (act i g w) = g * signal44 i w * g.adjugate := by
  rw [Matrix.det_fin_two, CharTwo.sub_eq_add] at hg
  have htwo : (2 : A) = 0 := CharTwo.two_eq_zero
  rw [Matrix.adjugate_fin_two]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [signal44,act,Q,CharTwo.add_sq,CharTwo.neg_eq,Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination -(w 4) * hg
  · linear_combination -(g 0 0 * g 0 1 * w 4) * htwo
  · linear_combination -(g 1 0 * g 1 1 * w 4) * htwo
  · linear_combination -(w 4) * hg

theorem dual44 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A)) (hg : g.det = 1) (hh : h.det = 1) :
    (F i v g).det = 1 ∧ F i v g * F i w h = F i (v + act i g w) (g*h) := by
  have _ := hh
  have hf (x : (Fin 5 → A)) (a : (Matrix (Fin 2) (Fin 2) A)) (p q : Fin 2) : (F i x a p q).fst = a p q := by
    simp [F]
  have hs (x : (Fin 5 → A)) (a : (Matrix (Fin 2) (Fin 2) A)) (p q : Fin 2) : (F i x a p q).snd = (signal44 i x * a) p q := by
    simp [F, signal44]
  constructor
  · rw [Matrix.det_fin_two]
    apply TrivSqZeroExt.ext
    · simpa [hf,Matrix.det_fin_two] using hg
    · have htwo : (2 : A) = 0 := CharTwo.two_eq_zero
      simp only [TrivSqZeroExt.snd_sub,DualNumber.snd_mul,hf,hs,TrivSqZeroExt.snd_one]
      simp [signal44, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (v 4 * (g 0 0 * g 1 1 - g 0 1 * g 1 0)) * htwo
  · have heq : g * (signal44 i w * h) + signal44 i v * g * h =
        signal44 i (v + act i g w) * (g * h) := by
      rw [signal44_add, signal44_conj i w g hg, Matrix.add_mul, Matrix.mul_assoc,
        Matrix.mul_assoc (g * signal44 i w) g.adjugate (g * h),
        ← Matrix.mul_assoc g.adjugate g h, Matrix.adjugate_mul, hg, one_smul,
        Matrix.one_mul, Matrix.mul_assoc g (signal44 i w) h, add_comm]
    apply Matrix.ext
    intro p q
    apply TrivSqZeroExt.ext
    · simp [Matrix.mul_apply, Fin.sum_univ_two,hf]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, TrivSqZeroExt.snd_add,DualNumber.snd_mul,hf,hs]
      have hh' := congrArg (fun M : (Matrix (Fin 2) (Fin 2) A) => M p q) heq
      simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two] at hh'
      rw [← hh']
      ring

theorem parts44 (i : A) :
    (∀ u x, P i u x = H i ![u,x,0,0,0] 1) ∧
    (∀ v y, N i v y = H i ![0,0,v,y,0] 1) ∧
    (∀ t, Z t = H i ![0,0,0,0,t] 1) ∧
    (∀ g : (Matrix (Fin 2) (Fin 2) A), E g = H i 0 g) := by
  have hx (r : Fin 4 → ℤ) : X r (0 : A) = 1 := by
    ext p q
    simp [X,Matrix.one_apply]
  have he : E (1 : (Matrix (Fin 2) (Fin 2) A)) = 1 := by
    ext p q
    simp only [E, Matrix.of_apply, Matrix.one_apply]
    split_ifs with h₁ h₂ h₃ h₄ h₅ <;> first | rfl | omega
  have hp : P i 0 0 = 1 := by simp [P,U,hx]
  have hn : N i 0 0 = 1 := by simp [N,U,hx]
  have hz : Z (0 : A) = 1 := hx _
  simp [H,hp,hn,hz,he]

def ga44 (a : Aˣ) (b c : A) : (Matrix (Fin 2) (Fin 2) A) :=
  !![1,0;b,1] * !![(a : A),0;0,(↑(a⁻¹) : A)] * !![1,c;0,1]

def vec44 (i : A) (a : Aˣ) (b u x : A) : (Fin 5 → A) :=
  act i (!![1,0;b,1] * !![(a : A),0;0,(↑(a⁻¹) : A)]) ![u,x,0,0,0]

theorem detga44 (a : Aˣ) (b c : A) : (ga44 a b c).det = 1 := by
  unfold ga44
  rw [Matrix.det_mul, Matrix.det_mul]
  simp [Matrix.det_fin_two]

theorem ga0044 (a : Aˣ) (b c : A) : ga44 a b c 0 0 = (a : A) := by
  simp [ga44, Matrix.mul_apply, Fin.sum_univ_two]

theorem gaInv44 (g : (Matrix (Fin 2) (Fin 2) A)) (hg : g.det = 1) (a : Aˣ) (ha : (a : A) = g 0 0) :
    g = ga44 a (g 1 0 * ↑(a⁻¹)) (↑(a⁻¹) * g 0 1) := by
  let h := ga44 a (g 1 0 * ↑(a⁻¹)) (↑(a⁻¹) * g 0 1)
  have hh := detga44 a (g 1 0 * ↑(a⁻¹)) (↑(a⁻¹) * g 0 1)
  change h.det = 1 at hh
  have h00 : h 0 0 = (a : A) := ga0044 .. 
  have h10 : h 1 0 = g 1 0 := by simp [h, ga44, mul_assoc]
  have h01 : h 0 1 = g 0 1 := by simp [h, ga44, ← mul_assoc]
  rw [Matrix.det_fin_two, h00, h10, h01] at hh
  rw [Matrix.det_fin_two, ← ha] at hg
  have h11 : g 1 1 = h 1 1 := a.isUnit.mul_left_cancel (sub_left_inj.mp (hg.trans hh.symm))
  change g = h
  ext p q
  fin_cases p <;> fin_cases q
  · exact ha.symm.trans h00.symm
  · exact h01.symm
  · exact h10.symm
  · exact h11

theorem vaInv44 (i : A) (a : Aˣ) (b : A) (w : (Fin 5 → A)) :
    ∃ u x v y t : A, w = ![0,0,v,y,t] + vec44 i a b u x := by
  let u := (↑(a⁻¹) : A) * w 0
  let x := (↑(a⁻¹) : A) * w 1
  let r := vec44 i a b u x
  refine ⟨u, x, w 2 - r 2, w 3 - r 3, w 4 - r 4, ?_⟩
  change w = ![0,0,w 2 - r 2,w 3 - r 3,w 4 - r 4] + r
  funext j
  fin_cases j
  · simp [r, vec44, act, Matrix.mul_apply, Fin.sum_univ_two, u, ← mul_assoc]
  · simp [r, vec44, act, Matrix.mul_apply, Fin.sum_univ_two, x, ← mul_assoc]
  all_goals simp

theorem eone44 : E (1 : (Matrix (Fin 2) (Fin 2) A)) = (1 : (Matrix (Fin 8) (Fin 8) A)) := by
  ext p q
  simp only [E, Matrix.of_apply, Matrix.one_apply]
  split_ifs <;> first | rfl | omega

theorem actzero44 (i : A) (g : (Matrix (Fin 2) (Fin 2) A)) : act i g 0 = 0 := by
  funext j
  fin_cases j <;> simp [act, Q]

theorem actz44 (i t : A) (g : (Matrix (Fin 2) (Fin 2) A)) : act i g ![0,0,0,0,t] = ![0,0,0,0,t] := by
  funext j
  fin_cases j <;> simp [act, Q]

theorem zadd44 (v y t : A) :
    (![0,0,v,y,0] : (Fin 5 → A)) + ![0,0,0,0,t] = ![0,0,v,y,t] := by
  funext j
  fin_cases j <;> simp
theorem fact44 (i : A)
    (hm : ∀ (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A)), g.det = 1 → h.det = 1 →
      H i v g * H i w h = H i (v + act i g w) (g*h))
    (hp : ∀ u x, P i u x = H i ![u,x,0,0,0] 1)
    (hn : ∀ v y, N i v y = H i ![0,0,v,y,0] 1)
    (hz : ∀ t, Z t = H i ![0,0,0,0,t] 1)
    (he : ∀ g : (Matrix (Fin 2) (Fin 2) A), E g = H i 0 g)
    (u x b v y c t : A) (a : Aˣ) :
    N i v y * E !![1,0;b,1] * Z t * E !![(a : A),0;0,(↑(a⁻¹) : A)] *
      P i u x * E !![1,c;0,1] =
      H i (![0,0,v,y,t] + vec44 i a b u x) (ga44 a b c) := by
  have hl : (!![1,0;b,1] : (Matrix (Fin 2) (Fin 2) A)).det = 1 := by simp [Matrix.det_fin_two]
  have hr : (!![1,c;0,1] : (Matrix (Fin 2) (Fin 2) A)).det = 1 := by simp [Matrix.det_fin_two]
  have hd : (!![(a : A),0;0,(↑(a⁻¹) : A)] : (Matrix (Fin 2) (Fin 2) A)).det = 1 := by simp [Matrix.det_fin_two]
  have hld : ((!![1,0;b,1] : (Matrix (Fin 2) (Fin 2) A)) * !![(a : A),0;0,(↑(a⁻¹) : A)]).det = 1 := by
    rw [Matrix.det_mul,hl,hd,one_mul]
  rw [hn, he, hz, he, hp, he]
  rw [hm _ _ _ _ Matrix.det_one hl, actzero44, add_zero, one_mul]
  rw [hm _ _ _ _ hl Matrix.det_one, actz44, zadd44, mul_one]
  rw [hm _ _ _ _ hl hd, actzero44, add_zero]
  rw [hm _ _ _ _ hld Matrix.det_one, mul_one]
  rw [hm _ _ _ _ hld hr, actzero44, add_zero]
  rfl

theorem bruhat44 [CharP A 2] (i : A)
    (hm : ∀ (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A)), g.det = 1 → h.det = 1 →
      H i v g * H i w h = H i (v + act i g w) (g*h))
    (hp : ∀ u x, P i u x = H i ![u,x,0,0,0] 1)
    (hn : ∀ v y, N i v y = H i ![0,0,v,y,0] 1)
    (hz : ∀ t, Z t = H i ![0,0,0,0,t] 1)
    (he : ∀ g : (Matrix (Fin 2) (Fin 2) A), E g = H i 0 g)
    : (∀ M : (Matrix (Fin 8) (Fin 8) A), C i M ↔ ∃ (v : (Fin 5 → A)) (g : (Matrix (Fin 2) (Fin 2) A)), g.det = 1 ∧ IsUnit (g 0 0) ∧ M = H i v g) ∧
      (∀ [IsLocalRing A], ∀ (M : (Matrix (Fin 8) (Fin 8) A)),
        (C i M ∨ C i (E !![0,1;1,0] * M)) ↔
          ∃ (v : (Fin 5 → A)) (g : (Matrix (Fin 2) (Fin 2) A)), g.det = 1 ∧ M = H i v g) := by
  have hc : ∀ M : (Matrix (Fin 8) (Fin 8) A), C i M ↔ ∃ (v : (Fin 5 → A)) (g : (Matrix (Fin 2) (Fin 2) A)), g.det = 1 ∧ IsUnit (g 0 0) ∧ M = H i v g := by
    intro M
    constructor
    · rintro ⟨u,x,b,v,y,c,t,a,rfl⟩
      exact ⟨_,_,detga44 a b c, by rw [ga0044]; exact a.isUnit, fact44 i hm hp hn hz he u x b v y c t a⟩
    · rintro ⟨w,g,hg,⟨a,ha⟩,rfl⟩
      obtain ⟨u,x,v,y,t,hw⟩ := vaInv44 i a (g 1 0 * ↑(a⁻¹)) w
      refine ⟨u,x, g 1 0 * ↑(a⁻¹),v,y, ↑(a⁻¹) * g 0 1,t,a,?_⟩
      rw [fact44 i hm hp hn hz he, hw]
      exact congrArg (H i _) (gaInv44 g hg a ha)
  refine ⟨hc,?_⟩
  intro localA M
  let S : (Matrix (Fin 2) (Fin 2) A) := !![0,1;1,0]
  have hs : S.det = 1 := by simp [S, Matrix.det_fin_two, CharTwo.neg_eq]
  have hss : S * S = 1 := by
    ext p q
    fin_cases p <;> fin_cases q <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  have hEE : E S * E S = 1 := by
    rw [he, hm _ _ _ _ hs hs, hss, actzero44, zero_add, ← he, eone44]
  have hSwap (v : (Fin 5 → A)) (g : (Matrix (Fin 2) (Fin 2) A)) (hg : g.det = 1) :
      E S * H i v g = H i (act i S v) (S * g) := by
    rw [he, hm _ _ _ _ hs hg, zero_add]
  rw [hc, hc]
  constructor
  · rintro (⟨v,g,hg,_,rfl⟩ | ⟨v,g,hg,_,h⟩)
    · exact ⟨v,g,hg,rfl⟩
    · refine ⟨act i S v, S*g, by rw [Matrix.det_mul, hs, hg, one_mul],?_⟩
      change E S * M = _ at h
      rw [← hSwap v g hg, ← h, ← mul_assoc, hEE, one_mul]
  · rintro ⟨v,g,hg,rfl⟩
    have hd := hg
    rw [Matrix.det_fin_two, CharTwo.sub_eq_add] at hd
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hd with h|h
    · exact Or.inl ⟨v,g,hg,isUnit_of_mul_isUnit_left h,rfl⟩
    · refine Or.inr ⟨act i S v, S*g, by rw [Matrix.det_mul, hs, hg, one_mul],?_, hSwap v g hg⟩
      simpa [S, Matrix.mul_apply, Fin.sum_univ_two] using (isUnit_of_mul_isUnit_right h)


theorem hmul44 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A)) (hg : g.det = 1) (_hh : h.det = 1) :
    H i v g * H i w h = H i (v + act i g w) (g*h) := by
  rw [hex44,hex44,hex44]
  exact fullprod44 i v w g h hg

theorem hrefl44 [CharP A 2] (i : A) (v w : (Fin 5 → A)) (g h : (Matrix (Fin 2) (Fin 2) A)) (hg : g.det = 1) :
    H i v g = H i w h ↔ v = w ∧ g = h := by
  constructor
  · rw [hex44,hex44]
    exact inj44 i v w g h hg
  · rintro ⟨rfl,rfl⟩
    rfl

end D44


theorem Conjectures.LanglandsBridges.D4ContactRadicalSplitting : (by
  classical
  exact
    ∀ (A : Type) [CommRing A] [CharP A 2] (i : A),
      ∀ W : Fin 8 → Fin 4 → ℤ,
        W = ![![1,0,0,0], ![0,-1,0,0], ![0,1,0,0], ![-1,0,0,0],
              ![0,0,1,0], ![0,0,-1,0], ![0,0,0,1], ![0,0,0,-1]] →
      let G := Matrix (Fin 2) (Fin 2) A
      let D := Matrix (Fin 8) (Fin 8) A
      let X := fun (r : Fin 4 → ℤ) (z : A) =>
        Matrix.of fun (p q : Fin 8) =>
          if p = q then (1 : A) else if W p = W q + r then z else 0
      let E := fun (g : G) =>
        Matrix.of fun (p q : Fin 8) =>
          if p.val < 4 ∧ q.val < 4 ∧ p.val / 2 = q.val / 2 then
            g (if p.val % 2 = 0 then 0 else 1) (if q.val % 2 = 0 then 0 else 1)
          else if p = q then 1 else 0
      let U := fun (r : Fin 4 → ℤ) (u x : A) =>
        X (r + ![0,0,1,0]) u * X (r + ![0,0,0,1]) x *
        X (r - ![0,0,0,1]) x * X (r - ![0,0,1,0]) (i * u)
      let P := U ![1,0,0,0]
      let N := U ![0,-1,0,0]
      let Z := X ![1,-1,0,0]
      let V := Fin 5 → A
      let H := fun (v : V) (g : G) =>
        P (v 0) (v 1) * N (v 2) (v 3) * Z (v 4) * E g
      let C := fun (M : D) =>
        ∃ (u x b v y c t : A) (a : Aˣ),
          M = N v y * E !![1,0;b,1] * Z t * E !![(a : A),0;0,(↑(a⁻¹) : A)] *
            P u x * E !![1,c;0,1]
      let Q := fun (u x : A) => x ^ 2 + i * u ^ 2
      let act := fun (g : G) (v : V) =>
        ![g 0 0 * v 0 + g 0 1 * v 2, g 0 0 * v 1 + g 0 1 * v 3,
          g 1 0 * v 0 + g 1 1 * v 2, g 1 0 * v 1 + g 1 1 * v 3,
          v 4 + g 0 0 * g 1 0 * Q (v 0) (v 1) + g 0 1 * g 1 1 * Q (v 2) (v 3)]
      let F : V → G → Matrix (Fin 2) (Fin 2) (DualNumber A) := fun v g =>
        let T : G := !![v 4, Q (v 0) (v 1); Q (v 2) (v 3), v 4]
        Matrix.of fun (p q : Fin 2) =>
          (TrivSqZeroExt.inl (g p q) : DualNumber A) +
            (TrivSqZeroExt.inr ((T * g) p q) : DualNumber A)
      (∀ (v w : V) (g h : G), g.det = 1 → h.det = 1 →
        (H v g = H w h ↔ v = w ∧ g = h) ∧
        H v g * H w h = H (v + act g w) (g * h) ∧
        (F v g).det = 1 ∧ F v g * F w h = F (v + act g w) (g * h)) ∧
      (∀ (M : D), C M ↔ ∃ (v : V) (g : G), g.det = 1 ∧ IsUnit (g 0 0) ∧ M = H v g) ∧
      (∀ [IsLocalRing A], ∀ (M : D),
        (C M ∨ C (E !![0,1;1,0] * M)) ↔
          ∃ (v : V) (g : G), g.det = 1 ∧ M = H v g)) := by
  intro A _ _ i W hW
  subst W
  intro G D X E U P N Z V H C Q act F
  obtain ⟨hp, hn, hz, he⟩ := D44.parts44 i
  refine ⟨?_, D44.bruhat44 i (D44.hmul44 i) hp hn hz he⟩
  intro v w g h hg hh
  exact ⟨D44.hrefl44 i v w g h hg, D44.hmul44 i v w g h hg hh, D44.dual44 i v w g h hg hh⟩
