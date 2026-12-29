import Mathlib
namespace F42
variable {R : Type} [CommRing R]
def Q := fun (d : (Fin 12 → R)) (v : (Fin 14 → R)) =>
  v 0 * (-(d 11 * v 5) + d 10 * v 7 - d 8 * v 9 - d 9 * v 10 +
    d 7 * v 11 - d 5 * v 12 + d 0 * v 13) +
  v 1 * (-(d 11 * v 3) + d 10 * v 6 - d 9 * v 8 + d 6 * v 9 -
    d 4 * v 11 - (d 0 + d 1) * v 12 - v 13) +
  v 2 * (d 11 * v 2 - d 10 * v 4 - d 8 * v 6 - d 6 * v 7 +
    d 7 * v 8 + d 3 * v 9 + d 4 * v 10 +
    (2 * d 0 + 2 * d 1 + d 2) * v 11 - v 12) +
  v 3 * (d 8 * v 4 - d 3 * v 7 - d 5 * v 8 -
    (d 0 + d 1 + d 2) * v 10 + v 11) +
  v 4 * (d 9 * v 4 + d 6 * v 5 - d 7 * v 6 - d 4 * v 7 +
    (d 1 + d 2) * v 9 + v 11) +
  v 5 * (d 3 * v 6 + (d 0 + 2 * d 1 + d 2) * v 8 - v 10) +
  v 6 * (d 5 * v 6 - d 1 * v 7 - v 9 - v 10) +
  v 7 * (v 7 + v 8)
def B := fun (d : (Fin 12 → R)) (u v : (Fin 14 → R)) => Q d (u + v) - Q d u - Q d v
def e := fun i j : Fin 14 => if i = j then (1 : R) else 0
def col : Fin 12 → Fin 14 := ![1,2,4,6,5,7,8,10,9,11,12,13]
def row : Fin 12 → Fin 14 := ![13,12,11,9,10,8,7,5,6,4,2,1]
def sg (R : Type) [CommRing R] : Fin 12 → R := ![-1,-1,1,-1,-1,1,1,-1,-1,1,-1,-1]
def solve := fun (d : (Fin 12 → R)) (x y : R) (z : (Fin 14 → R)) =>
  (List.ofFn (fun i : Fin 12 => i)).foldl
    (fun v i => Function.update v (col i) (sg R i * (z (row i) - B d v (e (row i)))))
    (fun j : Fin 14 => if j = 0 then x else if j = 3 then y else 0)
def s := fun (d : (Fin 12 → R)) (x y : R) => solve d x y 0
def C := fun (d : (Fin 12 → R)) => Q d (s d 0 1)
def dw : Fin 12 → ℕ := ![1,1,1,2,2,2,3,3,4,4,5,6]
def vw : Fin 14 → ℕ := ![1,2,3,4,4,5,5,6,6,7,7,8,9,10]
def ds := fun (t : R) (d : (Fin 12 → R)) (i : Fin 12) => t ^ dw i * d i
def vs := fun (t : R) (v : (Fin 14 → R)) (i : Fin 14) => t ^ vw i * v i
def cross := fun (u v : (Fin 14 → R)) =>
  2 * u 7 * v 6 + u 8 * v 5 - 2 * u 9 * v 4 - u 10 * v 3 +
  2 * u 11 * v 2 - u 12 * v 1 + u 13 * v 0
def mul := fun (p q : (Fin 14 → R) × R) => (p.1 + q.1, p.2 + q.2 + cross p.1 q.1)
def inv := fun p : (Fin 14 → R) × R => (-p.1, -p.2 + cross p.1 p.1)
def rad := fun (d : (Fin 12 → R)) (p : (Fin 14 → R) × R) => ∀ v : (Fin 14 → R), B d p.1 v = 0
def lift := fun (d : (Fin 12 → R)) (x y w : R) => (s d x y, w)


theorem aB13 (d : (Fin 12 → R)) (v : (Fin 14 → R)) : B d v (e 13) = d 0 * v 0 - v 1 := by
  simp [B, Q, e, Pi.add_apply]
  ring

theorem aB12 (d : (Fin 12 → R)) (v : (Fin 14 → R)) : B d v (e 12) = - d 0 * v 1 - d 1 * v 1 - d 5 * v 0 - v 2 := by
  simp [B, Q, e, Pi.add_apply]
  ring

theorem aB11 (d : (Fin 12 → R)) (v : (Fin 14 → R)) : B d v (e 11) = 2 * d 0 * v 2 + 2 * d 1 * v 2 + d 2 * v 2 - d 4 * v 1 + d 7 * v 0 + v 3 + v 4 := by
  simp [B, Q, e, Pi.add_apply]
  ring

theorem aB9 (d : (Fin 12 → R)) (v : (Fin 14 → R)) : B d v (e 9) = d 1 * v 4 + d 2 * v 4 + d 3 * v 2 + d 6 * v 1 - d 8 * v 0 - v 6 := by
  simp [B, Q, e, Pi.add_apply]
  ring

theorem aB10 (d : (Fin 12 → R)) (v : (Fin 14 → R)) : B d v (e 10) = - d 0 * v 3 - d 1 * v 3 - d 2 * v 3 + d 4 * v 2 - d 9 * v 0 - v 5 - v 6 := by
  simp [B, Q, e, Pi.add_apply]
  ring

theorem aB8 (d : (Fin 12 → R)) (v : (Fin 14 → R)) : B d v (e 8) = d 0 * v 5 + 2 * d 1 * v 5 + d 2 * v 5 - d 5 * v 3 + d 7 * v 2 - d 9 * v 1 + v 7 := by
  simp [B, Q, e, Pi.add_apply]
  ring

theorem aB7 (d : (Fin 12 → R)) (v : (Fin 14 → R)) : B d v (e 7) = - d 1 * v 6 + d 10 * v 0 - d 3 * v 3 - d 4 * v 4 - d 6 * v 2 + 2 * v 7 + v 8 := by
  simp [B, Q, e, Pi.add_apply]
  ring

theorem aB5 (d : (Fin 12 → R)) (v : (Fin 14 → R)) : B d v (e 5) = d 0 * v 8 + 2 * d 1 * v 8 - d 11 * v 0 + d 2 * v 8 + d 3 * v 6 + d 6 * v 4 - v 10 := by
  simp [B, Q, e, Pi.add_apply]
  ring

theorem aB6 (d : (Fin 12 → R)) (v : (Fin 14 → R)) : B d v (e 6) = - d 1 * v 7 + d 10 * v 1 + d 3 * v 5 + 2 * d 5 * v 6 - d 7 * v 4 - d 8 * v 2 - v 10 - v 9 := by
  simp [B, Q, e, Pi.add_apply]
  ring

theorem aB4 (d : (Fin 12 → R)) (v : (Fin 14 → R)) : B d v (e 4) = d 1 * v 9 - d 10 * v 2 + d 2 * v 9 - d 4 * v 7 + d 6 * v 5 - d 7 * v 6 + d 8 * v 3 + 2 * d 9 * v 4 + v 11 := by
  simp [B, Q, e, Pi.add_apply]
  ring

theorem aB2 (d : (Fin 12 → R)) (v : (Fin 14 → R)) : B d v (e 2) = 2 * d 0 * v 11 + 2 * d 1 * v 11 - d 10 * v 4 + 2 * d 11 * v 2 + d 2 * v 11 + d 3 * v 9 + d 4 * v 10 - d 6 * v 7 + d 7 * v 8 - d 8 * v 6 - v 12 := by
  simp [B, Q, e, Pi.add_apply]
  ring

theorem aB1 (d : (Fin 12 → R)) (v : (Fin 14 → R)) : B d v (e 1) = - d 0 * v 12 - d 1 * v 12 + d 10 * v 6 - d 11 * v 3 - d 4 * v 11 + d 6 * v 9 - d 9 * v 8 - v 13 := by
  simp [B, Q, e, Pi.add_apply]
  ring

private def aStep (d : (Fin 12 → R)) (z : (Fin 14 → R)) (v : (Fin 14 → R)) (i : Fin 12) : (Fin 14 → R) :=
  Function.update v (col i) (sg R i * (z (row i) - B d v (e (row i))))
private def aInit (x y : R) : (Fin 14 → R) := fun j => if j = 0 then x else if j = 3 then y else 0

private def aP0 (_d : (Fin 12 → R)) (x y : R) (_z v : (Fin 14 → R)) : Prop :=
  v 0 = x ∧ v 3 = y ∧
  v 1 = 0 ∧
  v 2 = 0 ∧
  v 4 = 0 ∧
  v 6 = 0 ∧
  v 5 = 0 ∧
  v 7 = 0 ∧
  v 8 = 0 ∧
  v 10 = 0 ∧
  v 9 = 0 ∧
  v 11 = 0 ∧
  v 12 = 0 ∧
  v 13 = 0
private def aP1 (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) : Prop :=
  v 0 = x ∧ v 3 = y ∧
  B d v (e 13) = z 13 ∧
  v 2 = 0 ∧
  v 4 = 0 ∧
  v 6 = 0 ∧
  v 5 = 0 ∧
  v 7 = 0 ∧
  v 8 = 0 ∧
  v 10 = 0 ∧
  v 9 = 0 ∧
  v 11 = 0 ∧
  v 12 = 0 ∧
  v 13 = 0
private def aP2 (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) : Prop :=
  v 0 = x ∧ v 3 = y ∧
  B d v (e 13) = z 13 ∧
  B d v (e 12) = z 12 ∧
  v 4 = 0 ∧
  v 6 = 0 ∧
  v 5 = 0 ∧
  v 7 = 0 ∧
  v 8 = 0 ∧
  v 10 = 0 ∧
  v 9 = 0 ∧
  v 11 = 0 ∧
  v 12 = 0 ∧
  v 13 = 0
private def aP3 (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) : Prop :=
  v 0 = x ∧ v 3 = y ∧
  B d v (e 13) = z 13 ∧
  B d v (e 12) = z 12 ∧
  B d v (e 11) = z 11 ∧
  v 6 = 0 ∧
  v 5 = 0 ∧
  v 7 = 0 ∧
  v 8 = 0 ∧
  v 10 = 0 ∧
  v 9 = 0 ∧
  v 11 = 0 ∧
  v 12 = 0 ∧
  v 13 = 0
private def aP4 (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) : Prop :=
  v 0 = x ∧ v 3 = y ∧
  B d v (e 13) = z 13 ∧
  B d v (e 12) = z 12 ∧
  B d v (e 11) = z 11 ∧
  B d v (e 9) = z 9 ∧
  v 5 = 0 ∧
  v 7 = 0 ∧
  v 8 = 0 ∧
  v 10 = 0 ∧
  v 9 = 0 ∧
  v 11 = 0 ∧
  v 12 = 0 ∧
  v 13 = 0
private def aP5 (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) : Prop :=
  v 0 = x ∧ v 3 = y ∧
  B d v (e 13) = z 13 ∧
  B d v (e 12) = z 12 ∧
  B d v (e 11) = z 11 ∧
  B d v (e 9) = z 9 ∧
  B d v (e 10) = z 10 ∧
  v 7 = 0 ∧
  v 8 = 0 ∧
  v 10 = 0 ∧
  v 9 = 0 ∧
  v 11 = 0 ∧
  v 12 = 0 ∧
  v 13 = 0
private def aP6 (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) : Prop :=
  v 0 = x ∧ v 3 = y ∧
  B d v (e 13) = z 13 ∧
  B d v (e 12) = z 12 ∧
  B d v (e 11) = z 11 ∧
  B d v (e 9) = z 9 ∧
  B d v (e 10) = z 10 ∧
  B d v (e 8) = z 8 ∧
  v 8 = 0 ∧
  v 10 = 0 ∧
  v 9 = 0 ∧
  v 11 = 0 ∧
  v 12 = 0 ∧
  v 13 = 0
private def aP7 (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) : Prop :=
  v 0 = x ∧ v 3 = y ∧
  B d v (e 13) = z 13 ∧
  B d v (e 12) = z 12 ∧
  B d v (e 11) = z 11 ∧
  B d v (e 9) = z 9 ∧
  B d v (e 10) = z 10 ∧
  B d v (e 8) = z 8 ∧
  B d v (e 7) = z 7 ∧
  v 10 = 0 ∧
  v 9 = 0 ∧
  v 11 = 0 ∧
  v 12 = 0 ∧
  v 13 = 0
private def aP8 (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) : Prop :=
  v 0 = x ∧ v 3 = y ∧
  B d v (e 13) = z 13 ∧
  B d v (e 12) = z 12 ∧
  B d v (e 11) = z 11 ∧
  B d v (e 9) = z 9 ∧
  B d v (e 10) = z 10 ∧
  B d v (e 8) = z 8 ∧
  B d v (e 7) = z 7 ∧
  B d v (e 5) = z 5 ∧
  v 9 = 0 ∧
  v 11 = 0 ∧
  v 12 = 0 ∧
  v 13 = 0
private def aP9 (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) : Prop :=
  v 0 = x ∧ v 3 = y ∧
  B d v (e 13) = z 13 ∧
  B d v (e 12) = z 12 ∧
  B d v (e 11) = z 11 ∧
  B d v (e 9) = z 9 ∧
  B d v (e 10) = z 10 ∧
  B d v (e 8) = z 8 ∧
  B d v (e 7) = z 7 ∧
  B d v (e 5) = z 5 ∧
  B d v (e 6) = z 6 ∧
  v 11 = 0 ∧
  v 12 = 0 ∧
  v 13 = 0
private def aP10 (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) : Prop :=
  v 0 = x ∧ v 3 = y ∧
  B d v (e 13) = z 13 ∧
  B d v (e 12) = z 12 ∧
  B d v (e 11) = z 11 ∧
  B d v (e 9) = z 9 ∧
  B d v (e 10) = z 10 ∧
  B d v (e 8) = z 8 ∧
  B d v (e 7) = z 7 ∧
  B d v (e 5) = z 5 ∧
  B d v (e 6) = z 6 ∧
  B d v (e 4) = z 4 ∧
  v 12 = 0 ∧
  v 13 = 0
private def aP11 (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) : Prop :=
  v 0 = x ∧ v 3 = y ∧
  B d v (e 13) = z 13 ∧
  B d v (e 12) = z 12 ∧
  B d v (e 11) = z 11 ∧
  B d v (e 9) = z 9 ∧
  B d v (e 10) = z 10 ∧
  B d v (e 8) = z 8 ∧
  B d v (e 7) = z 7 ∧
  B d v (e 5) = z 5 ∧
  B d v (e 6) = z 6 ∧
  B d v (e 4) = z 4 ∧
  B d v (e 2) = z 2 ∧
  v 13 = 0
private def aP12 (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) : Prop :=
  v 0 = x ∧ v 3 = y ∧
  B d v (e 13) = z 13 ∧
  B d v (e 12) = z 12 ∧
  B d v (e 11) = z 11 ∧
  B d v (e 9) = z 9 ∧
  B d v (e 10) = z 10 ∧
  B d v (e 8) = z 8 ∧
  B d v (e 7) = z 7 ∧
  B d v (e 5) = z 5 ∧
  B d v (e 6) = z 6 ∧
  B d v (e 4) = z 4 ∧
  B d v (e 2) = z 2 ∧
  B d v (e 1) = z 1
private theorem a0 (d : (Fin 12 → R)) (x y : R) (z : (Fin 14 → R)) : aP0 d x y z (aInit x y) := by
  simp [aP0, aInit]

private theorem a1 (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) (h : aP0 d x y z v) :
    aP1 d x y z (aStep d z v 0) := by
  change aP1 d x y z (Function.update v 1 ((-1 : R) * (z 13 - B d v (e 13))))
  simp only [aP0, aP1, aB13] at h ⊢
  rcases h with ⟨h0,h3,h1,h2,h4,h6,h5,h7,h8,h10,h9,h11,h12,h13⟩
  simp [Function.update, h1, -neg_mul]
  repeat' first | assumption | apply And.intro | ring1

private theorem a2 (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) (h : aP1 d x y z v) :
    aP2 d x y z (aStep d z v 1) := by
  change aP2 d x y z (Function.update v 2 ((-1 : R) * (z 12 - B d v (e 12))))
  simp only [aP1, aP2, aB13, aB12] at h ⊢
  rcases h with ⟨h0,h3,h1,h2,h4,h6,h5,h7,h8,h10,h9,h11,h12,h13⟩
  simp [Function.update, h2, -neg_mul]
  repeat' first | assumption | apply And.intro | ring1

private theorem a3 (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) (h : aP2 d x y z v) :
    aP3 d x y z (aStep d z v 2) := by
  change aP3 d x y z (Function.update v 4 ((1 : R) * (z 11 - B d v (e 11))))
  simp only [aP2, aP3, aB13, aB12, aB11] at h ⊢
  rcases h with ⟨h0,h3,h1,h2,h4,h6,h5,h7,h8,h10,h9,h11,h12,h13⟩
  simp [Function.update, h4, -neg_mul]
  repeat' first | assumption | apply And.intro

private theorem a4 (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) (h : aP3 d x y z v) :
    aP4 d x y z (aStep d z v 3) := by
  change aP4 d x y z (Function.update v 6 ((-1 : R) * (z 9 - B d v (e 9))))
  simp only [aP3, aP4, aB13, aB12, aB11, aB9] at h ⊢
  rcases h with ⟨h0,h3,h1,h2,h4,h6,h5,h7,h8,h10,h9,h11,h12,h13⟩
  simp [Function.update, h6, -neg_mul]
  repeat' first | assumption | apply And.intro | ring1

private theorem a5 (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) (h : aP4 d x y z v) :
    aP5 d x y z (aStep d z v 4) := by
  change aP5 d x y z (Function.update v 5 ((-1 : R) * (z 10 - B d v (e 10))))
  simp only [aP4, aP5, aB13, aB12, aB11, aB9, aB10] at h ⊢
  rcases h with ⟨h0,h3,h1,h2,h4,h6,h5,h7,h8,h10,h9,h11,h12,h13⟩
  simp [Function.update, h5, -neg_mul]
  repeat' first | assumption | apply And.intro | ring1

private theorem a6 (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) (h : aP5 d x y z v) :
    aP6 d x y z (aStep d z v 5) := by
  change aP6 d x y z (Function.update v 7 ((1 : R) * (z 8 - B d v (e 8))))
  simp only [aP5, aP6, aB13, aB12, aB11, aB9, aB10, aB8] at h ⊢
  rcases h with ⟨h0,h3,h1,h2,h4,h6,h5,h7,h8,h10,h9,h11,h12,h13⟩
  simp [Function.update, h7, -neg_mul]
  repeat' first | assumption | apply And.intro

private theorem a7 (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) (h : aP6 d x y z v) :
    aP7 d x y z (aStep d z v 6) := by
  change aP7 d x y z (Function.update v 8 ((1 : R) * (z 7 - B d v (e 7))))
  simp only [aP6, aP7, aB13, aB12, aB11, aB9, aB10, aB8, aB7] at h ⊢
  rcases h with ⟨h0,h3,h1,h2,h4,h6,h5,h7,h8,h10,h9,h11,h12,h13⟩
  simp [Function.update, h8, -neg_mul]
  repeat' first | assumption | apply And.intro

private theorem a8 (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) (h : aP7 d x y z v) :
    aP8 d x y z (aStep d z v 7) := by
  change aP8 d x y z (Function.update v 10 ((-1 : R) * (z 5 - B d v (e 5))))
  simp only [aP7, aP8, aB13, aB12, aB11, aB9, aB10, aB8, aB7, aB5] at h ⊢
  rcases h with ⟨h0,h3,h1,h2,h4,h6,h5,h7,h8,h10,h9,h11,h12,h13⟩
  simp [Function.update, h10, -neg_mul]
  repeat' first | assumption | apply And.intro | ring1

private theorem a9 (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) (h : aP8 d x y z v) :
    aP9 d x y z (aStep d z v 8) := by
  change aP9 d x y z (Function.update v 9 ((-1 : R) * (z 6 - B d v (e 6))))
  simp only [aP8, aP9, aB13, aB12, aB11, aB9, aB10, aB8, aB7, aB5, aB6] at h ⊢
  rcases h with ⟨h0,h3,h1,h2,h4,h6,h5,h7,h8,h10,h9,h11,h12,h13⟩
  simp [Function.update, h9, -neg_mul]
  repeat' first | assumption | apply And.intro | ring1

private theorem a10 (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) (h : aP9 d x y z v) :
    aP10 d x y z (aStep d z v 9) := by
  change aP10 d x y z (Function.update v 11 ((1 : R) * (z 4 - B d v (e 4))))
  simp only [aP9, aP10, aB13, aB12, aB11, aB9, aB10, aB8, aB7, aB5, aB6, aB4] at h ⊢
  rcases h with ⟨h0,h3,h1,h2,h4,h6,h5,h7,h8,h10,h9,h11,h12,h13⟩
  simp [Function.update, h11, -neg_mul]
  repeat' first | assumption | apply And.intro

private theorem a11 (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) (h : aP10 d x y z v) :
    aP11 d x y z (aStep d z v 10) := by
  change aP11 d x y z (Function.update v 12 ((-1 : R) * (z 2 - B d v (e 2))))
  simp only [aP10, aP11, aB13, aB12, aB11, aB9, aB10, aB8, aB7, aB5, aB6, aB4, aB2] at h ⊢
  rcases h with ⟨h0,h3,h1,h2,h4,h6,h5,h7,h8,h10,h9,h11,h12,h13⟩
  simp [Function.update, h12, -neg_mul]
  repeat' first | assumption | apply And.intro | ring1

private theorem a12 (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) (h : aP11 d x y z v) :
    aP12 d x y z (aStep d z v 11) := by
  change aP12 d x y z (Function.update v 13 ((-1 : R) * (z 1 - B d v (e 1))))
  simp only [aP11, aP12, aB13, aB12, aB11, aB9, aB10, aB8, aB7, aB5, aB6, aB4, aB2, aB1] at h ⊢
  rcases h with ⟨h0,h3,h1,h2,h4,h6,h5,h7,h8,h10,h9,h11,h12,h13⟩
  simp [Function.update, h13, -neg_mul]
  repeat' first | assumption | apply And.intro | ring1

private theorem aSolved (d : (Fin 12 → R)) (x y : R) (z : (Fin 14 → R)) : aP12 d x y z (solve d x y z) := by
  have h0 := a0 d x y z
  have h1 := a1 d x y z _ h0
  have h2 := a2 d x y z _ h1
  have h3 := a3 d x y z _ h2
  have h4 := a4 d x y z _ h3
  have h5 := a5 d x y z _ h4
  have h6 := a6 d x y z _ h5
  have h7 := a7 d x y z _ h6
  have h8 := a8 d x y z _ h7
  have h9 := a9 d x y z _ h8
  have h10 := a10 d x y z _ h9
  have h11 := a11 d x y z _ h10
  have h12 := a12 d x y z _ h11
  exact h12
private theorem aUnique (d : (Fin 12 → R)) (x y : R) (z v w : (Fin 14 → R)) (hv : aP12 d x y z v)
    (hw : aP12 d x y z w) : v = w := by
  rcases hv with ⟨v0,v3,v1,v2,v4,v6,v5,v7,v8,v10,v9,v11,v12,v13⟩
  rcases hw with ⟨w0,w3,w1,w2,w4,w6,w5,w7,w8,w10,w9,w11,w12,w13⟩
  have h0 := v0.trans w0.symm
  have h3 := v3.trans w3.symm
  have h1 : v 1 = w 1 := by
    have hh := v1.trans w1.symm
    rw [aB13, aB13, h0] at hh
    linear_combination -hh
  have h2 : v 2 = w 2 := by
    have hh := v2.trans w2.symm
    rw [aB12, aB12, h0, h1] at hh
    linear_combination -hh
  have h4 : v 4 = w 4 := by
    have hh := v4.trans w4.symm
    rw [aB11, aB11, h0, h3, h1, h2] at hh
    linear_combination hh
  have h6 : v 6 = w 6 := by
    have hh := v6.trans w6.symm
    rw [aB9, aB9, h0, h1, h2, h4] at hh
    linear_combination -hh
  have h5 : v 5 = w 5 := by
    have hh := v5.trans w5.symm
    rw [aB10, aB10, h0, h3, h2, h6] at hh
    linear_combination -hh
  have h7 : v 7 = w 7 := by
    have hh := v7.trans w7.symm
    rw [aB8, aB8, h3, h1, h2, h5] at hh
    linear_combination hh
  have h8 : v 8 = w 8 := by
    have hh := v8.trans w8.symm
    rw [aB7, aB7, h0, h3, h2, h4, h6, h7] at hh
    linear_combination hh
  have h10 : v 10 = w 10 := by
    have hh := v10.trans w10.symm
    rw [aB5, aB5, h0, h4, h6, h8] at hh
    linear_combination -hh
  have h9 : v 9 = w 9 := by
    have hh := v9.trans w9.symm
    rw [aB6, aB6, h1, h2, h4, h6, h5, h7, h10] at hh
    linear_combination -hh
  have h11 : v 11 = w 11 := by
    have hh := v11.trans w11.symm
    rw [aB4, aB4, h3, h2, h4, h6, h5, h7, h9] at hh
    linear_combination hh
  have h12 : v 12 = w 12 := by
    have hh := v12.trans w12.symm
    rw [aB2, aB2, h2, h4, h6, h7, h8, h10, h9, h11] at hh
    linear_combination -hh
  have h13 : v 13 = w 13 := by
    have hh := v13.trans w13.symm
    rw [aB1, aB1, h3, h6, h8, h9, h11, h12] at hh
    linear_combination -hh
  funext i
  fin_cases i <;> assumption
theorem solve_iff (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)) :
    (v 0 = x ∧ v 3 = y ∧ (∀ i : Fin 14, i ≠ 0 → i ≠ 3 → B d v (e i) = z i)) ↔
      v = solve d x y z := by
  constructor
  · rintro ⟨h0,h3,h⟩
    apply aUnique d x y z v _ _ (aSolved d x y z)
    exact ⟨h0, h3, h 13 (by decide) (by decide),
       h 12 (by decide) (by decide),
       h 11 (by decide) (by decide),
       h 9 (by decide) (by decide),
       h 10 (by decide) (by decide),
       h 8 (by decide) (by decide),
       h 7 (by decide) (by decide),
       h 5 (by decide) (by decide),
       h 6 (by decide) (by decide),
       h 4 (by decide) (by decide),
       h 2 (by decide) (by decide),
       h 1 (by decide) (by decide)⟩
  · rintro rfl
    rcases aSolved d x y z with ⟨h0,h3,h13,h12,h11,h9,h10,h8,h7,h5,h6,h4,h2,h1⟩
    refine ⟨h0, h3, ?_⟩
    intro i hi hj
    fin_cases i <;> first | assumption | exact (hi rfl).elim | exact (hj rfl).elim

def reduced42 (d : (Fin 12 → R)) (x y : R) : R :=
  let a := d 0 * x
  let b := -d 0 * a - d 1 * a - d 5 * x
  let c := -2 * d 0 * b - 2 * d 1 * b - d 2 * b + d 4 * a - d 7 * x - y
  let f := d 1 * c + d 2 * c + d 3 * b + d 6 * a - d 8 * x
  let g := -d 0 * y - d 1 * y - d 2 * y + d 4 * b - d 9 * x - f
  let h := -d 0 * g - 2 * d 1 * g - d 2 * g + d 5 * y - d 7 * b + d 9 * a
  Q d ![x,a,b,y,c,g,f,h,0,0,0,0,0,0]

private def aTrunc (v : (Fin 14 → R)) : (Fin 14 → R) :=
  ![v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, 0, 0, 0, 0, 0, 0]

private theorem aTruncQ (d : (Fin 12 → R)) (v : (Fin 14 → R))
    (h8 : B d v (e 8) = 0) (h9 : B d v (e 9) = 0) (h10 : B d v (e 10) = 0)
    (h11 : B d v (e 11) = 0) (h12 : B d v (e 12) = 0) (h13 : B d v (e 13) = 0) :
    Q d v = Q d (aTrunc v) := by
  rw [aB8] at h8
  rw [aB9] at h9
  rw [aB10] at h10
  rw [aB11] at h11
  rw [aB12] at h12
  rw [aB13] at h13
  simp [Q, aTrunc]
  linear_combination v 8 * h8 + v 9 * h9 + v 10 * h10 + v 11 * h11 + v 12 * h12 + v 13 * h13

private theorem aTruncEq (d : (Fin 12 → R)) (x y : R) (v : (Fin 14 → R))
    (hv : v 0 = x ∧ v 3 = y ∧ ∀ i : Fin 14, i ≠ 0 → i ≠ 3 → B d v (e i) = 0) :
    Q d v = reduced42 d x y := by
  obtain ⟨h0,h3,h⟩ := hv
  have h8 := h 8 (by decide) (by decide)
  have h9 := h 9 (by decide) (by decide)
  have h10 := h 10 (by decide) (by decide)
  have h11 := h 11 (by decide) (by decide)
  have h12 := h 12 (by decide) (by decide)
  have h13 := h 13 (by decide) (by decide)
  rw [aTruncQ d v h8 h9 h10 h11 h12 h13, ← h0, ← h3]
  rw [aB8] at h8
  rw [aB9] at h9
  rw [aB10] at h10
  rw [aB11] at h11
  rw [aB12] at h12
  rw [aB13] at h13
  have ha := sub_eq_zero.mp h13
  have hb := sub_eq_zero.mp h12
  have hc : -2 * d 0 * v 2 - 2 * d 1 * v 2 - d 2 * v 2 + d 4 * v 1 - d 7 * v 0 - v 3 = v 4 := by
    linear_combination -h11
  have hf := sub_eq_zero.mp h9
  have hg : -d 0 * v 3 - d 1 * v 3 - d 2 * v 3 + d 4 * v 2 - d 9 * v 0 - v 6 = v 5 := by
    linear_combination h10
  have hh : -d 0 * v 5 - 2 * d 1 * v 5 - d 2 * v 5 + d 5 * v 3 - d 7 * v 2 + d 9 * v 1 = v 7 := by
    linear_combination -h8
  dsimp only [reduced42]
  rw [ha, hb, hc, hf, hg, hh]
  rfl

theorem red42 (d : (Fin 12 → R)) (x y : R) : Q d (s d x y) = reduced42 d x y := by
  exact aTruncEq d x y _ ((solve_iff d x y 0 (s d x y)).mpr rfl)

theorem blinear42 (d : (Fin 12 → R)) (u : (Fin 14 → R)) : ∃ L : (Fin 14 → R) →ₗ[R] R, ∀ v, L v = B d u v := by
  have h (x : R) (v w : (Fin 14 → R)) : B d u (x • v + w) = x * B d u v + B d u w := by
    simp only [B, Q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h0 : B d u 0 = 0 := by simp [B,Q]
  exact ⟨{
      toFun := B d u
      map_add' := fun v w => by simpa only [one_smul,one_mul] using h 1 v w
      map_smul' := fun x v => by
        simpa only [add_zero,h0,smul_eq_mul,RingHom.id_apply] using h x v 0
    }, fun _ => rfl⟩

theorem split42 (hs : ∀ (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)),
    (v 0 = x ∧ v 3 = y ∧ (∀ i : Fin 14, i ≠ 0 → i ≠ 3 → B d v (e i) = z i)) ↔
    v = solve d x y z) (d : (Fin 12 → R)) (v : (Fin 14 → R)) :
    Q d v = Q d (v - s d (v 0) (v 3)) + Q d (s d (v 0) (v 3)) := by
  let u := s d (v 0) (v 3)
  let w := v - u
  obtain ⟨h₀,h₃,h⟩ := (hs d (v 0) (v 3) 0 u).mpr rfl
  have hw : w = ∑ i : Fin 14, w i • e i := by
    ext j
    simp [Finset.sum_apply,e]
  obtain ⟨L,hL⟩ := blinear42 d u
  have hz : B d u w = 0 := by
    rw [← hL,hw,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,hL]
    by_cases hi : i = 0
    · subst i
      simp only [w, Pi.sub_apply, h₀, sub_self, zero_smul]
    by_cases hj : i = 3
    · subst i
      simp only [w, Pi.sub_apply, h₃, sub_self, zero_smul]
    rw [h i hi hj,Pi.zero_apply,smul_zero]
  have hw' : u + w = v := add_sub_cancel _ _
  rw [B,hw',sub_eq_zero,sub_eq_iff_eq_add] at hz
  exact hz

theorem rad42 (hs : ∀ (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)),
    (v 0 = x ∧ v 3 = y ∧ (∀ i : Fin 14, i ≠ 0 → i ≠ 3 → B d v (e i) = z i)) ↔
    v = solve d x y z) (d : (Fin 12 → R)) (hx : ∀ x y : R, ∀ v : (Fin 14 → R), B d (s d x y) v = 0) :
    (∀ p : (Fin 14 → R) × R, rad d p ↔ p = lift d (p.1 0) (p.1 3) p.2) ∧
    rad d (0, 0) ∧
    (∀ p : (Fin 14 → R) × R, rad d p → rad d (inv p)) ∧
    (∀ p q : (Fin 14 → R) × R, rad d p → rad d q → rad d (mul p q)) := by
  have comm (u v : (Fin 14 → R)) : B d u v = B d v u := by
    simp only [B,add_comm u v]
    abel
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨u,t⟩
    constructor
    · intro hu
      exact Prod.ext ((hs d (u 0) (u 3) 0 u).mp ⟨rfl,rfl,fun i _ _ => hu (e i)⟩) rfl
    · intro he
      have e' : u = s d (u 0) (u 3) := congrArg Prod.fst he
      change ∀ v, B d u v = 0
      rw [e']
      exact hx _ _
  · intro v
    change B d 0 v = 0
    simp [B,Q]
  · intro p hp v
    obtain ⟨L,hL⟩ := blinear42 d v
    change B d (-p.1) v = 0
    rw [comm, ← hL, map_neg, hL, comm, hp v, neg_zero]
  · intro p q hp hq v
    obtain ⟨L,hL⟩ := blinear42 d v
    change B d (p.1 + q.1) v = 0
    rw [comm, ← hL, map_add, hL, hL, comm v p.1, comm v q.1, hp v, hq v, add_zero]

theorem polar42 (hs : ∀ (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)),
    (v 0 = x ∧ v 3 = y ∧ (∀ i : Fin 14, i ≠ 0 → i ≠ 3 → B d v (e i) = z i)) ↔
    v = solve d x y z) (d : (Fin 12 → R)) (hz : ∀ x y : R, Q d (s d x y) = 0)
    (x y : R) (v : (Fin 14 → R)) : B d (s d x y) v = 0 := by
  have comm (u w : (Fin 14 → R)) : B d u w = B d w u := by
    simp only [B,add_comm u w]
    abel
  let u := s d x y
  let w := s d (v 0) (v 3)
  obtain ⟨h₀,h₃,hu⟩ := (hs d x y 0 u).mpr rfl
  obtain ⟨hw₀,hw₃,hw⟩ := (hs d (v 0) (v 3) 0 w).mpr rfl
  have hsum : u + w = s d ((u + v) 0) ((u + v) 3) := by
    apply (hs d _ _ 0 (u + w)).mp
    refine ⟨by rw [Pi.add_apply,hw₀,Pi.add_apply], by rw [Pi.add_apply,hw₃,Pi.add_apply], ?_⟩
    intro i hi hj
    obtain ⟨L,hL⟩ := blinear42 d (e i)
    rw [comm, ← hL, map_add, hL, hL, comm (e i) u, comm (e i) w,
      hu i hi hj, hw i hi hj, Pi.zero_apply, add_zero]
  have hcancel : u + v - (u + w) = v - w := by abel
  have ha := split42 hs d (u + v)
  rw [hz,add_zero,← hsum,hcancel] at ha
  have hb := split42 hs d v
  rw [hz,add_zero] at hb
  change Q d (u + v) - Q d (s d x y) - Q d v = 0
  rw [ha,hz,sub_zero,hb]
  exact sub_self _

theorem scB42_0 (d : (Fin 12 → R)) (v : (Fin 14 → R)) :
    B d v (e 0) = d 0*v 13 + d 10*v 7 - d 11*v 5 - d 5*v 12 + d 7*v 11 - d 8*v 9 - d 9*v 10 := by
  simp [B, Q, e]
  ring

theorem scP42_0 (d : (Fin 12 → R)) (v : (Fin 14 → R)) (t : R) :
    B (ds t d) (vs t v) (e 0) = t ^ (12 - vw 0) * B d v (e 0) := by
  rw [scB42_0, scB42_0]
  norm_num [ds, vs, dw, vw]
  ring

theorem scB42_1 (d : (Fin 12 → R)) (v : (Fin 14 → R)) :
    B d v (e 1) = d 10*v 6 - d 11*v 3 - d 4*v 11 + d 6*v 9 - d 9*v 8 - v 12*(d 0 + d 1) - v 13 := by
  simp [B, Q, e]
  ring

theorem scP42_1 (d : (Fin 12 → R)) (v : (Fin 14 → R)) (t : R) :
    B (ds t d) (vs t v) (e 1) = t ^ (12 - vw 1) * B d v (e 1) := by
  rw [scB42_1, scB42_1]
  norm_num [ds, vs, dw, vw]
  ring

theorem scB42_2 (d : (Fin 12 → R)) (v : (Fin 14 → R)) :
    B d v (e 2) = -d 10*v 4 + 2*d 11*v 2 + d 3*v 9 + d 4*v 10 - d 6*v 7 + d 7*v 8 - d 8*v 6 + v 11*(2*d 0 + 2*d 1 + d 2) - v 12 := by
  simp [B, Q, e]
  ring

theorem scP42_2 (d : (Fin 12 → R)) (v : (Fin 14 → R)) (t : R) :
    B (ds t d) (vs t v) (e 2) = t ^ (12 - vw 2) * B d v (e 2) := by
  rw [scB42_2, scB42_2]
  norm_num [ds, vs, dw, vw]
  ring

theorem scB42_3 (d : (Fin 12 → R)) (v : (Fin 14 → R)) :
    B d v (e 3) = -d 11*v 1 - d 3*v 7 - d 5*v 8 + d 8*v 4 - v 10*(d 0 + d 1 + d 2) + v 11 := by
  simp [B, Q, e]
  ring

theorem scP42_3 (d : (Fin 12 → R)) (v : (Fin 14 → R)) (t : R) :
    B (ds t d) (vs t v) (e 3) = t ^ (12 - vw 3) * B d v (e 3) := by
  rw [scB42_3, scB42_3]
  norm_num [ds, vs, dw, vw]
  ring

theorem scB42_4 (d : (Fin 12 → R)) (v : (Fin 14 → R)) :
    B d v (e 4) = -d 10*v 2 - d 4*v 7 + d 6*v 5 - d 7*v 6 + d 8*v 3 + 2*d 9*v 4 + v 11 + v 9*(d 1 + d 2) := by
  simp [B, Q, e]
  ring

theorem scP42_4 (d : (Fin 12 → R)) (v : (Fin 14 → R)) (t : R) :
    B (ds t d) (vs t v) (e 4) = t ^ (12 - vw 4) * B d v (e 4) := by
  rw [scB42_4, scB42_4]
  norm_num [ds, vs, dw, vw]
  ring

theorem scB42_5 (d : (Fin 12 → R)) (v : (Fin 14 → R)) :
    B d v (e 5) = -d 11*v 0 + d 3*v 6 + d 6*v 4 - v 10 + v 8*(d 0 + 2*d 1 + d 2) := by
  simp [B, Q, e]
  ring

theorem scP42_5 (d : (Fin 12 → R)) (v : (Fin 14 → R)) (t : R) :
    B (ds t d) (vs t v) (e 5) = t ^ (12 - vw 5) * B d v (e 5) := by
  rw [scB42_5, scB42_5]
  norm_num [ds, vs, dw, vw]
  ring

theorem scB42_6 (d : (Fin 12 → R)) (v : (Fin 14 → R)) :
    B d v (e 6) = -d 1*v 7 + d 10*v 1 + d 3*v 5 + 2*d 5*v 6 - d 7*v 4 - d 8*v 2 - v 10 - v 9 := by
  simp [B, Q, e]
  ring

theorem scP42_6 (d : (Fin 12 → R)) (v : (Fin 14 → R)) (t : R) :
    B (ds t d) (vs t v) (e 6) = t ^ (12 - vw 6) * B d v (e 6) := by
  rw [scB42_6, scB42_6]
  norm_num [ds, vs, dw, vw]
  ring

theorem scB42_7 (d : (Fin 12 → R)) (v : (Fin 14 → R)) :
    B d v (e 7) = -d 1*v 6 + d 10*v 0 - d 3*v 3 - d 4*v 4 - d 6*v 2 + 2*v 7 + v 8 := by
  simp [B, Q, e]
  ring

theorem scP42_7 (d : (Fin 12 → R)) (v : (Fin 14 → R)) (t : R) :
    B (ds t d) (vs t v) (e 7) = t ^ (12 - vw 7) * B d v (e 7) := by
  rw [scB42_7, scB42_7]
  norm_num [ds, vs, dw, vw]
  ring

theorem scB42_8 (d : (Fin 12 → R)) (v : (Fin 14 → R)) :
    B d v (e 8) = -d 5*v 3 + d 7*v 2 - d 9*v 1 + v 5*(d 0 + 2*d 1 + d 2) + v 7 := by
  simp [B, Q, e]
  ring

theorem scP42_8 (d : (Fin 12 → R)) (v : (Fin 14 → R)) (t : R) :
    B (ds t d) (vs t v) (e 8) = t ^ (12 - vw 8) * B d v (e 8) := by
  rw [scB42_8, scB42_8]
  norm_num [ds, vs, dw, vw]
  ring

theorem scB42_9 (d : (Fin 12 → R)) (v : (Fin 14 → R)) :
    B d v (e 9) = d 3*v 2 + d 6*v 1 - d 8*v 0 + v 4*(d 1 + d 2) - v 6 := by
  simp [B, Q, e]
  ring

theorem scP42_9 (d : (Fin 12 → R)) (v : (Fin 14 → R)) (t : R) :
    B (ds t d) (vs t v) (e 9) = t ^ (12 - vw 9) * B d v (e 9) := by
  rw [scB42_9, scB42_9]
  norm_num [ds, vs, dw, vw]
  ring

theorem scB42_10 (d : (Fin 12 → R)) (v : (Fin 14 → R)) :
    B d v (e 10) = d 4*v 2 - d 9*v 0 + v 3*(-d 0 - d 1 - d 2) - v 5 - v 6 := by
  simp [B, Q, e]
  ring

theorem scP42_10 (d : (Fin 12 → R)) (v : (Fin 14 → R)) (t : R) :
    B (ds t d) (vs t v) (e 10) = t ^ (12 - vw 10) * B d v (e 10) := by
  rw [scB42_10, scB42_10]
  norm_num [ds, vs, dw, vw]
  ring

theorem scB42_11 (d : (Fin 12 → R)) (v : (Fin 14 → R)) :
    B d v (e 11) = -d 4*v 1 + d 7*v 0 + v 2*(2*d 0 + 2*d 1 + d 2) + v 3 + v 4 := by
  simp [B, Q, e]
  ring

theorem scP42_11 (d : (Fin 12 → R)) (v : (Fin 14 → R)) (t : R) :
    B (ds t d) (vs t v) (e 11) = t ^ (12 - vw 11) * B d v (e 11) := by
  rw [scB42_11, scB42_11]
  norm_num [ds, vs, dw, vw]
  ring

theorem scB42_12 (d : (Fin 12 → R)) (v : (Fin 14 → R)) :
    B d v (e 12) = -d 5*v 0 + v 1*(-d 0 - d 1) - v 2 := by
  simp [B, Q, e]
  ring

theorem scP42_12 (d : (Fin 12 → R)) (v : (Fin 14 → R)) (t : R) :
    B (ds t d) (vs t v) (e 12) = t ^ (12 - vw 12) * B d v (e 12) := by
  rw [scB42_12, scB42_12]
  norm_num [ds, vs, dw, vw]
  ring

theorem scB42_13 (d : (Fin 12 → R)) (v : (Fin 14 → R)) :
    B d v (e 13) = d 0*v 0 - v 1 := by
  simp [B, Q, e]
  ring

theorem scP42_13 (d : (Fin 12 → R)) (v : (Fin 14 → R)) (t : R) :
    B (ds t d) (vs t v) (e 13) = t ^ (12 - vw 13) * B d v (e 13) := by
  rw [scB42_13, scB42_13]
  norm_num [ds, vs, dw, vw]
  ring

theorem scalePolar42 (d : (Fin 12 → R)) (v : (Fin 14 → R)) (t : R) (i : Fin 14) :
    B (ds t d) (vs t v) (e i) = t ^ (12 - vw i) * B d v (e i) := by
  fin_cases i
  · exact scP42_0 d v t
  · exact scP42_1 d v t
  · exact scP42_2 d v t
  · exact scP42_3 d v t
  · exact scP42_4 d v t
  · exact scP42_5 d v t
  · exact scP42_6 d v t
  · exact scP42_7 d v t
  · exact scP42_8 d v t
  · exact scP42_9 d v t
  · exact scP42_10 d v t
  · exact scP42_11 d v t
  · exact scP42_12 d v t
  · exact scP42_13 d v t

theorem scale42
    (hs : ∀ (d : (Fin 12 → R)) (x y : R) (z v : (Fin 14 → R)),
      (v 0 = x ∧ v 3 = y ∧ (∀ i : Fin 14, i ≠ 0 → i ≠ 3 → B d v (e i) = z i)) ↔
        v = solve d x y z)
    (d : (Fin 12 → R)) (t x y w : R) :
    lift (ds t d) (t * x) (t ^ 4 * y) (t ^ 11 * w) =
      (vs t (s d x y), t ^ 11 * w) := by
  obtain ⟨h₀, h₃, hB⟩ := (hs d x y 0 (s d x y)).mpr rfl
  refine Prod.ext ?_ rfl
  change s (ds t d) (t * x) (t ^ 4 * y) = vs t (s d x y)
  symm
  apply (hs _ _ _ 0 _).mp
  refine ⟨?_, ?_, ?_⟩
  · change t ^ 1 * s d x y 0 = _
    rw [pow_one, h₀]
  · change t ^ 4 * s d x y 3 = _
    rw [h₃]
  · intro i hi0 hi3
    rw [scalePolar42, hB i hi0 hi3, Pi.zero_apply, mul_zero]

def pk42 (a b c u w p g r t j h l : R) : (Fin 12 → R) :=
  ![a,c,b-c,u,w,p-a*(a+c),g,(2*a+c+b)*p+w*a-r,t-u*p+g*a,j-b*r-w*p-p^2+t,h,l]

def coef42 (d : (Fin 12 → R)) : R :=
  let p := d 5 + d 0 * (d 0 + d 1)
  let r := (2 * d 0 + d 1 + (d 1 + d 2)) * p + d 4 * d 0 - d 7
  let t := d 8 + d 3 * p - d 6 * d 0
  (d 1 + d 2) * r + d 4 * p + d 9 + p ^ 2 - t

theorem packed42 (a b c u w p g r t h l x y : R) :
    reduced42 (pk42 a b c u w p g r t 0 h l) x y = 0 := by
  simp [reduced42, pk42, Q]
  ring

theorem correct42 (d : (Fin 12 → R)) : reduced42 d 0 1 = coef42 d := by
  simp [reduced42,Q,coef42]
  ring

theorem update42 (d : (Fin 12 → R)) (t : R) :
    coef42 (Function.update d 9 t) = coef42 (Function.update d 9 0) + t := by
  simp [coef42]
  ring

theorem wt42 (d : (Fin 12 → R)) (t : R) :
    coef42 (ds t d) = t ^ 4 * coef42 d := by
  simp [coef42,ds,dw]
  ring

theorem vanish42 (d : (Fin 12 → R)) (hc : coef42 d = 0) (x y : R) : reduced42 d x y = 0 := by
  let p := d 5 + d 0 * (d 0 + d 1)
  let r := (2 * d 0 + d 1 + (d 1 + d 2)) * p + d 4 * d 0 - d 7
  let t := d 8 + d 3 * p - d 6 * d 0
  have eq : pk42 (d 0) (d 1+d 2) (d 1) (d 3) (d 4) p (d 6) r t (coef42 d) (d 10) (d 11) = d := by
    funext i
    fin_cases i <;> simp [pk42,coef42,p,r,t] <;> ring
  rw [hc] at eq
  rw [← eq]
  apply packed42
theorem coef_eq42 (d : (Fin 12 → R)) : C d = coef42 d :=
  (red42 d 0 1).trans (correct42 d)

theorem package42 (d : (Fin 12 → R)) :

        (∀ (x y : R) (z v : (Fin 14 → R)),
          ((v 0 = x ∧ v 3 = y ∧ (∀ i : Fin 14, i ≠ 0 → i ≠ 3 → B d v (e i) = z i)) ↔
            v = solve d x y z)) ∧
        (∀ v : (Fin 14 → R), Q d v = Q d (v - s d (v 0) (v 3)) + Q d (s d (v 0) (v 3))) ∧
        (∀ t : R, C (Function.update d 9 t) = C (Function.update d 9 0) + t) ∧
        (∀ t : R, C (ds t d) = t ^ 4 * C d) ∧
        (∀ t x y w : R, lift (ds t d) (t * x) (t ^ 4 * y) (t ^ 11 * w) =
          (vs t (s d x y), t ^ 11 * w)) ∧
        (C d = 0 →
          (∀ x y : R, Q d (s d x y) = 0) ∧
          (∀ p : (Fin 14 → R) × R, rad d p ↔ p = lift d (p.1 0) (p.1 3) p.2) ∧
          rad d (0, 0) ∧
          (∀ p : (Fin 14 → R) × R, rad d p → rad d (inv p)) ∧
          (∀ p q : (Fin 14 → R) × R, rad d p → rad d q → rad d (mul p q))) := by
  refine ⟨F42.solve_iff d, F42.split42 F42.solve_iff d, ?_, ?_,
    F42.scale42 F42.solve_iff d, ?_⟩
  · intro t
    exact (F42.coef_eq42 _).trans ((F42.update42 d t).trans
      (congrArg (fun z => z + t) (F42.coef_eq42 _).symm))
  · intro t
    exact (F42.coef_eq42 _).trans ((F42.wt42 d t).trans
      (congrArg (fun z => t ^ 4 * z) (F42.coef_eq42 _).symm))
  · intro hc
    have h : F42.coef42 d = 0 := (F42.coef_eq42 d).symm.trans hc
    have hz : ∀ x y : R, F42.Q d (F42.s d x y) = 0 :=
      fun x y => (F42.red42 d x y).trans (F42.vanish42 d h x y)
    exact ⟨hz, F42.rad42 F42.solve_iff d (F42.polar42 F42.solve_iff d hz)⟩

end F42

theorem Conjectures.LanglandsBridges.F4ContactQuadraticSplitting : (by
  classical
  exact
    ∀ (R : Type) [CommRing R],
      let V := Fin 14 → R
      let D := Fin 12 → R
      let Q := fun (d : D) (v : V) =>
        v 0 * (-(d 11 * v 5) + d 10 * v 7 - d 8 * v 9 - d 9 * v 10 +
          d 7 * v 11 - d 5 * v 12 + d 0 * v 13) +
        v 1 * (-(d 11 * v 3) + d 10 * v 6 - d 9 * v 8 + d 6 * v 9 -
          d 4 * v 11 - (d 0 + d 1) * v 12 - v 13) +
        v 2 * (d 11 * v 2 - d 10 * v 4 - d 8 * v 6 - d 6 * v 7 +
          d 7 * v 8 + d 3 * v 9 + d 4 * v 10 +
          (2 * d 0 + 2 * d 1 + d 2) * v 11 - v 12) +
        v 3 * (d 8 * v 4 - d 3 * v 7 - d 5 * v 8 -
          (d 0 + d 1 + d 2) * v 10 + v 11) +
        v 4 * (d 9 * v 4 + d 6 * v 5 - d 7 * v 6 - d 4 * v 7 +
          (d 1 + d 2) * v 9 + v 11) +
        v 5 * (d 3 * v 6 + (d 0 + 2 * d 1 + d 2) * v 8 - v 10) +
        v 6 * (d 5 * v 6 - d 1 * v 7 - v 9 - v 10) +
        v 7 * (v 7 + v 8)
      let B := fun d (u v : V) => Q d (u + v) - Q d u - Q d v
      let e := fun i j : Fin 14 => if i = j then (1 : R) else 0
      let col : Fin 12 → Fin 14 := ![1,2,4,6,5,7,8,10,9,11,12,13]
      let row : Fin 12 → Fin 14 := ![13,12,11,9,10,8,7,5,6,4,2,1]
      let sg : Fin 12 → R := ![-1,-1,1,-1,-1,1,1,-1,-1,1,-1,-1]
      let solve := fun (d : D) (x y : R) (z : V) =>
        (List.ofFn (fun i : Fin 12 => i)).foldl
          (fun v i => Function.update v (col i) (sg i * (z (row i) - B d v (e (row i)))))
          (fun j : Fin 14 => if j = 0 then x else if j = 3 then y else 0)
      let s := fun (d : D) (x y : R) => solve d x y 0
      let C := fun d => Q d (s d 0 1)
      let dw : Fin 12 → ℕ := ![1,1,1,2,2,2,3,3,4,4,5,6]
      let vw : Fin 14 → ℕ := ![1,2,3,4,4,5,5,6,6,7,7,8,9,10]
      let ds := fun (t : R) (d : D) (i : Fin 12) => t ^ dw i * d i
      let vs := fun (t : R) (v : V) (i : Fin 14) => t ^ vw i * v i
      let cross := fun (u v : V) =>
        2 * u 7 * v 6 + u 8 * v 5 - 2 * u 9 * v 4 - u 10 * v 3 +
        2 * u 11 * v 2 - u 12 * v 1 + u 13 * v 0
      let mul := fun (p q : V × R) => (p.1 + q.1, p.2 + q.2 + cross p.1 q.1)
      let inv := fun p : V × R => (-p.1, -p.2 + cross p.1 p.1)
      let rad := fun (d : D) (p : V × R) => ∀ v : V, B d p.1 v = 0
      let lift := fun (d : D) (x y w : R) => (s d x y, w)
      ∀ d : D,
        (∀ (x y : R) (z v : V),
          ((v 0 = x ∧ v 3 = y ∧ (∀ i : Fin 14, i ≠ 0 → i ≠ 3 → B d v (e i) = z i)) ↔
            v = solve d x y z)) ∧
        (∀ v : V, Q d v = Q d (v - s d (v 0) (v 3)) + Q d (s d (v 0) (v 3))) ∧
        (∀ t : R, C (Function.update d 9 t) = C (Function.update d 9 0) + t) ∧
        (∀ t : R, C (ds t d) = t ^ 4 * C d) ∧
        (∀ t x y w : R, lift (ds t d) (t * x) (t ^ 4 * y) (t ^ 11 * w) =
          (vs t (s d x y), t ^ 11 * w)) ∧
        (C d = 0 →
          (∀ x y : R, Q d (s d x y) = 0) ∧
          (∀ p : V × R, rad d p ↔ p = lift d (p.1 0) (p.1 3) p.2) ∧
          rad d (0, 0) ∧
          (∀ p : V × R, rad d p → rad d (inv p)) ∧
          (∀ p q : V × R, rad d p → rad d q → rad d (mul p q)))) := by
  intro R _ V D Q B e col row sg solve s C dw vw ds vs cross mul inv rad lift
  have he : solve = F42.solve (R := R) := by
    unfold solve F42.solve
    rfl
  have h := F42.package42 (R := R)
  dsimp only [F42.lift, F42.rad, F42.inv, F42.mul, F42.cross, F42.vs, F42.ds, F42.vw,
    F42.dw, F42.C, F42.s, F42.e, F42.B, F42.Q] at h
  dsimp only [lift, rad, inv, mul, cross, vs, ds, vw, dw, C, s, e, B, Q]
  rw [he]
  exact h
