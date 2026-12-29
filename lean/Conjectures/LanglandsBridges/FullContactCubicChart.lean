import Mathlib

open MvPolynomial Finset
namespace FCC
noncomputable section
private abbrev L := Fin 6 → ℤ
private def th : L := ![3,2,2,1,2,1]
private def e (i j : Fin 6) : ℤ := if j = i then 1 else 0
private def flip (a : L) : L := ![a 0,a 1,a 4,a 5,a 2,a 3]
private def B (a b : L) := (∑ i, a i * b i) -
  a 0 * b 1 - a 0 * b 2 - a 2 * b 3 - a 0 * b 4 - a 4 * b 5
private def dot (a b : L) := (a 0*b 0 + (a 1*b 1 + (a 2*b 2 + (a 3*b 3 + (a 4*b 4 + a 5*b 5))))) -
  a 0 * b 1 - a 0 * b 2 - a 2 * b 3 - a 0 * b 4 - a 4 * b 5
set_option maxHeartbeats 2000000 in
private theorem dotB (a b : L) : dot a b = B a b := by
  simp [dot, B, Fin.sum_univ_succ]
private def eq6 (a b : L) : Bool :=
  a 0 == b 0 && a 1 == b 1 && a 2 == b 2 && a 3 == b 3 && a 4 == b 4 && a 5 == b 5
set_option maxHeartbeats 2000000 in
private theorem eq6_iff (a b : L) : eq6 a b = true ↔ a = b := by
  simp only [eq6, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩
    funext i
    fin_cases i <;> assumption
  · rintro rfl
    simp
variable {A : Type} [CommRing A]
private def step (p : (Fin 6 → A) × (L → A)) (x : L × A) :=
  let a := x.1
  let z := x.2
  let h := ∑ i, ((B a (e i) + B (e i) a : ℤ) : A) * p.1 i
  ((fun i : Fin 6 => p.1 i - z * p.2 (-a) * (a i : A)),
   (fun b : L => if B b b = 1 then p.2 b +
     (if b = a then z ^ 2 * p.2 (-a) - z * h else 0) +
     (if B (b - a) (b - a) = 1 then
       (if B a (b - a) % 2 = 0 then z else -z) * p.2 (b - a)
      else 0) else 0))
private def val : Option A → A
  | none => 0
  | some x => x
private def plus : Option A → Option A → Option A
  | none, y => y
  | some x, none => some x
  | some x, some y => some (x+y)
private def minus : Option A → Option A → Option A
  | x, none => x
  | none, some y => some (-y)
  | some x, some y => some (x-y)
private def times (x : A) : Option A → Option A
  | none => none
  | some y => some (x*y)
set_option maxHeartbeats 2000000 in
private theorem vp (x y : Option A) : val (plus x y) = val x + val y := by
  cases x <;> cases y <;> simp [val,plus]
set_option maxHeartbeats 2000000 in
private theorem vm (x y : Option A) : val (minus x y) = val x - val y := by
  cases x <;> cases y <;> simp [val,minus]
set_option maxHeartbeats 2000000 in
private theorem vt (x : A) (y : Option A) : val (times x y) = x * val y := by
  cases y <;> simp [val,times]
private abbrev V (A : Type) := (Fin 6 → Option A) × (L → Option A)
private def out (p : V A) := ((fun i => val (p.1 i)), (fun b => val (p.2 b)))
private def calcStep (p : V A) (x : L × A) : V A :=
  let a := x.1
  let z := x.2
  let f := fun i => times ((dot a (e i) + dot (e i) a : ℤ) : A) (p.1 i)
  let h := plus (f 0) (plus (f 1) (plus (f 2) (plus (f 3) (plus (f 4) (f 5)))))
  ((fun i => minus (p.1 i) (times (a i : A) (times z (p.2 (-a))))),
   (fun b => if dot b b = 1 then plus (plus (p.2 b)
     (if eq6 b a then minus (times (z^2) (p.2 (-a))) (times z h) else none))
     (if dot (b-a) (b-a) = 1 then times
       (if dot a (b-a) % 2 = 0 then z else -z) (p.2 (b-a)) else none) else none))
set_option maxHeartbeats 2000000 in
private theorem out_step (p : V A) (x : L × A) :
    out (calcStep p x) = step (out p) x := by
  apply Prod.ext <;> funext i
  · simp only [out,calcStep,step,vm,vt,mul_comm]
  · simp only [out,calcStep,step,dotB,eq6_iff,apply_ite val,vp,vm,vt,Fin.sum_univ_succ,
      Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
set_option maxHeartbeats 2000000 in
private theorem out_fold (w : List (L × A)) (p : V A) :
    out (w.foldl calcStep p) = w.foldl step (out p) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih => rw [List.foldl_cons,List.foldl_cons,ih,out_step]

private def beta : Fin 24 → L := ![![0,0,0,1,0,0],
  ![0,0,1,0,0,0],
  ![1,0,0,0,0,0],
  ![0,0,1,1,0,0],
  ![1,0,0,0,1,0],
  ![1,0,1,1,0,0],
  ![1,0,1,0,1,0],
  ![1,0,1,0,1,1],
  ![1,0,1,1,1,1],
  ![0,1,0,0,0,0],
  ![1,1,0,0,0,0],
  ![1,1,1,0,0,0],
  ![1,1,1,0,1,0],
  ![1,1,1,1,0,0],
  ![2,1,1,0,1,0],
  ![1,1,1,1,1,0],
  ![2,1,1,1,1,0],
  ![1,1,1,1,1,1],
  ![2,1,2,1,1,0],
  ![2,1,1,1,1,1],
  ![2,1,2,1,1,1],
  ![2,1,2,1,2,1],
  ![3,1,2,1,2,1],
  ![3,2,2,1,2,1]]
private def word (v : Fin 15 → A) :=
  (List.ofFn (fun i : Fin 15 => i)).flatMap (fun i =>
    let a := beta (Fin.natAdd 9 i)
    if flip a = a then [(a,v i)] else [(a,v i),(flip a,v i)])
private def run (v : Fin 15 → A) : V A :=
  [(![3,2,2,1,2,1], v 14),
   (![3,1,2,1,2,1], v 13),
   (![2,1,2,1,2,1], v 12),
   (![2,1,1,1,2,1], v 11),
   (![2,1,2,1,1,1], v 11),
   (![2,1,1,1,1,1], v 10),
   (![2,1,1,0,2,1], v 9),
   (![2,1,2,1,1,0], v 9),
   (![1,1,1,1,1,1], v 8),
   (![2,1,1,0,1,1], v 7),
   (![2,1,1,1,1,0], v 7),
   (![1,1,1,0,1,1], v 6),
   (![1,1,1,1,1,0], v 6),
   (![2,1,1,0,1,0], v 5),
   (![1,1,0,0,1,1], v 4),
   (![1,1,1,1,0,0], v 4),
   (![1,1,1,0,1,0], v 3),
   (![1,1,0,0,1,0], v 2),
   (![1,1,1,0,0,0], v 2),
   (![1,1,0,0,0,0], v 1),
   (![0,1,0,0,0,0], v 0)].foldl calcStep
    ((fun _ => none), fun b => if eq6 b (-th) then some 1 else none)
set_option maxHeartbeats 2000000 in
private theorem out_run (v : Fin 15 → A) : out (run v) =
    (word v).reverse.foldl step (0, fun b => if b = -th then 1 else 0) := by
  unfold run
  rw [out_fold]
  congr 1
  apply Prod.ext
  · rfl
  · funext b
    simp only [out,eq6_iff,apply_ite val]
    rfl
set_option maxHeartbeats 2000000 in
private theorem coord0 (v : Fin 15 → A) :
    (out (run v)).1 0 = -v 1 * v 12 - v 10 * v 3 + 2 * v 11 * v 2 - 3 * v 14 - 2 * v 4 * v 9 + 2 * v 5 * v 8 + 2 * v 6 * v 7 := by
  change (((((((((((-(((3 : ℤ) : A) * (v 14 * (1 : A)))) - (((1 : ℤ) : A) * (v 6 * ((-v 7) * (1 : A))))) - (((1 : ℤ) : A) * (v 6 * ((-v 7) * (1 : A))))) - (((2 : ℤ) : A) * (v 5 * ((-v 8) * (1 : A))))) - (((1 : ℤ) : A) * (v 4 * (v 9 * (1 : A))))) - (((1 : ℤ) : A) * (v 4 * (v 9 * (1 : A))))) - (((1 : ℤ) : A) * (v 3 * (v 10 * (1 : A))))) - (((1 : ℤ) : A) * (v 2 * ((-v 11) * (1 : A))))) - (((1 : ℤ) : A) * (v 2 * ((-v 11) * (1 : A))))) - (((1 : ℤ) : A) * (v 1 * (v 12 * (1 : A))))) - (((0 : ℤ) : A) * (v 0 * ((-v 13) * (1 : A))))) = _
  push_cast; ring
set_option maxHeartbeats 2000000 in
private theorem coord1 (v : Fin 15 → A) :
    (out (run v)).1 1 = v 0 * v 13 - v 1 * v 12 - v 10 * v 3 + 2 * v 11 * v 2 - 2 * v 14 - 2 * v 4 * v 9 + v 5 * v 8 + 2 * v 6 * v 7 := by
  change (((((((((((-(((2 : ℤ) : A) * (v 14 * (1 : A)))) - (((1 : ℤ) : A) * (v 6 * ((-v 7) * (1 : A))))) - (((1 : ℤ) : A) * (v 6 * ((-v 7) * (1 : A))))) - (((1 : ℤ) : A) * (v 5 * ((-v 8) * (1 : A))))) - (((1 : ℤ) : A) * (v 4 * (v 9 * (1 : A))))) - (((1 : ℤ) : A) * (v 4 * (v 9 * (1 : A))))) - (((1 : ℤ) : A) * (v 3 * (v 10 * (1 : A))))) - (((1 : ℤ) : A) * (v 2 * ((-v 11) * (1 : A))))) - (((1 : ℤ) : A) * (v 2 * ((-v 11) * (1 : A))))) - (((1 : ℤ) : A) * (v 1 * (v 12 * (1 : A))))) - (((1 : ℤ) : A) * (v 0 * ((-v 13) * (1 : A))))) = _
  push_cast; ring
set_option maxHeartbeats 2000000 in
private theorem coord2 (v : Fin 15 → A) :
    (out (run v)).1 2 = -v 10 * v 3 + v 11 * v 2 - 2 * v 14 - v 4 * v 9 + v 5 * v 8 + 2 * v 6 * v 7 := by
  change (((((((((((-(((2 : ℤ) : A) * (v 14 * (1 : A)))) - (((1 : ℤ) : A) * (v 6 * ((-v 7) * (1 : A))))) - (((1 : ℤ) : A) * (v 6 * ((-v 7) * (1 : A))))) - (((1 : ℤ) : A) * (v 5 * ((-v 8) * (1 : A))))) - (((0 : ℤ) : A) * (v 4 * (v 9 * (1 : A))))) - (((1 : ℤ) : A) * (v 4 * (v 9 * (1 : A))))) - (((1 : ℤ) : A) * (v 3 * (v 10 * (1 : A))))) - (((0 : ℤ) : A) * (v 2 * ((-v 11) * (1 : A))))) - (((1 : ℤ) : A) * (v 2 * ((-v 11) * (1 : A))))) - (((0 : ℤ) : A) * (v 1 * (v 12 * (1 : A))))) - (((0 : ℤ) : A) * (v 0 * ((-v 13) * (1 : A))))) = _
  push_cast; ring
set_option maxHeartbeats 2000000 in
private theorem coord3 (v : Fin 15 → A) :
    (out (run v)).1 3 = -v 14 - v 4 * v 9 + v 6 * v 7 := by
  change (((((((((((-(((1 : ℤ) : A) * (v 14 * (1 : A)))) - (((0 : ℤ) : A) * (v 6 * ((-v 7) * (1 : A))))) - (((1 : ℤ) : A) * (v 6 * ((-v 7) * (1 : A))))) - (((0 : ℤ) : A) * (v 5 * ((-v 8) * (1 : A))))) - (((0 : ℤ) : A) * (v 4 * (v 9 * (1 : A))))) - (((1 : ℤ) : A) * (v 4 * (v 9 * (1 : A))))) - (((0 : ℤ) : A) * (v 3 * (v 10 * (1 : A))))) - (((0 : ℤ) : A) * (v 2 * ((-v 11) * (1 : A))))) - (((0 : ℤ) : A) * (v 2 * ((-v 11) * (1 : A))))) - (((0 : ℤ) : A) * (v 1 * (v 12 * (1 : A))))) - (((0 : ℤ) : A) * (v 0 * ((-v 13) * (1 : A))))) = _
  push_cast; ring
set_option maxHeartbeats 2000000 in
private theorem coord4 (v : Fin 15 → A) :
    (out (run v)).2 (e 0) = -v 1 * v 13 - v 10 * v 5 + v 7 ^ 2 := by
  change ((((-v 7) * ((-v 7) * (1 : A))) + ((-v 5) * (v 10 * (1 : A)))) + (v 1 * ((-v 13) * (1 : A)))) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord5 (v : Fin 15 → A) :
    (out (run v)).2 (e 1) = -v 0 ^ 2 * v 13 + v 0 * v 1 * v 12 + v 0 * v 10 * v 3 - 2 * v 0 * v 11 * v 2 + v 0 * v 14 + 2 * v 0 * v 4 * v 9 - 2 * v 0 * v 6 * v 7 + v 1 * v 3 * v 8 - v 1 * v 6 ^ 2 - v 2 ^ 2 * v 8 + 2 * v 2 * v 4 * v 6 - v 3 * v 4 ^ 2 := by
  change ((((((-v 3) * ((-v 4) * ((-v 4) * (1 : A)))) + ((-v 2) * ((-v 4) * (v 6 * (1 : A))))) + ((-v 2) * (((-v 4) * (v 6 * (1 : A))) + ((-v 2) * ((-v 8) * (1 : A)))))) + ((-v 1) * ((v 6 * (v 6 * (1 : A))) + (v 3 * ((-v 8) * (1 : A)))))) + (((v 0 ^ 2) * ((-v 13) * (1 : A))) - (v 0 * ((((-1 : ℤ) : A) * ((((((((((-(((3 : ℤ) : A) * (v 14 * (1 : A)))) - (((1 : ℤ) : A) * (v 6 * ((-v 7) * (1 : A))))) - (((1 : ℤ) : A) * (v 6 * ((-v 7) * (1 : A))))) - (((2 : ℤ) : A) * (v 5 * ((-v 8) * (1 : A))))) - (((1 : ℤ) : A) * (v 4 * (v 9 * (1 : A))))) - (((1 : ℤ) : A) * (v 4 * (v 9 * (1 : A))))) - (((1 : ℤ) : A) * (v 3 * (v 10 * (1 : A))))) - (((1 : ℤ) : A) * (v 2 * ((-v 11) * (1 : A))))) - (((1 : ℤ) : A) * (v 2 * ((-v 11) * (1 : A))))) - (((1 : ℤ) : A) * (v 1 * (v 12 * (1 : A)))))) + ((((2 : ℤ) : A) * ((((((((((-(((2 : ℤ) : A) * (v 14 * (1 : A)))) - (((1 : ℤ) : A) * (v 6 * ((-v 7) * (1 : A))))) - (((1 : ℤ) : A) * (v 6 * ((-v 7) * (1 : A))))) - (((1 : ℤ) : A) * (v 5 * ((-v 8) * (1 : A))))) - (((1 : ℤ) : A) * (v 4 * (v 9 * (1 : A))))) - (((1 : ℤ) : A) * (v 4 * (v 9 * (1 : A))))) - (((1 : ℤ) : A) * (v 3 * (v 10 * (1 : A))))) - (((1 : ℤ) : A) * (v 2 * ((-v 11) * (1 : A))))) - (((1 : ℤ) : A) * (v 2 * ((-v 11) * (1 : A))))) - (((1 : ℤ) : A) * (v 1 * (v 12 * (1 : A)))))) + ((((0 : ℤ) : A) * ((((((((((-(((2 : ℤ) : A) * (v 14 * (1 : A)))) - (((1 : ℤ) : A) * (v 6 * ((-v 7) * (1 : A))))) - (((1 : ℤ) : A) * (v 6 * ((-v 7) * (1 : A))))) - (((1 : ℤ) : A) * (v 5 * ((-v 8) * (1 : A))))) - (((0 : ℤ) : A) * (v 4 * (v 9 * (1 : A))))) - (((1 : ℤ) : A) * (v 4 * (v 9 * (1 : A))))) - (((1 : ℤ) : A) * (v 3 * (v 10 * (1 : A))))) - (((0 : ℤ) : A) * (v 2 * ((-v 11) * (1 : A))))) - (((1 : ℤ) : A) * (v 2 * ((-v 11) * (1 : A))))) - (((0 : ℤ) : A) * (v 1 * (v 12 * (1 : A)))))) + ((((0 : ℤ) : A) * ((((((((((-(((1 : ℤ) : A) * (v 14 * (1 : A)))) - (((0 : ℤ) : A) * (v 6 * ((-v 7) * (1 : A))))) - (((1 : ℤ) : A) * (v 6 * ((-v 7) * (1 : A))))) - (((0 : ℤ) : A) * (v 5 * ((-v 8) * (1 : A))))) - (((0 : ℤ) : A) * (v 4 * (v 9 * (1 : A))))) - (((1 : ℤ) : A) * (v 4 * (v 9 * (1 : A))))) - (((0 : ℤ) : A) * (v 3 * (v 10 * (1 : A))))) - (((0 : ℤ) : A) * (v 2 * ((-v 11) * (1 : A))))) - (((0 : ℤ) : A) * (v 2 * ((-v 11) * (1 : A))))) - (((0 : ℤ) : A) * (v 1 * (v 12 * (1 : A)))))) + ((((0 : ℤ) : A) * ((((((((((-(((2 : ℤ) : A) * (v 14 * (1 : A)))) - (((1 : ℤ) : A) * (v 6 * ((-v 7) * (1 : A))))) - (((1 : ℤ) : A) * (v 6 * ((-v 7) * (1 : A))))) - (((1 : ℤ) : A) * (v 5 * ((-v 8) * (1 : A))))) - (((1 : ℤ) : A) * (v 4 * (v 9 * (1 : A))))) - (((0 : ℤ) : A) * (v 4 * (v 9 * (1 : A))))) - (((1 : ℤ) : A) * (v 3 * (v 10 * (1 : A))))) - (((1 : ℤ) : A) * (v 2 * ((-v 11) * (1 : A))))) - (((0 : ℤ) : A) * (v 2 * ((-v 11) * (1 : A))))) - (((0 : ℤ) : A) * (v 1 * (v 12 * (1 : A)))))) + (((0 : ℤ) : A) * ((((((((((-(((1 : ℤ) : A) * (v 14 * (1 : A)))) - (((1 : ℤ) : A) * (v 6 * ((-v 7) * (1 : A))))) - (((0 : ℤ) : A) * (v 6 * ((-v 7) * (1 : A))))) - (((0 : ℤ) : A) * (v 5 * ((-v 8) * (1 : A))))) - (((1 : ℤ) : A) * (v 4 * (v 9 * (1 : A))))) - (((0 : ℤ) : A) * (v 4 * (v 9 * (1 : A))))) - (((0 : ℤ) : A) * (v 3 * (v 10 * (1 : A))))) - (((0 : ℤ) : A) * (v 2 * ((-v 11) * (1 : A))))) - (((0 : ℤ) : A) * (v 2 * ((-v 11) * (1 : A))))) - (((0 : ℤ) : A) * (v 1 * (v 12 * (1 : A)))))))))))))) = _
  push_cast; ring
set_option maxHeartbeats 2000000 in
private theorem coord6 (v : Fin 15 → A) :
    (out (run v)).2 (e 2) = v 11 * v 3 - v 12 * v 2 - v 6 * v 9 := by
  change ((((-v 6) * (v 9 * (1 : A))) + ((-v 3) * ((-v 11) * (1 : A)))) + ((-v 2) * (v 12 * (1 : A)))) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord7 (v : Fin 15 → A) :
    (out (run v)).2 (e 3) = -v 10 * v 6 + v 11 * v 4 + v 7 * v 8 := by
  change ((((-v 7) * ((-v 8) * (1 : A))) + ((-v 6) * (v 10 * (1 : A)))) + ((-v 4) * ((-v 11) * (1 : A)))) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord8 (v : Fin 15 → A) :
    (out (run v)).2 (-(beta 0)) = v 2 * v 9 - v 3 * v 7 + v 5 * v 6 := by
  change (((v 5 * (v 6 * (1 : A))) + (v 3 * ((-v 7) * (1 : A)))) + (v 2 * (v 9 * (1 : A)))) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord9 (v : Fin 15 → A) :
    (out (run v)).2 (-(beta 1)) = -v 1 * v 11 + v 10 * v 2 - v 4 * v 7 := by
  change (((v 4 * ((-v 7) * (1 : A))) + (v 2 * (v 10 * (1 : A)))) + (v 1 * ((-v 11) * (1 : A)))) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord10 (v : Fin 15 → A) :
    (out (run v)).2 (-(beta 2)) = -v 0 * v 12 - v 3 * v 8 + v 6 ^ 2 := by
  change (((v 6 * (v 6 * (1 : A))) + (v 3 * ((-v 8) * (1 : A)))) + ((-v 0) * (v 12 * (1 : A)))) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord11 (v : Fin 15 → A) :
    (out (run v)).2 (-(beta 3)) = v 1 * v 9 - v 2 * v 7 + v 4 * v 5 := by
  change (((v 4 * (v 5 * (1 : A))) + (v 2 * ((-v 7) * (1 : A)))) + (v 1 * (v 9 * (1 : A)))) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord12 (v : Fin 15 → A) :
    (out (run v)).2 (-(beta 4)) = v 0 * v 11 + v 2 * v 8 - v 4 * v 6 := by
  change ((((-v 4) * (v 6 * (1 : A))) + ((-v 2) * ((-v 8) * (1 : A)))) + ((-v 0) * ((-v 11) * (1 : A)))) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord13 (v : Fin 15 → A) :
    (out (run v)).2 (-(beta 5)) = -v 0 * v 9 - v 2 * v 6 + v 3 * v 4 := by
  change ((((-v 3) * ((-v 4) * (1 : A))) + ((-v 2) * (v 6 * (1 : A)))) + ((-v 0) * (v 9 * (1 : A)))) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord14 (v : Fin 15 → A) :
    (out (run v)).2 (-(beta 6)) = -v 0 * v 10 - v 1 * v 8 + v 4 ^ 2 := by
  change ((((-v 4) * ((-v 4) * (1 : A))) + (v 1 * ((-v 8) * (1 : A)))) + ((-v 0) * (v 10 * (1 : A)))) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord15 (v : Fin 15 → A) :
    (out (run v)).2 (-(beta 7)) = v 0 * v 7 + v 1 * v 6 - v 2 * v 4 := by
  change (((v 2 * ((-v 4) * (1 : A))) + (v 1 * (v 6 * (1 : A)))) + ((-v 0) * ((-v 7) * (1 : A)))) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord16 (v : Fin 15 → A) :
    (out (run v)).2 (-(beta 8)) = -v 0 * v 5 - v 1 * v 3 + v 2 ^ 2 := by
  change (((v 2 * (v 2 * (1 : A))) + (v 1 * ((-v 3) * (1 : A)))) + ((-v 0) * (v 5 * (1 : A)))) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord17 (v : Fin 15 → A) :
    (out (run v)).2 (-(beta 9)) = -v 13 := by
  change ((-v 13) * (1 : A)) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord18 (v : Fin 15 → A) :
    (out (run v)).2 (-(beta 10)) = v 12 := by
  change (v 12 * (1 : A)) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord19 (v : Fin 15 → A) :
    (out (run v)).2 (-(beta 11)) = -v 11 := by
  change ((-v 11) * (1 : A)) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord20 (v : Fin 15 → A) :
    (out (run v)).2 (-(beta 12)) = v 10 := by
  change (v 10 * (1 : A)) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord21 (v : Fin 15 → A) :
    (out (run v)).2 (-(beta 13)) = v 9 := by
  change (v 9 * (1 : A)) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord22 (v : Fin 15 → A) :
    (out (run v)).2 (-(beta 14)) = -v 8 := by
  change ((-v 8) * (1 : A)) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord23 (v : Fin 15 → A) :
    (out (run v)).2 (-(beta 15)) = -v 7 := by
  change ((-v 7) * (1 : A)) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord24 (v : Fin 15 → A) :
    (out (run v)).2 (-(beta 16)) = v 6 := by
  change (v 6 * (1 : A)) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord25 (v : Fin 15 → A) :
    (out (run v)).2 (-(beta 17)) = v 5 := by
  change (v 5 * (1 : A)) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord26 (v : Fin 15 → A) :
    (out (run v)).2 (-(beta 18)) = -v 4 := by
  change ((-v 4) * (1 : A)) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord27 (v : Fin 15 → A) :
    (out (run v)).2 (-(beta 19)) = -v 3 := by
  change ((-v 3) * (1 : A)) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord28 (v : Fin 15 → A) :
    (out (run v)).2 (-(beta 20)) = v 2 := by
  change (v 2 * (1 : A)) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord29 (v : Fin 15 → A) :
    (out (run v)).2 (-(beta 21)) = -v 1 := by
  change ((-v 1) * (1 : A)) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord30 (v : Fin 15 → A) :
    (out (run v)).2 (-(beta 22)) = v 0 := by
  change (v 0 * (1 : A)) = _
  ring
set_option maxHeartbeats 2000000 in
private theorem coord31 (v : Fin 15 → A) :
    (out (run v)).2 (-(beta 23)) = 1 := by
  change (1 : A) = _
  ring

private def raw (d : Fin 28 → A) (v : Fin 15 → A) : A :=
  d 0 * v 0 * v 13 - d 0 * v 1 * v 12 - d 0 * v 10 * v 3 + 2 * d 0 * v 11 * v 2 - 2 * d 0 * v 14
      - 2 * d 0 * v 4 * v 9 + d 0 * v 5 * v 8 + 2 * d 0 * v 6 * v 7 - d 1 * v 1 * v 12 - d 1 * v 10 * v 3
      + 2 * d 1 * v 11 * v 2 - 3 * d 1 * v 14 - 2 * d 1 * v 4 * v 9 + 2 * d 1 * v 5 * v 8 + 2 * d 1 * v 6 * v 7
      - d 10 * v 0 * v 10 - d 10 * v 1 * v 8 + d 10 * v 4 ^ 2 + d 11 * v 0 * v 7 + d 11 * v 1 * v 6
      - d 11 * v 2 * v 4 - d 12 * v 0 * v 5 - d 12 * v 1 * v 3 + d 12 * v 2 ^ 2 - d 13 * v 13 + d 14 * v 12
      - d 15 * v 11 + d 16 * v 10 + d 17 * v 9 - d 18 * v 8 - d 19 * v 7 - d 2 * v 10 * v 3 + d 2 * v 11 * v 2
      - 2 * d 2 * v 14 - d 2 * v 4 * v 9 + d 2 * v 5 * v 8 + 2 * d 2 * v 6 * v 7 + d 20 * v 6 + d 21 * v 5
      - d 22 * v 4 - d 23 * v 3 + d 24 * v 2 - d 25 * v 1 + d 26 * v 0 + d 27 - d 3 * v 14 - d 3 * v 4 * v 9
      + d 3 * v 6 * v 7 + d 4 * v 2 * v 9 - d 4 * v 3 * v 7 + d 4 * v 5 * v 6 - d 5 * v 1 * v 11
      + d 5 * v 10 * v 2 - d 5 * v 4 * v 7 - d 6 * v 0 * v 12 - d 6 * v 3 * v 8 + d 6 * v 6 ^ 2 + d 7 * v 1 * v 9
      - d 7 * v 2 * v 7 + d 7 * v 4 * v 5 + d 8 * v 0 * v 11 + d 8 * v 2 * v 8 - d 8 * v 4 * v 6
      - d 9 * v 0 * v 9 - d 9 * v 2 * v 6 + d 9 * v 3 * v 4 - v 0 ^ 2 * v 13 + v 0 * v 1 * v 12 + v 0 * v 10 * v 3
      - 2 * v 0 * v 11 * v 2 + v 0 * v 14 + 2 * v 0 * v 4 * v 9 - 2 * v 0 * v 6 * v 7 - v 1 * v 13
      + v 1 * v 3 * v 8 - v 1 * v 6 ^ 2 - v 10 * v 5 - v 10 * v 6 + v 11 * v 3 + v 11 * v 4 - v 12 * v 2
      - v 2 ^ 2 * v 8 + 2 * v 2 * v 4 * v 6 - v 3 * v 4 ^ 2 - v 6 * v 9 + v 7 ^ 2 + v 7 * v 8
private def quad (x : Fin 15 → A) :=
  x 0 * x 14 + x 1 * x 13 + x 2 * x 12 + x 4 * x 11 +
  x 5 * x 10 + x 6 * x 9 + x 7 * x 8

private abbrev I := Fin 28 ⊕ Fin 15
private abbrev P (R : Type) [CommRing R] := MvPolynomial I R
private def wt : I → ℕ := Sum.elim
  ![1,1,1,1,2,2,2,3,3,4,4,5,6,2,3,4,5,5,6,6,7,7,8,8,9,10,11,12]
  ![1,2,3,4,4,5,5,6,6,7,7,8,9,10,11]
variable {R : Type} [CommRing R]
private def W (p : P R) (n : ℕ) (b : Bool) : Prop :=
  IsWeightedHomogeneous wt p n ∧
  (b = true → ∀ j : Fin 15, IsWeightedHomogeneous (Pi.single (Sum.inr j) (1 : ℕ) : I → ℕ) p 0)
private abbrev ev (f : I → P R) : P R →ₐ[R] P R := aeval f
private def G (f : I → P R) (p : P R) (n : ℕ) (b : Bool) : Prop :=
  W p n b ∧ ∃ q, W q n b ∧ ev f q = p
variable {f : I → P R} {p q : P R} {n m : ℕ} {b : Bool}
set_option maxHeartbeats 2000000 in
private theorem W.add (hp : W p n b) (hq : W q n b) : W (p+q) n b :=
  ⟨hp.1.add hq.1, fun h j => (hp.2 h j).add (hq.2 h j)⟩
set_option maxHeartbeats 2000000 in
private theorem W.sub (hp : W p n b) (hq : W q n b) : W (p-q) n b :=
  ⟨hp.1.sub hq.1, fun h j => (hp.2 h j).sub (hq.2 h j)⟩
set_option maxHeartbeats 2000000 in
private theorem W.mul (hp : W p n b) (hq : W q m b) : W (p*q) (n+m) b :=
  ⟨hp.1.mul hq.1, fun h j => (hp.2 h j).mul (hq.2 h j)⟩
set_option maxHeartbeats 2000000 in
private theorem W.neg (hp : W p n b) : W (-p) n b :=
  ⟨hp.1.neg, fun h j => (hp.2 h j).neg⟩
set_option maxHeartbeats 2000000 in
private theorem W.pow (hp : W p n b) (k : ℕ) : W (p^k) (k*n) b :=
  ⟨hp.1.pow k, fun h j => by simpa using (hp.2 h j).pow k⟩
set_option maxHeartbeats 2000000 in
private theorem G.add (hp : G f p n b) (hq : G f q n b) : G f (p+q) n b := by
  obtain ⟨u,hu,eu⟩ := hp.2
  obtain ⟨v,hv,ev'⟩ := hq.2
  exact ⟨hp.1.add hq.1, ⟨u+v,hu.add hv, by rw [map_add, eu, ev']⟩⟩
set_option maxHeartbeats 2000000 in
private theorem G.sub (hp : G f p n b) (hq : G f q n b) : G f (p-q) n b := by
  obtain ⟨u,hu,eu⟩ := hp.2
  obtain ⟨v,hv,ev'⟩ := hq.2
  exact ⟨hp.1.sub hq.1, ⟨u-v,hu.sub hv, by rw [map_sub, eu, ev']⟩⟩
set_option maxHeartbeats 2000000 in
private theorem G.mul (hp : G f p n b) (hq : G f q m b) : G f (p*q) (n+m) b := by
  obtain ⟨u,hu,eu⟩ := hp.2
  obtain ⟨v,hv,ev'⟩ := hq.2
  exact ⟨hp.1.mul hq.1, ⟨u*v,hu.mul hv, by rw [map_mul, eu, ev']⟩⟩
set_option maxHeartbeats 2000000 in
private theorem G.neg (hp : G f p n b) : G f (-p) n b := by
  obtain ⟨u,hu,eu⟩ := hp.2
  exact ⟨hp.1.neg, ⟨-u,hu.neg, by rw [map_neg, eu]⟩⟩
set_option maxHeartbeats 2000000 in
private theorem G.pow (hp : G f p n b) (k : ℕ) : G f (p^k) (k*n) b := by
  obtain ⟨u,hu,eu⟩ := hp.2
  exact ⟨hp.1.pow k, ⟨u^k,hu.pow k, by rw [map_pow, eu]⟩⟩
set_option maxHeartbeats 2000000 in
private theorem G.free (hp : G f p n true) : G f p n false := by
  obtain ⟨u,hu,eu⟩ := hp.2
  exact ⟨⟨hp.1.1,by simp⟩, ⟨u,⟨hu.1,by simp⟩,eu⟩⟩
set_option maxHeartbeats 2000000 in
private theorem gc (f : I → P R) (b : Bool) (r : R) : G f (C r) 0 b := by
  have h : W (C r : P R) 0 b :=
    ⟨isWeightedHomogeneous_C _ _, fun _ _ => isWeightedHomogeneous_C _ _⟩
  exact ⟨h,⟨C r,h,by simp [ev]⟩⟩
set_option maxHeartbeats 2000000 in
private theorem g2 (f : I → P R) (b : Bool) : G f 2 0 b := by
  simpa only [map_ofNat] using gc f b 2
set_option maxHeartbeats 2000000 in
private theorem g3 (f : I → P R) (b : Bool) : G f 3 0 b := by
  simpa only [map_ofNat] using gc f b 3
set_option maxHeartbeats 2000000 in
private theorem wx (i : I) : W (X i : P R) (wt i) i.isLeft := by
  refine ⟨isWeightedHomogeneous_X R wt i, ?_⟩
  cases i with
  | inr j => simp
  | inl k =>
    intro _ j
    simpa [Pi.single_apply] using
      (isWeightedHomogeneous_X (R := R) (Pi.single (Sum.inr j) (1 : ℕ) : I → ℕ) (Sum.inl k))
private def Pair (f : I → P R) (i : I) :=
  W (f i) (wt i) i.isLeft ∧ G f (X i) (wt i) i.isLeft
set_option maxHeartbeats 2000000 in
private theorem gf (i : I) (h : W (f i) (wt i) i.isLeft) : G f (f i) (wt i) i.isLeft :=
  ⟨h, ⟨X i,wx i,by simp [ev]⟩⟩
set_option maxHeartbeats 2000000 in
private theorem fixed (f : I → P R) (i : I) (e : f i = X i) : Pair f i := by
  have h : W (f i) (wt i) i.isLeft := by rw [e]; exact wx i
  exact ⟨h,by simpa only [e] using gf i h⟩
set_option maxHeartbeats 2000000 in
private theorem up (f : I → P R) (i : I) {q : P R}
    (hq : G f q (wt i) i.isLeft) (e : f i = q + X i) : Pair f i := by
  have h : W (f i) (wt i) i.isLeft := by rw [e]; exact hq.1.add (wx i)
  exact ⟨h,by simpa only [e,add_sub_cancel_left] using (gf i h).sub hq⟩
set_option maxHeartbeats 2000000 in
private theorem down (f : I → P R) (i : I) {q : P R}
    (hq : G f q (wt i) i.isLeft) (e : f i = q - X i) : Pair f i := by
  have h : W (f i) (wt i) i.isLeft := by rw [e]; exact hq.1.sub (wx i)
  exact ⟨h,by simpa only [e,sub_sub_cancel] using hq.sub (gf i h)⟩
private def Wt (f : I → P R) :=
  (∀ i, ∀ m ∈ (f i).support, (∑ j, wt j * m j) = wt i) ∧
  (∀ i, ∀ m ∈ (f (Sum.inl i)).support, ∀ j, m (Sum.inr j) = 0)
set_option maxHeartbeats 2000000 in
private theorem mkWt (h : ∀ i, W (f i) (wt i) i.isLeft) : Wt f := by
  constructor
  · intro i d hd
    simpa only [Finsupp.weight_eq_sum, smul_eq_mul, mul_comm] using
      (h i).1 (mem_support_iff.mp hd)
  · intro i d hd j
    simpa only [Finsupp.weight_single_one_apply] using
      (h (.inl i)).2 rfl j (mem_support_iff.mp hd)

set_option maxHeartbeats 2000000 in
private theorem stable {k : I → P R} (hk : ∀ i, W (k i) (wt i) i.isLeft)
    {x : P R} (hx : IsWeightedHomogeneous wt x n) :
    IsWeightedHomogeneous wt (ev k x) n := by
  induction hx using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _
  | add p q _ _ ih jh => rw [map_add]; exact ih.add jh
  | monomial d r hr =>
    rw [ev, aeval_monomial, algebraMap_eq, ← hr, Finsupp.weight_apply]
    apply IsWeightedHomogeneous.C_mul
    exact IsWeightedHomogeneous.prod d.support (fun i => k i ^ d i)
      (fun i => d i • wt i) (fun i _ => (hk i).1.pow _)
private def restrictW {k : I → P R} (hk : ∀ i, W (k i) (wt i) i.isLeft) (n : ℕ) :
    Module.End R (weightedHomogeneousSubmodule R wt n) :=
  (ev k).toLinearMap.restrict (fun _ h => stable hk h)
set_option maxHeartbeats 2000000 in
private theorem invert (h : ∀ i, Pair f i) :
    ∃ g, Wt f ∧ Wt g ∧ ∀ i, ev f (g i) = X i ∧ ev g (f i) = X i := by
  choose g hg eg using fun i => (h i).2.2
  have hf := fun i => (h i).1
  refine ⟨g,mkWt hf,mkWt hg,fun i => ⟨eg i,?_⟩⟩
  have a : (ev f).comp (ev g) = AlgHom.id _ _ := by
    ext1 j
    simpa only [AlgHom.comp_apply,AlgHom.id_apply,ev,aeval_X] using eg j
  let N := weightedHomogeneousSubmodule R wt (wt i)
  have hw : ∀ j, wt j ≠ 0 := by decide
  let _ : Module.Finite R N := Module.Finite.iff_fg.mpr
    (weightedHomogeneousSubmodule_fg R wt hw (wt i))
  have sur : Function.Surjective (restrictW hf (wt i)) := by
    intro x
    refine ⟨restrictW hg _ x, Subtype.ext ?_⟩
    exact DFunLike.congr_fun a x.val
  have inj := OrzechProperty.injective_of_surjective_endomorphism _ sur
  have he : (⟨ev g (f i), stable hg (hf i).1⟩ : N) = ⟨X i,(wx i).1⟩ := by
    apply inj
    apply Subtype.ext
    change (ev f).comp (ev g) (f i) = ev f (X i)
    rw [a]
    simp [ev]
  exact congrArg Subtype.val he

set_option maxHeartbeats 2000000 in
private theorem chain (f : I → P R) (i : I) (p : P R) :
    pderiv i (ev f p) = ∑ j, ev f (pderiv j p) * pderiv i (f j) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add p q ih jh => simp only [map_add,ih,jh,add_mul,sum_add_distrib]
  | mul_X p k ih =>
    rw [map_mul,pderiv_mul,ih,sum_mul]
    simp only [ev,aeval_X,pderiv_mul,map_add,map_mul,add_mul,sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply sum_congr rfl
      intro j _
      ring
    · rw [sum_eq_single k]
      · simp
      · intro j _ hj
        simp [pderiv_X_of_ne (Ne.symm hj)]
      · simp

set_option maxHeartbeats 2000000 in
private theorem independent (hf : Wt f) (i : Fin 28) (j : Fin 15) :
    pderiv (.inr j) (f (.inl i)) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨m,hm,hj⟩ := (mem_vars_iff_mem_support _).mp h
  exact (Finsupp.mem_support_iff.mp hj) (hf.2 i m hm j)

variable {S : Type} [CommRing S]
private def crit (E : P R →+* S) (z : S) (p : P R) :=
  ∀ j : Fin 15, z * E (pderiv (.inr j) p) = 0
set_option maxHeartbeats 2000000 in
private theorem pull (hf : Wt f) (E : P R →+* S) (z : S) (p : P R)
    (h : crit (E.comp (ev f).toRingHom) z p) : crit E z (ev f p) := by
  intro i
  rw [chain, map_sum, mul_sum]
  apply sum_eq_zero
  rintro (j|j) _
  · rw [independent hf, mul_zero, map_zero, mul_zero]
  · rw [map_mul, ← mul_assoc]
    have hj : z * E (ev f (pderiv (.inr j) p)) = 0 := h j
    rw [hj,zero_mul]
set_option maxHeartbeats 2000000 in
private theorem comp_id {g : I → P R} (h : ∀ i, ev f (g i) = X i) (p : P R) :
    ev f (ev g p) = p := by
  have a : (ev f).comp (ev g) = AlgHom.id _ _ := by
    ext1 i
    simpa only [AlgHom.comp_apply,AlgHom.id_apply,ev,aeval_X] using h i
  exact DFunLike.congr_fun a p
private def poly (f : I → P R) :=
  let y := fun i : Fin 15 => f (.inr i)
  quad y + y 3 ^ 3 + f (.inl 22) * y 3 + f (.inl 27)
set_option maxHeartbeats 2000000 in
private theorem poly_ev (f : I → P R) : ev f (poly X) = poly f := by
  simp [poly,quad,ev]
set_option maxHeartbeats 2000000 in
private theorem transfer {g : I → P R} (hf : Wt f) (hg : Wt g)
    (hi : ∀ i, ev f (g i) = X i ∧ ev g (f i) = X i) (E : P R →+* S) (z : S) :
    crit E z (poly f) ↔ crit (E.comp (ev f).toRingHom) z (poly X) := by
  rw [← poly_ev f]
  refine ⟨fun h => ?_,pull hf _ _ _⟩
  have b := pull hg (E.comp (ev f).toRingHom) z (ev f (poly X))
  rw [comp_id (fun i => (hi i).2)] at b
  apply b
  intro j
  change z * E (ev f (ev g _)) = 0
  rw [comp_id (fun i => (hi i).1)]
  exact h j
private def swap : Fin 15 → Fin 15 := ![14,13,12,3,11,10,9,8,7,6,5,4,2,1,0]
set_option maxHeartbeats 2000000 in
private theorem dp3 : pderiv (.inr 3) (poly (X : I → P R)) =
    3 * X (.inr 3) ^ 2 + X (.inl 22) := by
  norm_num [poly,quad,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply]
set_option maxHeartbeats 2000000 in
private theorem dpi (j : Fin 15) (hj : j ≠ 3) :
    pderiv (.inr j) (poly (X : I → P R)) = X (.inr (swap j)) := by
  fin_cases j <;> first | exact (hj rfl).elim | norm_num [poly,quad,pderiv_mul,pderiv_pow,pderiv_X,Pi.single_apply,swap]
private def eqs (f : I → P R) (E : P R →+* S) (z : S) :=
  (∀ j : Fin 15, j ≠ 3 → z * E (f (.inr j)) = 0) ∧
    z * (3 * E (f (.inr 3)) ^ 2 + E (f (.inl 22))) = 0
set_option maxHeartbeats 2000000 in
private theorem grad_iff {g : I → P R} (hf : Wt f) (hg : Wt g)
    (hi : ∀ i, ev f (g i) = X i ∧ ev g (f i) = X i) (E : P R →+* S) (z : S) :
    crit E z (poly f) ↔ eqs f E z := by
  rw [transfer hf hg hi]
  have hs : ∀ i, swap (swap i) = i := by decide
  have hn : ∀ i, i ≠ 3 → swap i ≠ 3 := by decide
  constructor
  · intro h
    constructor
    · intro j hj
      simpa [dpi _ (hn j hj),hs,ev] using h (swap j)
    · simpa [dp3,ev,map_ofNat,-aeval_eq_bind₁] using h 3
  · rintro ⟨h,h3⟩ j
    by_cases hj : j = 3
    · subst j; simpa [dp3,ev,map_ofNat,-aeval_eq_bind₁] using h3
    · simpa [dpi j hj,ev] using h (swap j) (hn j hj)

set_option maxHeartbeats 2000000 in
private theorem leg (E : P R →+* S) (z : S) (h : eqs f E z) (l : I → S) :
    let D := fun p : P R => ∑ i, l i * E (pderiv i p)
    z * D (poly f) = z * (E (f (.inr 3)) * D (f (.inl 22)) + D (f (.inl 27))) := by
  have aux (i : I) : z * E (pderiv i (poly f)) =
      z * (E (f (.inr 3)) * E (pderiv i (f (.inl 22))) + E (pderiv i (f (.inl 27)))) := by
    rw [← poly_ev f, chain, Fintype.sum_sum_type, map_add, mul_add]
    have he : z * E (∑ j : Fin 15, ev f (pderiv (.inr j) (poly X)) * pderiv i (f (.inr j))) = 0 := by
      rw [map_sum,mul_sum]
      apply sum_eq_zero
      intro j _
      rw [map_mul,← mul_assoc]
      by_cases hj : j = 3
      · subst j
        simp [dp3,ev,h.2,map_ofNat,-aeval_eq_bind₁]
      · simp [dpi j hj,ev,h.1 _ (show swap j ≠ 3 from (by decide : ∀ j, j ≠ 3 → swap j ≠ 3) j hj)]
    rw [he,add_zero]
    have hd (j : Fin 28) :
        pderiv (.inl j) (poly (X : I → P R)) =
          (if j = 22 then X (.inr 3) else 0) + (if j = 27 then 1 else 0) := by
      simp [poly,quad,pderiv_X,Pi.single_apply,eq_comm]
    simp [hd,add_mul,ite_mul,sum_add_distrib,ev,apply_ite (aeval f (R := R)), -aeval_eq_bind₁]
  dsimp only
  rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  linear_combination l i * aux i

set_option maxHeartbeats 2000000 in
private theorem simple {n : ℕ} (u : Fin n → S) :
    (∀ h : Fin n → S, (∑ j, u j * h j) = 0) ↔ u = 0 := by
  constructor
  · intro h
    funext i
    simpa using h (fun j => if j = i then 1 else 0)
  · rintro rfl
    simp

set_option maxHeartbeats 2000000 in
private theorem powers {m : ℕ} (J : Ideal (MvPolynomial (Fin m) S))
    (h3 : IsUnit (3 : S)) (r : Fin m → S)
    (hr : ∀ i, 3 * (X i)^2 + C (r i) ∈ J) :
    Submodule.span S (Set.range (fun F : Finset (Fin m) =>
      Ideal.Quotient.mk J (∏ i ∈ F, X i))) = ⊤ := by
  let q := Ideal.Quotient.mk J
  let M := Submodule.span S (Set.range (fun F : Finset (Fin m) => q (∏ i ∈ F, X i)))
  have hp (F : Finset (Fin m)) : q (∏ i ∈ F, X i) ∈ M :=
    Submodule.subset_span ⟨F,rfl⟩
  have ha {x y : MvPolynomial (Fin m) S ⧸ J} (hx : x ∈ M) (hy : y ∈ M) : x+y ∈ M := by
    simpa using M.sub_mem hx (M.neg_mem hy)
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp h3
  have hs (i : Fin m) : q (X i)^2 = q (C (-u*r i)) := by
    have h : q (3 * X i ^ 2 + C (r i)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hr i)
    rw [map_add,map_mul,map_ofNat,map_pow] at h
    have e : (3 : MvPolynomial (Fin m) S ⧸ J) * q (C u) = 1 := by
      simpa only [map_mul,map_one,map_ofNat,RingHom.comp_apply] using congrArg (q.comp C) hu
    rw [map_mul,map_mul,map_neg,map_neg]
    linear_combination q (C u) * h - q (X i) ^ 2 * e
  have scalar (a : S) (p : MvPolynomial (Fin m) S) : q (C a) * q p = a • q p := by
    rw [← map_mul, MvPolynomial.C_mul']
    exact map_smul (Ideal.Quotient.mkₐ S J) a p
  have stableX (i : Fin m) (x : MvPolynomial (Fin m) S ⧸ J) (hx : x ∈ M) :
      x * q (X i) ∈ M := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨F,rfl⟩ := hx
      change q (∏ j ∈ F, X j) * q (X i) ∈ M
      by_cases h : i ∈ F
      · rw [← Finset.mul_prod_erase F X h,map_mul,mul_right_comm,← sq,hs]
        rw [scalar]
        exact M.smul_mem _ (hp (F.erase i))
      · rw [mul_comm,← map_mul,← Finset.prod_insert h]
        exact hp _
    | zero => rw [zero_mul]; exact M.zero_mem
    | add _ _ _ _ ih jh => rw [add_mul]; exact ha ih jh
    | smul a _ _ ih => rw [smul_mul_assoc]; exact M.smul_mem a ih
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change q p ∈ M
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 : (1 : MvPolynomial (Fin m) S ⧸ J) ∈ M := by simpa using hp ∅
    have e := scalar a 1
    rw [map_one,mul_one] at e
    rw [e]
    exact M.smul_mem a h1
  | add p r ih jh => rw [map_add]; exact ha ih jh
  | mul_X p i ih => rw [map_mul]; exact stableX i _ ih
set_option maxHeartbeats 2000000 in
private theorem normal (d : Fin 28 → A) (v y : Fin 15 → A)
    (r00 r10 r20 r40 r60 r61 r50 r51 ma mb na nb aa bb cc ll pp qq : A)
    (hr00 : r00 = 2 * d 0 + 3 * d 1 + 2 * d 2 + d 3)
    (hr10 : r10 = d 0 * r00 - d 13 - r00 ^ 2)
    (hr20 : r20 = -d 0 * r10 - d 1 * r10 + d 14 - d 6 * r00 + r00 * r10)
    (hr40 : r40 = -2 * d 0 * r20 - 2 * d 1 * r20 + d 15 - d 2 * r20 + d 5 * r10 - d 8 * r00 + 2 * r00 * r20)
    (hr60 : r60 = -2 * d 0 * r40 - 2 * d 1 * r40 + d 17 - d 2 * r40 - d 3 * r40 + d 4 * r20 + d 7 * r10 - d 9 * r00
      + 2 * r00 * r40)
    (hr61 : r61 = 2 * d 0 + 2 * d 1 + d 2 + d 3 - 2 * r00)
    (hr50 : r50 = -d 10 * r00 + d 16 + d 5 * r20 - r60)
    (hr51 : r51 = -d 0 - d 1 - d 2 + r00 - r61)
    (hma : ma = 2 * d 0 * r61 + 2 * d 1 * r61 + 2 * d 2 * r61 + d 3 * r61 - d 4 + d 5 - 2 * r00 * r61)
    (hmb : mb = 2 * d 0 * r60 + 2 * d 1 * r60 + d 11 * r00 - d 19 + 2 * d 2 * r60 + d 3 * r60 - d 5 * r40
      - d 7 * r20 - 2 * r00 * r60)
    (hna : na = d 0 * r51 + 2 * d 1 * r51 + d 2 * r51 - d 6 + r10)
    (hnb : nb = d 0 * r50 + 2 * d 1 * r50 - d 10 * r10 - d 18 + d 2 * r50 + d 8 * r20 - r20 ^ 2)
    (haa : aa = d 10 * r40 ^ 2 + d 11 * r10 * r60 - d 11 * r20 * r40 - d 12 * r00 * r50 + d 12 * r20 ^ 2 + d 20 * r60 + d 21 * r50 - d 22 * r40 + d 24 * r20 - d 25 * r10 + d 26 * r00 + d 4 * r50 * r60 + d 6 * r60 ^ 2 + d 7 * r40 * r50 - d 8 * r40 * r60 - d 9 * r20 * r60 - mb * nb + nb ^ 2 - r10 * r60 ^ 2 + 2 * r20 * r40 * r60)
    (hbb : bb = -2 * d 10 * r40 + d 11 * r10 * r61 + d 11 * r20 - d 12 * r00 * r51 - d 12 * r10 + d 20 * r61 + d 21 * r51 - d 23 + d 4 * r50 * r61 + d 4 * r51 * r60 + 2 * d 6 * r60 * r61 + d 7 * r40 * r51 - d 7 * r50 - d 8 * r40 * r61 + d 8 * r60 - d 9 * r20 * r61 + d 9 * r40 - ma * nb - mb * na + 2 * na * nb - 2 * r10 * r60 * r61 + 2 * r20 * r40 * r61 - 2 * r20 * r60 - r40 ^ 2)
    (hcc : cc = d 10 + d 4 * r51 * r61 + d 6 * r61 ^ 2 - d 7 * r51 + d 8 * r61 - d 9 - ma * na + na ^ 2 - r10 * r61 ^ 2
      - 2 * r20 * r61 + 2 * r40)
    (hll : 3 * ll = cc)
    (hpp : pp = -bb - 3 * ll ^ 2 - d 22)
    (hqq : qq = aa - ll ^ 3 - ll * pp + d 27)
    (hy0 : y 0 = -r00 + v 0)
    (hy1 : y 1 = -r10 + v 1)
    (hy2 : y 2 = -r20 + v 2)
    (hy3 : y 3 = ll - v 3)
    (hy4 : y 4 = -r40 + v 3 + v 4)
    (hy5 : y 5 = -r50 - r51 * v 3 + v 5)
    (hy6 : y 6 = -r60 - r61 * v 3 + v 6)
    (hy7 : y 7 = na * v 3 + nb + v 7)
    (hy8 : y 8 = ma * v 3 + mb - na * v 3 - nb + v 7 + v 8)
    (hy9 : y 9 = 2 * d 0 * v 7 + 2 * d 1 * v 7 + d 11 * r10 + 2 * d 2 * v 7 + d 20 + d 3 * v 7 + d 4 * v 5 + d 6 * r60 + d 6 * r61 * v 3 + d 6 * v 6 - d 8 * r40 + d 8 * v 3 - d 9 * r20 - 2 * r00 * v 7 - r10 * r60 - r10 * r61 * v 3 - r10 * v 6 + 2 * r20 * r40 - 2 * r20 * v 3 - v 10 - v 9)
    (hy10 : y 10 = d 0 * v 8 + 2 * d 1 * v 8 - d 12 * r00 + d 2 * v 8 + d 21 + d 4 * r60 + d 4 * r61 * v 3 + d 7 * r40 - d 7 * v 3 - v 10)
    (hy11 : y 11 = -2 * d 0 * v 9 - 2 * d 1 * v 9 + d 10 * r40 - d 10 * v 3 + d 10 * v 4 - d 11 * r20 - d 2 * v 9 - d 22 - d 3 * v 9 - d 5 * v 7 + d 7 * v 5 - d 8 * v 6 + d 9 * v 3 + 2 * r00 * v 9 + 2 * r20 * v 6 - r40 * v 3 + v 3 ^ 2 - v 3 * v 4 + v 11)
    (hy12 : y 12 = 2 * d 0 * v 11 + 2 * d 1 * v 11 - d 11 * v 4 + d 12 * r20 + d 12 * v 2 + d 2 * v 11 + d 24 + d 4 * v 9 + d 5 * v 10 - d 7 * v 7 + d 8 * v 8 - d 9 * v 6 - 2 * r00 * v 11 - r20 * v 8 - v 2 * v 8 + 2 * v 4 * v 6 - v 12)
    (hy13 : y 13 = -d 0 * v 12 - d 1 * v 12 - d 10 * v 8 + d 11 * v 6 - d 12 * v 3 - d 25 - d 5 * v 11 + d 7 * v 9 + r00 * v 12 + v 3 * v 8 - v 6 ^ 2 - v 13)
    (hy14 : y 14 = d 0 * v 13 - d 10 * v 10 + d 11 * v 7 - d 12 * v 5 + d 26 - d 6 * v 12 + d 8 * v 11 - d 9 * v 9 - r00 * v 13 - v 0 * v 13 + v 1 * v 12 + v 10 * v 3 - 2 * v 11 * v 2 + 2 * v 4 * v 9 - 2 * v 6 * v 7 + v 14)
    : raw d v = quad y + y 3 ^ 3 + pp * y 3 + qq := by
  simp only [quad, hy0, hy1, hy2, hy3, hy4, hy5, hy6, hy7, hy8, hy9, hy10, hy11, hy12, hy13, hy14, raw]
  linear_combination (norm := (clear hr00 hr10 hr20 hr40 hr50 hr51 hr60 hr61 hma hmb hna hnb haa hbb hcc hll hpp hqq hy0 hy1 hy2 hy3 hy4 hy5 hy6 hy7 hy8 hy9 hy10 hy11 hy12 hy13 hy14; grind))
    (-1) * hqq +
    (v 3) * hpp +
    (-v 3 ^ 2) * hll +
    (-v 3 ^ 2) * hcc +
    (-v 3) * hbb +
    (-1) * haa +
    (-v 8) * hnb +
    (-v 3 * v 8) * hna +
    (-v 7) * hmb +
    (-v 3 * v 7) * hma +
    (-v 10 * v 3) * hr51 +
    (-v 10) * hr50 +
    (-v 3 * v 9) * hr61 +
    (-v 9) * hr60 +
    (v 11) * hr40 +
    (-v 12) * hr20 +
    (-v 13) * hr10 +
    (v 14) * hr00

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem chart (h3 : IsUnit (3 : R)) :
    ∃ f g : I → P R, Wt f ∧ Wt g ∧
      (∀ i, ev f (g i) = X i ∧ ev g (f i) = X i) ∧
      let y := fun i : Fin 15 => f (.inr i)
      raw (fun i => X (.inl i)) (fun i => X (.inr i)) =
        quad y + y 3 ^ 3 + f (.inl 22) * y 3 + f (.inl 27) := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp h3
  let d : Fin 28 → P R := fun i => X (.inl i)
  let v : Fin 15 → P R := fun i => X (.inr i)
  let r00 : P R := 2 * d 0 + 3 * d 1 + 2 * d 2 + d 3
  let r10 : P R := d 0 * r00 - d 13 - r00 ^ 2
  let r20 : P R := -d 0 * r10 - d 1 * r10 + d 14 - d 6 * r00 + r00 * r10
  let r40 : P R := -2 * d 0 * r20 - 2 * d 1 * r20 + d 15 - d 2 * r20 + d 5 * r10 - d 8 * r00 + 2 * r00 * r20
  let r60 : P R := -2 * d 0 * r40 - 2 * d 1 * r40 + d 17 - d 2 * r40 - d 3 * r40 + d 4 * r20 + d 7 * r10 - d 9 * r00 + 2 * r00 * r40
  let r61 : P R := 2 * d 0 + 2 * d 1 + d 2 + d 3 - 2 * r00
  let r50 : P R := -d 10 * r00 + d 16 + d 5 * r20 - r60
  let r51 : P R := -d 0 - d 1 - d 2 + r00 - r61
  let ma : P R := 2 * d 0 * r61 + 2 * d 1 * r61 + 2 * d 2 * r61 + d 3 * r61 - d 4 + d 5 - 2 * r00 * r61
  let mb : P R := 2 * d 0 * r60 + 2 * d 1 * r60 + d 11 * r00 - d 19 + 2 * d 2 * r60 + d 3 * r60 - d 5 * r40 - d 7 * r20 - 2 * r00 * r60
  let na : P R := d 0 * r51 + 2 * d 1 * r51 + d 2 * r51 - d 6 + r10
  let nb : P R := d 0 * r50 + 2 * d 1 * r50 - d 10 * r10 - d 18 + d 2 * r50 + d 8 * r20 - r20 ^ 2
  let aa : P R := d 10 * r40 ^ 2 + d 11 * r10 * r60 - d 11 * r20 * r40 - d 12 * r00 * r50 + d 12 * r20 ^ 2 + d 20 * r60 + d 21 * r50 - d 22 * r40 + d 24 * r20 - d 25 * r10 + d 26 * r00 + d 4 * r50 * r60 + d 6 * r60 ^ 2 + d 7 * r40 * r50 - d 8 * r40 * r60 - d 9 * r20 * r60 - mb * nb + nb ^ 2 - r10 * r60 ^ 2 + 2 * r20 * r40 * r60
  let bb : P R := -2 * d 10 * r40 + d 11 * r10 * r61 + d 11 * r20 - d 12 * r00 * r51 - d 12 * r10 + d 20 * r61 + d 21 * r51 - d 23 + d 4 * r50 * r61 + d 4 * r51 * r60 + 2 * d 6 * r60 * r61 + d 7 * r40 * r51 - d 7 * r50 - d 8 * r40 * r61 + d 8 * r60 - d 9 * r20 * r61 + d 9 * r40 - ma * nb - mb * na + 2 * na * nb - 2 * r10 * r60 * r61 + 2 * r20 * r40 * r61 - 2 * r20 * r60 - r40 ^ 2
  let cc : P R := d 10 + d 4 * r51 * r61 + d 6 * r61 ^ 2 - d 7 * r51 + d 8 * r61 - d 9 - ma * na + na ^ 2 - r10 * r61 ^ 2 - 2 * r20 * r61 + 2 * r40
  let ll : P R := cc * (C u)
  let pp : P R := -bb - 3 * ll ^ 2 - d 22
  let qq : P R := aa - ll ^ 3 - ll * pp + d 27
  let y : Fin 15 → P R := ![
    -r00 + v 0,
    -r10 + v 1,
    -r20 + v 2,
    ll - v 3,
    -r40 + v 3 + v 4,
    -r50 - r51 * v 3 + v 5,
    -r60 - r61 * v 3 + v 6,
    na * v 3 + nb + v 7,
    ma * v 3 + mb - na * v 3 - nb + v 7 + v 8,
    2 * d 0 * v 7 + 2 * d 1 * v 7 + d 11 * r10 + 2 * d 2 * v 7 + d 20 + d 3 * v 7 + d 4 * v 5 + d 6 * r60 + d 6 * r61 * v 3 + d 6 * v 6 - d 8 * r40 + d 8 * v 3 - d 9 * r20 - 2 * r00 * v 7 - r10 * r60 - r10 * r61 * v 3 - r10 * v 6 + 2 * r20 * r40 - 2 * r20 * v 3 - v 10 - v 9,
    d 0 * v 8 + 2 * d 1 * v 8 - d 12 * r00 + d 2 * v 8 + d 21 + d 4 * r60 + d 4 * r61 * v 3 + d 7 * r40 - d 7 * v 3 - v 10,
    -2 * d 0 * v 9 - 2 * d 1 * v 9 + d 10 * r40 - d 10 * v 3 + d 10 * v 4 - d 11 * r20 - d 2 * v 9 - d 22 - d 3 * v 9 - d 5 * v 7 + d 7 * v 5 - d 8 * v 6 + d 9 * v 3 + 2 * r00 * v 9 + 2 * r20 * v 6 - r40 * v 3 + v 3 ^ 2 - v 3 * v 4 + v 11,
    2 * d 0 * v 11 + 2 * d 1 * v 11 - d 11 * v 4 + d 12 * r20 + d 12 * v 2 + d 2 * v 11 + d 24 + d 4 * v 9 + d 5 * v 10 - d 7 * v 7 + d 8 * v 8 - d 9 * v 6 - 2 * r00 * v 11 - r20 * v 8 - v 2 * v 8 + 2 * v 4 * v 6 - v 12,
    -d 0 * v 12 - d 1 * v 12 - d 10 * v 8 + d 11 * v 6 - d 12 * v 3 - d 25 - d 5 * v 11 + d 7 * v 9 + r00 * v 12 + v 3 * v 8 - v 6 ^ 2 - v 13,
    d 0 * v 13 - d 10 * v 10 + d 11 * v 7 - d 12 * v 5 + d 26 - d 6 * v 12 + d 8 * v 11 - d 9 * v 9 - r00 * v 13 - v 0 * v 13 + v 1 * v 12 + v 10 * v 3 - 2 * v 11 * v 2 + 2 * v 4 * v 9 - 2 * v 6 * v 7 + v 14]
  let f : I → P R := Sum.elim ![d 0, d 1, d 2, d 3, d 4, d 5, d 6, d 7, d 8, d 9, d 10, d 11, d 12, d 13, d 14, d 15, d 16, d 17, d 18, d 19, d 20, d 21, pp, d 23, d 24, d 25, d 26, qq] y
  have pd0 := fixed f (.inl 0) rfl
  have pd1 := fixed f (.inl 1) rfl
  have pd2 := fixed f (.inl 2) rfl
  have pd3 := fixed f (.inl 3) rfl
  have pd4 := fixed f (.inl 4) rfl
  have pd5 := fixed f (.inl 5) rfl
  have pd6 := fixed f (.inl 6) rfl
  have pd7 := fixed f (.inl 7) rfl
  have pd8 := fixed f (.inl 8) rfl
  have pd9 := fixed f (.inl 9) rfl
  have pd10 := fixed f (.inl 10) rfl
  have pd11 := fixed f (.inl 11) rfl
  have pd12 := fixed f (.inl 12) rfl
  have pd13 := fixed f (.inl 13) rfl
  have pd14 := fixed f (.inl 14) rfl
  have pd15 := fixed f (.inl 15) rfl
  have pd16 := fixed f (.inl 16) rfl
  have pd17 := fixed f (.inl 17) rfl
  have pd18 := fixed f (.inl 18) rfl
  have pd19 := fixed f (.inl 19) rfl
  have pd20 := fixed f (.inl 20) rfl
  have pd21 := fixed f (.inl 21) rfl
  have pd23 := fixed f (.inl 23) rfl
  have pd24 := fixed f (.inl 24) rfl
  have pd25 := fixed f (.inl 25) rfl
  have pd26 := fixed f (.inl 26) rfl
  have pr00 := (((((g2 f true).mul pd0.2).add ((g3 f true).mul pd1.2)).add ((g2 f true).mul pd2.2)).add pd3.2)
  have pr10 := (((pd0.2.mul pr00).sub pd13.2).sub (pr00.pow 2))
  have pr20 := ((((((pd0.2.neg).mul pr10).sub (pd1.2.mul pr10)).add pd14.2).sub (pd6.2.mul pr00)).add (pr00.mul pr10))
  have pr40 := ((((((((((g2 f true).neg).mul pd0.2).mul pr20).sub (((g2 f true).mul pd1.2).mul pr20)).add pd15.2).sub (pd2.2.mul pr20)).add (pd5.2.mul pr10)).sub (pd8.2.mul pr00)).add (((g2 f true).mul pr00).mul pr20))
  have pr60 := ((((((((((((g2 f true).neg).mul pd0.2).mul pr40).sub (((g2 f true).mul pd1.2).mul pr40)).add pd17.2).sub (pd2.2.mul pr40)).sub (pd3.2.mul pr40)).add (pd4.2.mul pr20)).add (pd7.2.mul pr10)).sub (pd9.2.mul pr00)).add (((g2 f true).mul pr00).mul pr40))
  have pr61 := ((((((g2 f true).mul pd0.2).add ((g2 f true).mul pd1.2)).add pd2.2).add pd3.2).sub ((g2 f true).mul pr00))
  have pr50 := (((((pd10.2.neg).mul pr00).add pd16.2).add (pd5.2.mul pr20)).sub pr60)
  have pr51 := (((((pd0.2.neg).sub pd1.2).sub pd2.2).add pr00).sub pr61)
  have pma := (((((((((g2 f true).mul pd0.2).mul pr61).add (((g2 f true).mul pd1.2).mul pr61)).add (((g2 f true).mul pd2.2).mul pr61)).add (pd3.2.mul pr61)).sub pd4.2).add pd5.2).sub (((g2 f true).mul pr00).mul pr61))
  have pmb := (((((((((((g2 f true).mul pd0.2).mul pr60).add (((g2 f true).mul pd1.2).mul pr60)).add (pd11.2.mul pr00)).sub pd19.2).add (((g2 f true).mul pd2.2).mul pr60)).add (pd3.2.mul pr60)).sub (pd5.2.mul pr40)).sub (pd7.2.mul pr20)).sub (((g2 f true).mul pr00).mul pr60))
  have pna := (((((pd0.2.mul pr51).add (((g2 f true).mul pd1.2).mul pr51)).add (pd2.2.mul pr51)).sub pd6.2).add pr10)
  have pnb := (((((((pd0.2.mul pr50).add (((g2 f true).mul pd1.2).mul pr50)).sub (pd10.2.mul pr10)).sub pd18.2).add (pd2.2.mul pr50)).add (pd8.2.mul pr20)).sub (pr20.pow 2))
  have pbb := (((((((((((((((((((((((((((g2 f true).neg).mul pd10.2).mul pr40).add ((pd11.2.mul pr10).mul pr61)).add (pd11.2.mul pr20)).sub ((pd12.2.mul pr00).mul pr51)).sub (pd12.2.mul pr10)).add (pd20.2.mul pr61)).add (pd21.2.mul pr51)).sub pd23.2).add ((pd4.2.mul pr50).mul pr61)).add ((pd4.2.mul pr51).mul pr60)).add ((((g2 f true).mul pd6.2).mul pr60).mul pr61)).add ((pd7.2.mul pr40).mul pr51)).sub (pd7.2.mul pr50)).sub ((pd8.2.mul pr40).mul pr61)).add (pd8.2.mul pr60)).sub ((pd9.2.mul pr20).mul pr61)).add (pd9.2.mul pr40)).sub (pma.mul pnb)).sub (pmb.mul pna)).add (((g2 f true).mul pna).mul pnb)).sub ((((g2 f true).mul pr10).mul pr60).mul pr61)).add ((((g2 f true).mul pr20).mul pr40).mul pr61)).sub (((g2 f true).mul pr20).mul pr60)).sub (pr40.pow 2))
  have pcc := ((((((((((pd10.2.add ((pd4.2.mul pr51).mul pr61)).add (pd6.2.mul (pr61.pow 2))).sub (pd7.2.mul pr51)).add (pd8.2.mul pr61)).sub pd9.2).sub (pma.mul pna)).add (pna.pow 2)).sub (pr10.mul (pr61.pow 2))).sub (((g2 f true).mul pr20).mul pr61)).add ((g2 f true).mul pr40))
  have pll := (pcc.mul (gc f true u))
  have pd22 := down f (.inl 22) ((pbb.neg).sub ((g3 f true).mul (pll.pow 2))) rfl
  have ppp := gf (.inl 22) pd22.1
  have paa := ((((((((((((((((((((pd10.2.mul (pr40.pow 2)).add ((pd11.2.mul pr10).mul pr60)).sub ((pd11.2.mul pr20).mul pr40)).sub ((pd12.2.mul pr00).mul pr50)).add (pd12.2.mul (pr20.pow 2))).add (pd20.2.mul pr60)).add (pd21.2.mul pr50)).sub (pd22.2.mul pr40)).add (pd24.2.mul pr20)).sub (pd25.2.mul pr10)).add (pd26.2.mul pr00)).add ((pd4.2.mul pr50).mul pr60)).add (pd6.2.mul (pr60.pow 2))).add ((pd7.2.mul pr40).mul pr50)).sub ((pd8.2.mul pr40).mul pr60)).sub ((pd9.2.mul pr20).mul pr60)).sub (pmb.mul pnb)).add (pnb.pow 2)).sub (pr10.mul (pr60.pow 2))).add ((((g2 f true).mul pr20).mul pr40).mul pr60))
  have pd27 := up f (.inl 27) ((paa.sub (pll.pow 3)).sub (pll.mul ppp)) rfl
  have pv0 := up f (.inr 0) (pr00.free.neg) rfl
  have pv1 := up f (.inr 1) (pr10.free.neg) rfl
  have pv2 := up f (.inr 2) (pr20.free.neg) rfl
  have pv3 := down f (.inr 3) pll.free rfl
  have pv4 := up f (.inr 4) ((pr40.free.neg).add pv3.2) rfl
  have pv5 := up f (.inr 5) ((pr50.free.neg).sub (pr51.free.mul pv3.2)) rfl
  have pv6 := up f (.inr 6) ((pr60.free.neg).sub (pr61.free.mul pv3.2)) rfl
  have pv7 := up f (.inr 7) ((pna.free.mul pv3.2).add pnb.free) rfl
  have pv8 := up f (.inr 8) (((((pma.free.mul pv3.2).add pmb.free).sub (pna.free.mul pv3.2)).sub pnb.free).add pv7.2) rfl
  have pv10 := down f (.inr 10) (((((((((pd0.2.free.mul pv8.2).add (((g2 f false).mul pd1.2.free).mul pv8.2)).sub (pd12.2.free.mul pr00.free)).add (pd2.2.free.mul pv8.2)).add pd21.2.free).add (pd4.2.free.mul pr60.free)).add ((pd4.2.free.mul pr61.free).mul pv3.2)).add (pd7.2.free.mul pr40.free)).sub (pd7.2.free.mul pv3.2)) rfl
  have pv9 := down f (.inr 9) ((((((((((((((((((((((g2 f false).mul pd0.2.free).mul pv7.2).add (((g2 f false).mul pd1.2.free).mul pv7.2)).add (pd11.2.free.mul pr10.free)).add (((g2 f false).mul pd2.2.free).mul pv7.2)).add pd20.2.free).add (pd3.2.free.mul pv7.2)).add (pd4.2.free.mul pv5.2)).add (pd6.2.free.mul pr60.free)).add ((pd6.2.free.mul pr61.free).mul pv3.2)).add (pd6.2.free.mul pv6.2)).sub (pd8.2.free.mul pr40.free)).add (pd8.2.free.mul pv3.2)).sub (pd9.2.free.mul pr20.free)).sub (((g2 f false).mul pr00.free).mul pv7.2)).sub (pr10.free.mul pr60.free)).sub ((pr10.free.mul pr61.free).mul pv3.2)).sub (pr10.free.mul pv6.2)).add (((g2 f false).mul pr20.free).mul pr40.free)).sub (((g2 f false).mul pr20.free).mul pv3.2)).sub pv10.2) rfl
  have pv11 := up f (.inr 11) (((((((((((((((((((((g2 f false).neg).mul pd0.2.free).mul pv9.2).sub (((g2 f false).mul pd1.2.free).mul pv9.2)).add (pd10.2.free.mul pr40.free)).sub (pd10.2.free.mul pv3.2)).add (pd10.2.free.mul pv4.2)).sub (pd11.2.free.mul pr20.free)).sub (pd2.2.free.mul pv9.2)).sub pd22.2.free).sub (pd3.2.free.mul pv9.2)).sub (pd5.2.free.mul pv7.2)).add (pd7.2.free.mul pv5.2)).sub (pd8.2.free.mul pv6.2)).add (pd9.2.free.mul pv3.2)).add (((g2 f false).mul pr00.free).mul pv9.2)).add (((g2 f false).mul pr20.free).mul pv6.2)).sub (pr40.free.mul pv3.2)).add (pv3.2.pow 2)).sub (pv3.2.mul pv4.2)) rfl
  have pv12 := down f (.inr 12) ((((((((((((((((((g2 f false).mul pd0.2.free).mul pv11.2).add (((g2 f false).mul pd1.2.free).mul pv11.2)).sub (pd11.2.free.mul pv4.2)).add (pd12.2.free.mul pr20.free)).add (pd12.2.free.mul pv2.2)).add (pd2.2.free.mul pv11.2)).add pd24.2.free).add (pd4.2.free.mul pv9.2)).add (pd5.2.free.mul pv10.2)).sub (pd7.2.free.mul pv7.2)).add (pd8.2.free.mul pv8.2)).sub (pd9.2.free.mul pv6.2)).sub (((g2 f false).mul pr00.free).mul pv11.2)).sub (pr20.free.mul pv8.2)).sub (pv2.2.mul pv8.2)).add (((g2 f false).mul pv4.2).mul pv6.2)) rfl
  have pv13 := down f (.inr 13) ((((((((((((pd0.2.free.neg).mul pv12.2).sub (pd1.2.free.mul pv12.2)).sub (pd10.2.free.mul pv8.2)).add (pd11.2.free.mul pv6.2)).sub (pd12.2.free.mul pv3.2)).sub pd25.2.free).sub (pd5.2.free.mul pv11.2)).add (pd7.2.free.mul pv9.2)).add (pr00.free.mul pv12.2)).add (pv3.2.mul pv8.2)).sub (pv6.2.pow 2)) rfl
  have pv14 := up f (.inr 14) (((((((((((((((pd0.2.free.mul pv13.2).sub (pd10.2.free.mul pv10.2)).add (pd11.2.free.mul pv7.2)).sub (pd12.2.free.mul pv5.2)).add pd26.2.free).sub (pd6.2.free.mul pv12.2)).add (pd8.2.free.mul pv11.2)).sub (pd9.2.free.mul pv9.2)).sub (pr00.free.mul pv13.2)).sub (pv0.2.mul pv13.2)).add (pv1.2.mul pv12.2)).add (pv10.2.mul pv3.2)).sub (((g2 f false).mul pv11.2).mul pv2.2)).add (((g2 f false).mul pv4.2).mul pv9.2)).sub (((g2 f false).mul pv6.2).mul pv7.2)) rfl
  have allp : ∀ i, Pair f i := by
    rintro (i|i)
    · fin_cases i
      · exact pd0
      · exact pd1
      · exact pd2
      · exact pd3
      · exact pd4
      · exact pd5
      · exact pd6
      · exact pd7
      · exact pd8
      · exact pd9
      · exact pd10
      · exact pd11
      · exact pd12
      · exact pd13
      · exact pd14
      · exact pd15
      · exact pd16
      · exact pd17
      · exact pd18
      · exact pd19
      · exact pd20
      · exact pd21
      · exact pd22
      · exact pd23
      · exact pd24
      · exact pd25
      · exact pd26
      · exact pd27
    · fin_cases i
      · exact pv0
      · exact pv1
      · exact pv2
      · exact pv3
      · exact pv4
      · exact pv5
      · exact pv6
      · exact pv7
      · exact pv8
      · exact pv9
      · exact pv10
      · exact pv11
      · exact pv12
      · exact pv13
      · exact pv14
  obtain ⟨g,hf,hg,hi⟩ := invert allp
  refine ⟨f,g,hf,hg,hi,?_⟩
  have hll : 3 * ll = cc := by
    have h : (3 : P R) * C u = 1 := by simpa only [map_mul,map_one,map_ofNat] using congrArg (C : R →+* P R) hu
    change 3 * (cc * C u) = cc
    rw [mul_left_comm,h,mul_one]
  exact normal d v y r00 r10 r20 r40 r60 r61 r50 r51 ma mb na nb aa bb cc ll pp qq
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hll rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

set_option maxHeartbeats 2000000 in
private theorem raw_eq (d : Fin 28 → A) (v : Fin 15 → A)
    (p : (Fin 6 → A) × (L → A))
    (hp : p = (word v).reverse.foldl step (0, fun b => if b = -th then 1 else 0)) :
    d 0 * p.1 1 + d 1 * p.1 0 + d 2 * p.1 2 + d 3 * p.1 3 +
    p.2 (e 1) + p.2 (e 0) + p.2 (e 2) + p.2 (e 3) +
      (∑ i : Fin 24, d (Fin.natAdd 4 i) * p.2 (-(beta i))) = raw d v := by
  simp only [Fin.sum_univ_succ, univ_eq_empty, sum_empty, add_zero]
  change d 0 * p.1 1 + d 1 * p.1 0 +
    d 2 * p.1 2 + d 3 * p.1 3 +
    p.2 (e 1) + p.2 (e 0) + p.2 (e 2) + p.2 (e 3) +
    (d 4 * p.2 (-(beta 0)) +
    (d 5 * p.2 (-(beta 1)) +
    (d 6 * p.2 (-(beta 2)) +
    (d 7 * p.2 (-(beta 3)) +
    (d 8 * p.2 (-(beta 4)) +
    (d 9 * p.2 (-(beta 5)) +
    (d 10 * p.2 (-(beta 6)) +
    (d 11 * p.2 (-(beta 7)) +
    (d 12 * p.2 (-(beta 8)) +
    (d 13 * p.2 (-(beta 9)) +
    (d 14 * p.2 (-(beta 10)) +
    (d 15 * p.2 (-(beta 11)) +
    (d 16 * p.2 (-(beta 12)) +
    (d 17 * p.2 (-(beta 13)) +
    (d 18 * p.2 (-(beta 14)) +
    (d 19 * p.2 (-(beta 15)) +
    (d 20 * p.2 (-(beta 16)) +
    (d 21 * p.2 (-(beta 17)) +
    (d 22 * p.2 (-(beta 18)) +
    (d 23 * p.2 (-(beta 19)) +
    (d 24 * p.2 (-(beta 20)) +
    (d 25 * p.2 (-(beta 21)) +
    (d 26 * p.2 (-(beta 22)) +
    (d 27 * p.2 (-(beta 23)))))))))))))))))))))))))) = _
  rw [hp, ← out_run]
  clear hp p
  simp only [raw, coord0, coord1, coord2, coord3, coord4, coord5, coord6, coord7, coord8, coord9, coord10, coord11, coord12, coord13, coord14, coord15, coord16, coord17, coord18, coord19, coord20, coord21, coord22, coord23, coord24, coord25, coord26, coord27, coord28, coord29, coord30, coord31]
  grind

end
end FCC



set_option maxHeartbeats 2000000 in
theorem Conjectures.LanglandsBridges.FullContactCubicChart : (by
  classical
  exact
    ∀ (R : Type) [CommRing R], IsUnit (3 : R) →
      let I := Fin 28 ⊕ Fin 15
      let A := MvPolynomial I R
      let X : I → A := MvPolynomial.X
      let d := fun i : Fin 28 => X (Sum.inl i)
      let v := fun i : Fin 15 => X (Sum.inr i)
      let wt : I → ℕ := Sum.elim
        ![1,1,1,1,2,2,2,3,3,4,4,5,6,2,3,4,5,5,6,6,7,7,8,8,9,10,11,12]
        ![1,2,3,4,4,5,5,6,6,7,7,8,9,10,11]
      let L := Fin 6 → ℤ
      let e := fun i j : Fin 6 => if j = i then (1 : ℤ) else 0
      let θ : L := ![3,2,2,1,2,1]
      let flip := fun a : L => ![a 0,a 1,a 4,a 5,a 2,a 3]
      let B := fun a b : L => (∑ i, a i * b i) -
        a 0 * b 1 - a 0 * b 2 - a 2 * b 3 - a 0 * b 4 - a 4 * b 5
      ∀ β : Fin 24 → L,
        β = ![![0,0,0,1,0,0],![0,0,1,0,0,0],![1,0,0,0,0,0],
          ![0,0,1,1,0,0],![1,0,0,0,1,0],![1,0,1,1,0,0],
          ![1,0,1,0,1,0],![1,0,1,0,1,1],![1,0,1,1,1,1],
          ![0,1,0,0,0,0],![1,1,0,0,0,0],![1,1,1,0,0,0],
          ![1,1,1,0,1,0],![1,1,1,1,0,0],![2,1,1,0,1,0],
          ![1,1,1,1,1,0],![2,1,1,1,1,0],![1,1,1,1,1,1],
          ![2,1,2,1,1,0],![2,1,1,1,1,1],![2,1,2,1,1,1],
          ![2,1,2,1,2,1],![3,1,2,1,2,1],θ] →
        let step := fun (p : (Fin 6 → A) × (L → A)) (x : L × A) =>
          let a := x.1
          let z := x.2
          let h := ∑ i, ((B a (e i) + B (e i) a : ℤ) : A) * p.1 i
          ((fun i : Fin 6 => p.1 i - z * p.2 (-a) * (a i : A)),
           (fun b : L => if B b b = 1 then p.2 b +
             (if b = a then z ^ 2 * p.2 (-a) - z * h else 0) +
             (if B (b - a) (b - a) = 1 then
               (if B a (b - a) % 2 = 0 then z else -z) * p.2 (b - a)
              else 0) else 0))
        let word := (List.ofFn (fun i : Fin 15 => i)).flatMap (fun i =>
          let a := β (Fin.natAdd 9 i)
          if flip a = a then [(a,v i)] else [(a,v i),(flip a,v i)])
        ∀ (p : (Fin 6 → A) × (L → A)) (H : A),
          p = word.reverse.foldl step (0,fun b => if b = -θ then 1 else 0) →
          H = d 0 * p.1 1 + d 1 * p.1 0 + d 2 * p.1 2 + d 3 * p.1 3 +
            p.2 (e 1) + p.2 (e 0) + p.2 (e 2) + p.2 (e 3) +
            (∑ i : Fin 24, d (Fin.natAdd 4 i) * p.2 (-(β i))) →
          let quad := fun {S : Type} [CommRing S] (x : Fin 15 → S) =>
            x 0 * x 14 + x 1 * x 13 + x 2 * x 12 + x 4 * x 11 +
            x 5 * x 10 + x 6 * x 9 + x 7 * x 8
          let weight := fun f : I → A =>
            (∀ i, ∀ m ∈ (f i).support, (∑ j, wt j * m j) = wt i) ∧
            (∀ i, ∀ m ∈ (f (Sum.inl i)).support, ∀ j, m (Sum.inr j) = 0)
          ∃ f g : I → A, weight f ∧ weight g ∧
            (∀ i, MvPolynomial.eval₂Hom MvPolynomial.C f (g i) = X i ∧
              MvPolynomial.eval₂Hom MvPolynomial.C g (f i) = X i) ∧
            let y := fun i : Fin 15 => f (Sum.inr i)
            let P := f (Sum.inl 22)
            let Q := f (Sum.inl 27)
            H = quad y + (y 3) ^ 3 + P * y 3 + Q ∧
            ∀ (S : Type) [CommRing S] [Algebra R S] (m n : ℕ), 0 < m →
              ∀ (a l : Fin m → I → S) (z : Fin m → S) (b : Fin 4 → S)
                (u : Fin n → S) (M : Matrix (Fin 4) (Fin n) S),
                let E := fun (i : Fin m) (h : A) => MvPolynomial.aeval (a i) h
                let grad := fun i j => E i (MvPolynomial.pderiv (Sum.inr j) H)
                let D := fun (i : Fin m) (h : A) =>
                  ∑ j, l i j * E i (MvPolynomial.pderiv j h)
                let w := fun i j => E i (y j)
                ((∀ h : Fin n → S, (∑ j, u j * h j) = 0) ∧ b + M.mulVec u = 0 ∧
                  (∀ i, E i H = 0 ∧ (∀ j, z i * grad i j = 0) ∧ z i * D i H = 0) ↔
                  b = 0 ∧ u = 0 ∧ ∀ i,
                    quad (w i) + w i 3 ^ 3 + E i P * w i 3 + E i Q = 0 ∧
                    (∀ j, j ≠ 3 → z i * w i j = 0) ∧
                    z i * (3 * w i 3 ^ 2 + E i P) = 0 ∧
                    z i * (w i 3 * D i P + D i Q) = 0) ∧
                let t : Fin m → MvPolynomial (Fin m) S := MvPolynomial.X
                let c : A → Fin m → MvPolynomial (Fin m) S := fun h i => MvPolynomial.C (E i h)
                let J := Ideal.span
                  ({p : MvPolynomial (Fin m) S | ∃ i, p = t i ^ 3 + c P i * t i + c Q i ∨
                     p = 3 * t i ^ 2 + c P i ∨
                     p = t i * MvPolynomial.C (D i P) + MvPolynomial.C (D i Q)})
                Submodule.span S (Set.range (fun F : Finset (Fin m) =>
                  Ideal.Quotient.mk J (∏ i ∈ F, t i))) = ⊤) := by
  intro R inst h3 I A X d v wt L e θ flip B β hβ
  subst β
  intro step word p H hp hH quad weight
  obtain ⟨f,g,hf,hg,hi,hn⟩ := FCC.chart h3
  have eqH := FCC.raw_eq d v p hp
  have he : FCC.raw d v = FCC.poly f := hn
  have heq : H = FCC.poly f := hH.trans (eqH.trans he)
  rw [heq]
  refine ⟨f,g,hf,hg,hi,rfl,?_⟩
  intro S instS alg m n _ a l z b u M E grad D w
  constructor
  · rw [FCC.simple]
    have aux (i : Fin m) :
        (E i (FCC.poly f) = 0 ∧ (∀ j, z i * grad i j = 0) ∧ z i * D i (FCC.poly f) = 0) ↔
        (quad (w i) + w i 3 ^ 3 + E i (f (.inl 22)) * w i 3 + E i (f (.inl 27)) = 0 ∧
          (∀ j, j ≠ 3 → z i * w i j = 0) ∧
          z i * (3 * w i 3 ^ 2 + E i (f (.inl 22))) = 0 ∧
          z i * (w i 3 * D i (f (.inl 22)) + D i (f (.inl 27))) = 0) := by
      let φ := (MvPolynomial.aeval (R := R) (a i)).toRingHom
      have ha : E i (FCC.poly f) =
          quad (w i) + w i 3 ^ 3 + E i (f (.inl 22)) * w i 3 + E i (f (.inl 27)) := by
        simp only [E,w,FCC.poly,FCC.quad,quad,map_add,map_mul,map_pow]
      rw [ha]
      apply and_congr_right
      intro _
      have gg : (∀ j, z i * grad i j = 0) ↔ FCC.eqs f φ (z i) :=
        FCC.grad_iff hf hg hi φ (z i)
      rw [gg]
      constructor
      · rintro ⟨h,hd⟩
        exact ⟨h.1,h.2,(FCC.leg φ (z i) h (l i)).symm.trans hd⟩
      · rintro ⟨h1,h2,hd⟩
        exact ⟨⟨h1,h2⟩,(FCC.leg φ (z i) ⟨h1,h2⟩ (l i)).trans hd⟩
    constructor
    · rintro ⟨hu,hb,h⟩
      exact ⟨by simpa [hu] using hb,hu,fun i => (aux i).mp (h i)⟩
    · rintro ⟨hb,hu,h⟩
      exact ⟨hu,by simp [hu,hb],fun i => (aux i).mpr (h i)⟩
  · intro t c J
    have hs : IsUnit (3 : S) := by simpa only [map_ofNat] using h3.map (algebraMap R S)
    apply FCC.powers J hs (fun i => E i (f (.inl 22)))
    intro i
    exact Ideal.subset_span ⟨i,Or.inr (Or.inl rfl)⟩
