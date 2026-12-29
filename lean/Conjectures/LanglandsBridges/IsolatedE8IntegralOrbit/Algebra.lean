import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/- Jihao Liu, Global Langlands functoriality over function fields,
   liuxiv:2612.0205v1, Theorem 45.12(3), pp. 2581–2583.
   The root signs and indices are those of the frozen statement.
   All finite certificates use kernel reduction. -/

/- Base -/
section
namespace LiuA45
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
abbrev R := Fin 8 → ℤ
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
abbrev T := R × Nat × Int
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def D (a b : R) : Int :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4 + a 5 * b 5 + a 6 * b 6 + a 7 * b 7 -
    a 0 * b 1 - a 0 * b 2 - a 2 * b 3 - a 0 * b 4 - a 4 * b 5 - a 5 * b 6 - a 6 * b 7
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def e (i j : Fin 8) : ℤ := if i = j then 1 else 0
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def θ : R := ![3,2,2,1,2,1,0,0]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def insertTerm (t : T) : List T → List T
| [] => [t]
| x::xs => if t.1 = x.1 ∧ t.2.1 = x.2.1 then
    let z := (t.2.2 + x.2.2) % 3
    if z = 0 then xs else (t.1,t.2.1,z)::xs
  else x :: insertTerm t xs
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def act (v : List T) (p : T) : List T :=
  v.foldl (fun u x =>
    let b := p.1 + x.1
    if D b b = 1 then
      let z := p.2.2 * x.2.2
      insertTerm (b,p.2.1+x.2.1,(if D p.1 x.1 % 2 == 0 then z else -z) % 3) u
    else u) v
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def initial : List T := (θ,1,1) :: (List.finRange 8).map fun i => (-e i,0,1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def checks (v : List T) : List T → Bool
| [] => true
| p::ps => D p.1 p.1 == 1 && v.all (fun x => decide (x.1 ≠ -p.1)) && checks (act v p) ps
end LiuA45
end

/- Roots -/
section
namespace LiuA45
set_option maxHeartbeats 2400000 in
def H (x y : R) := D x y + D y x
set_option maxHeartbeats 2400000 in
theorem dsq (x : R) :
  120 * D x x =
    2 * x 0 ^ 2 + 30 * (2*x 1 - x 0)^2 +
    30 * (2*x 3 - x 2)^2 + 10 * (3*x 2 - 2*x 0)^2 +
    30 * (2*x 7 - x 6)^2 + 10 * (3*x 6 - 2*x 5)^2 +
    5 * (4*x 5 - 3*x 4)^2 + 3 * (5*x 4 - 4*x 0)^2 := by
  unfold D
  ring
set_option maxHeartbeats 2400000 in
theorem dpos (x : R) (hx : x ≠ 0) : 1 ≤ D x x := by
  by_contra! h
  apply hx
  have a := dsq x
  have z (t : ℤ) (ht : t^2 ≤ 0) : t = 0 := by
    have hp := sq_nonneg t
    exact sq_eq_zero_iff.mp (by omega)
  have b := sq_nonneg (x 0)
  have c := sq_nonneg (2*x 1 - x 0)
  have d := sq_nonneg (2*x 3 - x 2)
  have e := sq_nonneg (3*x 2 - 2*x 0)
  have f := sq_nonneg (2*x 7 - x 6)
  have g := sq_nonneg (3*x 6 - 2*x 5)
  have i := sq_nonneg (4*x 5 - 3*x 4)
  have j := sq_nonneg (5*x 4 - 4*x 0)
  have b' := z (x 0) (by omega)
  have c' := z (2*x 1 - x 0) (by omega)
  have d' := z (2*x 3 - x 2) (by omega)
  have e' := z (3*x 2 - 2*x 0) (by omega)
  have f' := z (2*x 7 - x 6) (by omega)
  have g' := z (3*x 6 - 2*x 5) (by omega)
  have i' := z (4*x 5 - 3*x 4) (by omega)
  have j' := z (5*x 4 - 4*x 0) (by omega)
  funext t
  fin_cases t <;> simp <;> omega
end LiuA45
end

/- Sign -/
section
namespace LiuA45
set_option maxHeartbeats 1800000 in
def ht (x : R) := ∑ i, x i
set_option maxHeartbeats 1800000 in
theorem diff (x y : R) : D (x-y) (x-y) = D x x + D y y - H x y := by
  simp only [H,D,Pi.sub_apply]; ring

set_option maxHeartbeats 1800000 in
theorem cross (x y : R) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (h : ∀ i, x i*y i = 0) : D x y ≤ 0 := by
  have m (i j : Fin 8) := mul_nonneg (hx i) (hy j)
  simp only [D,h]
  have a := m 0 1
  have b := m 0 2
  have c := m 2 3
  have d := m 0 4
  have e := m 4 5
  have f := m 5 6
  have g := m 6 7
  omega
set_option maxHeartbeats 1800000 in
theorem sign (x : R) (hr : D x x = 1) (hh : 0 < ht x) : ∀ i, 0 ≤ x i := by
  let p : R := fun i => max (x i) 0
  let n : R := fun i => max (-x i) 0
  have hp (i : Fin 8) : 0 ≤ p i := le_max_right _ _
  have hn (i : Fin 8) : 0 ≤ n i := le_max_right _ _
  have hpn (i : Fin 8) : p i * n i = 0 := by
    apply mul_eq_zero.mpr
    unfold p n; omega
  have he : p-n=x := by funext i; simp [p,n] <;> omega
  have hp0 : p ≠ 0 := by
    intro h
    apply not_le.mpr hh
    apply Finset.sum_nonpos
    intro i _
    have hi := congrFun h i
    simp [p] at hi; omega
  have hn0 : n = 0 := by
    by_contra h
    have a := dpos p hp0
    have b := dpos n h
    have c := cross p n hp hn hpn
    have d := cross n p hn hp (by intro i; rw [mul_comm]; exact hpn i)
    have z := diff p n
    rw [he,hr,H] at z
    omega
  rw [hn0,sub_zero] at he
  exact he ▸ hp
set_option maxHeartbeats 1800000 in
theorem sum_pair (x : R) : (∑ i, x i * H x (e i)) = 2 * D x x := by
  simp +decide [Fin.sum_univ_eight,H,D,e]
  ring
set_option maxHeartbeats 1800000 in
theorem root_e (i : Fin 8) : D (e i) (e i) = 1 := by fin_cases i <;> decide
set_option maxHeartbeats 1800000 in
theorem pred_root (x : R) (hr : D x x = 1) (hx : ∀ i, 0 ≤ x i)
    (hs : ∀ i, x ≠ e i) :
    ∃ i, 0 < x i ∧ D (x - e i) (x - e i) = 1 := by
  have a : ∃ i, 0 < x i * H x (e i) := by
    by_contra! h
    have t : (∑ i, x i * H x (e i)) ≤ 0 := Finset.sum_nonpos (fun i _ => h i)
    rw [sum_pair,hr] at t
    omega
  obtain ⟨i,hi⟩ := a
  have b := hx i
  have c := dpos _ (sub_ne_zero.mpr (hs i))
  rw [diff,hr,root_e] at c
  rcases mul_pos_iff.mp hi with h|h
  · exact ⟨i,h.1,by rw [diff,hr,root_e]; omega⟩
  · omega
end LiuA45
end

/- Layer -/
section
namespace LiuA45
set_option maxHeartbeats 1200000 in
def Covers (h : ℤ) (l : List R) : Prop := ∀ x, D x x = 1 → ht x = h → x ∈ l
set_option maxHeartbeats 1200000 in
def ClosedTo (l m : List R) : Bool :=
  l.all fun x => (List.finRange 8).all fun i =>
    decide (D (x+e i) (x+e i) ≠ 1 ∨ x + e i ∈ m)
set_option maxHeartbeats 1200000 in
theorem hte (i : Fin 8) : ht (e i) = 1 := by simp [ht,e]
set_option maxHeartbeats 1200000 in
theorem next (h : ℤ) (l m : List R) (hc : Covers h l)
    (hh : 1 ≤ h) (htest : ClosedTo l m = true) : Covers (h+1) m := by
  intro x hr hx
  have hns (i : Fin 8) : x ≠ e i := by intro he; rw [he, hte] at hx; omega
  obtain ⟨i,_,hi⟩ := pred_root x hr (sign x hr (by omega)) hns
  have hp : ht (x-e i) = h := by
    have he : ht (x-e i) = ht x - ht (e i) := by simp [ht,Finset.sum_sub_distrib]
    rw [he,hx,hte]; omega
  have ht' := List.all_eq_true.mp (List.all_eq_true.mp htest _ (hc _ hi hp)) i (by simp)
  simpa [hr] using ht'
set_option maxHeartbeats 1200000 in
def simple := (List.finRange 8).map e
set_option maxHeartbeats 1200000 in
theorem cover1 : Covers 1 simple := by
  intro x hr hx
  by_contra h
  have hns (i : Fin 8) : x ≠ e i := by intro he; apply h; simp [simple,he]
  have hs := sign x hr (by omega)
  obtain ⟨i,hi,_⟩ := pred_root x hr hs hns
  have ht' : ht (x-e i) = 0 := by
    have he : ht (x-e i) = ht x - ht (e i) := by simp [ht,Finset.sum_sub_distrib]
    rw [he,hx,hte]; omega
  have hnn (j : Fin 8) : 0 ≤ (x-e i) j := by
    simp only [Pi.sub_apply,e]; split
    next he => subst j; omega
    next => simpa using hs j
  apply hns i
  apply sub_eq_zero.mp
  funext j
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnn j)).mp ht' j (by simp)
end LiuA45
end

/- Layers -/
section
namespace LiuA45
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
abbrev roots1 := simple
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots2 : List R := [![0,0,0,0,0,0,1,1],![0,0,0,0,0,1,1,0],![0,0,0,0,1,1,0,0],![0,0,1,1,0,0,0,0],![1,0,0,0,1,0,0,0],![1,0,1,0,0,0,0,0],![1,1,0,0,0,0,0,0]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover2 : Covers 2 roots2 := next 1 _ _ cover1 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots3 : List R := [![0,0,0,0,0,1,1,1],![0,0,0,0,1,1,1,0],![1,0,0,0,1,1,0,0],![1,0,1,0,1,0,0,0],![1,0,1,1,0,0,0,0],![1,1,0,0,1,0,0,0],![1,1,1,0,0,0,0,0]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover3 : Covers 3 roots3 := next 2 _ _ cover2 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots4 : List R := [![0,0,0,0,1,1,1,1],![1,0,0,0,1,1,1,0],![1,0,1,0,1,1,0,0],![1,0,1,1,1,0,0,0],![1,1,0,0,1,1,0,0],![1,1,1,0,1,0,0,0],![1,1,1,1,0,0,0,0]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover4 : Covers 4 roots4 := next 3 _ _ cover3 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots5 : List R := [![1,0,0,0,1,1,1,1],![1,0,1,0,1,1,1,0],![1,0,1,1,1,1,0,0],![1,1,0,0,1,1,1,0],![1,1,1,0,1,1,0,0],![1,1,1,1,1,0,0,0],![2,1,1,0,1,0,0,0]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover5 : Covers 5 roots5 := next 4 _ _ cover4 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots6 : List R := [![1,0,1,0,1,1,1,1],![1,0,1,1,1,1,1,0],![1,1,0,0,1,1,1,1],![1,1,1,0,1,1,1,0],![1,1,1,1,1,1,0,0],![2,1,1,0,1,1,0,0],![2,1,1,1,1,0,0,0]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover6 : Covers 6 roots6 := next 5 _ _ cover5 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots7 : List R := [![1,0,1,1,1,1,1,1],![1,1,1,0,1,1,1,1],![1,1,1,1,1,1,1,0],![2,1,1,0,1,1,1,0],![2,1,1,0,2,1,0,0],![2,1,1,1,1,1,0,0],![2,1,2,1,1,0,0,0]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover7 : Covers 7 roots7 := next 6 _ _ cover6 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots8 : List R := [![1,1,1,1,1,1,1,1],![2,1,1,0,1,1,1,1],![2,1,1,0,2,1,1,0],![2,1,1,1,1,1,1,0],![2,1,1,1,2,1,0,0],![2,1,2,1,1,1,0,0]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover8 : Covers 8 roots8 := next 7 _ _ cover7 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots9 : List R := [![2,1,1,0,2,1,1,1],![2,1,1,0,2,2,1,0],![2,1,1,1,1,1,1,1],![2,1,1,1,2,1,1,0],![2,1,2,1,1,1,1,0],![2,1,2,1,2,1,0,0]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover9 : Covers 9 roots9 := next 8 _ _ cover8 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots10 : List R := [![2,1,1,0,2,2,1,1],![2,1,1,1,2,1,1,1],![2,1,1,1,2,2,1,0],![2,1,2,1,1,1,1,1],![2,1,2,1,2,1,1,0],![3,1,2,1,2,1,0,0]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover10 : Covers 10 roots10 := next 9 _ _ cover9 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots11 : List R := [![2,1,1,0,2,2,2,1],![2,1,1,1,2,2,1,1],![2,1,2,1,2,1,1,1],![2,1,2,1,2,2,1,0],![3,1,2,1,2,1,1,0],![3,2,2,1,2,1,0,0]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover11 : Covers 11 roots11 := next 10 _ _ cover10 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots12 : List R := [![2,1,1,1,2,2,2,1],![2,1,2,1,2,2,1,1],![3,1,2,1,2,1,1,1],![3,1,2,1,2,2,1,0],![3,2,2,1,2,1,1,0]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover12 : Covers 12 roots12 := next 11 _ _ cover11 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots13 : List R := [![2,1,2,1,2,2,2,1],![3,1,2,1,2,2,1,1],![3,1,2,1,3,2,1,0],![3,2,2,1,2,1,1,1],![3,2,2,1,2,2,1,0]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover13 : Covers 13 roots13 := next 12 _ _ cover12 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots14 : List R := [![3,1,2,1,2,2,2,1],![3,1,2,1,3,2,1,1],![3,2,2,1,2,2,1,1],![3,2,2,1,3,2,1,0]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover14 : Covers 14 roots14 := next 13 _ _ cover13 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots15 : List R := [![3,1,2,1,3,2,2,1],![3,2,2,1,2,2,2,1],![3,2,2,1,3,2,1,1],![4,2,2,1,3,2,1,0]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover15 : Covers 15 roots15 := next 14 _ _ cover14 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots16 : List R := [![3,1,2,1,3,3,2,1],![3,2,2,1,3,2,2,1],![4,2,2,1,3,2,1,1],![4,2,3,1,3,2,1,0]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover16 : Covers 16 roots16 := next 15 _ _ cover15 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots17 : List R := [![3,2,2,1,3,3,2,1],![4,2,2,1,3,2,2,1],![4,2,3,1,3,2,1,1],![4,2,3,2,3,2,1,0]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover17 : Covers 17 roots17 := next 16 _ _ cover16 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots18 : List R := [![4,2,2,1,3,3,2,1],![4,2,3,1,3,2,2,1],![4,2,3,2,3,2,1,1]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover18 : Covers 18 roots18 := next 17 _ _ cover17 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots19 : List R := [![4,2,2,1,4,3,2,1],![4,2,3,1,3,3,2,1],![4,2,3,2,3,2,2,1]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover19 : Covers 19 roots19 := next 18 _ _ cover18 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots20 : List R := [![4,2,3,1,4,3,2,1],![4,2,3,2,3,3,2,1]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover20 : Covers 20 roots20 := next 19 _ _ cover19 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots21 : List R := [![4,2,3,2,4,3,2,1],![5,2,3,1,4,3,2,1]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover21 : Covers 21 roots21 := next 20 _ _ cover20 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots22 : List R := [![5,2,3,2,4,3,2,1],![5,3,3,1,4,3,2,1]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover22 : Covers 22 roots22 := next 21 _ _ cover21 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots23 : List R := [![5,2,4,2,4,3,2,1],![5,3,3,2,4,3,2,1]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover23 : Covers 23 roots23 := next 22 _ _ cover22 (by decide) (by decide +kernel)
end LiuA45
end

/- Pair -/
section
namespace LiuA45
set_option maxHeartbeats 1500000 in
theorem Dneg_left (a b : R) : D (-a) b = -D a b := by simp only [D,Pi.neg_apply]; ring
set_option maxHeartbeats 1500000 in
theorem Dneg_right (a b : R) : D a (-b) = -D a b := by simp only [D,Pi.neg_apply]; ring
set_option maxHeartbeats 1500000 in
theorem Dadd_left (a b c : R) : D (a+b) c = D a c + D b c := by simp only [D,Pi.add_apply]; ring
set_option maxHeartbeats 1500000 in
theorem Dadd_right (a b c : R) : D a (b+c) = D a b + D a c := by simp only [D,Pi.add_apply]; ring
set_option maxHeartbeats 1500000 in
theorem Dneg (a : R) : D (-a) (-a) = D a a := by rw [Dneg_left,Dneg_right,neg_neg]
set_option maxHeartbeats 1500000 in
theorem Hsymm (a b : R) : H a b = H b a := add_comm _ _
set_option maxHeartbeats 1500000 in
theorem Hneg (a b : R) : H a (-b) = - H a b := by rw [H,H,Dneg_left,Dneg_right]; omega
set_option maxHeartbeats 1500000 in
theorem Hsum (a b c : R) : H a (b+c) = H a b + H a c := by rw [H,H,H,Dadd_left,Dadd_right]; omega
set_option maxHeartbeats 1500000 in
theorem plus (a b : R) : D (a+b) (a+b) = D a a + D b b + H a b := by
  rw [Dadd_left,Dadd_right,Dadd_right,H]; omega
set_option maxHeartbeats 1500000 in
theorem pair_range (a b : R) (ha : D a a = 1) (hb : D b b = 1)
    (hne : a ≠ b) (hop : a ≠ -b) : -1 ≤ H a b ∧ H a b ≤ 1 := by
  have h := dpos _ (sub_ne_zero.mpr hne)
  have g := dpos _ (sub_ne_zero.mpr hop)
  rw [diff,ha,hb] at h
  rw [diff,ha,Dneg,hb,Hneg] at g
  omega
set_option maxHeartbeats 1500000 in
theorem simple_pair (a : R) (i : Fin 8) (ha : D a a = 1)
    :
    D (a-e i) (a-e i) = 1 ↔ H a (e i) = 1 := by
  rw [diff,ha,root_e]; omega
set_option maxHeartbeats 1500000 in
theorem one_step (a b : R) (ha : D a a = 1) (hb : D b b = 1)
    (hr : D (b-a) (b-a) = 1) : D (b-a-a) (b-a-a) ≠ 1 := by
  rw [diff,ha,hb,Hsymm] at hr
  rw [diff,diff,ha,hb,sub_eq_add_neg b a,Hsymm (b + -a),Hsum,Hneg,(show H a a = 2 by simp [H,ha]),Hsymm b a]
  omega
end LiuA45
end

/- Eval -/
section
namespace LiuA45
variable {K : Type} [CommRing K] (c : K)
set_option maxHeartbeats 500000 in
def val (x : T) : K := (x.2.2 : K) * c^x.2.1
set_option maxHeartbeats 500000 in
def term (x : T) (b : R) : K := if x.1 = b then val c x else 0
set_option maxHeartbeats 500000 in
def ev : List T → R → K
  | [], _ => 0
  | x::xs, b => term c x b + ev xs b

set_option maxHeartbeats 500000 in
theorem mod3 (h3 : (3 : K) = 0) (x : ℤ) : ((x % 3 : ℤ) : K) = (x : K) := by
  have he := congrArg (fun z : ℤ => (z : K)) (Int.emod_add_mul_ediv x 3)
  simpa [h3] using he

set_option maxHeartbeats 500000 in
theorem ev_insert (h3 : (3 : K) = 0) (t : T) (v : List T) (b : R) :
    ev c (insertTerm t v) b = term c t b + ev c v b := by
  induction v with
  | nil => simp [insertTerm,ev]
  | cons x xs ih =>
    rw [insertTerm, ev]
    split
    next h =>
      obtain ⟨h₁,h₂⟩ := h
      dsimp only
      split
      next hz =>
        have he := mod3 h3 (t.2.2+x.2.2)
        rw [hz, Int.cast_zero, Int.cast_add] at he
        rw [← add_assoc]
        by_cases hb : x.1 = b
        · simp only [term, h₁, hb, ite_true, val, h₂, ← add_mul, ← he, zero_mul, zero_add]
        · simp [term,h₁,hb]
      next hz =>
        rw [ev, ← add_assoc (term c t b)]
        by_cases hb : x.1 = b
        · simp only [term,h₁,hb,ite_true,val,h₂,mod3 h3,Int.cast_add,add_mul]
        · simp [term,h₁,hb]
    next h =>
      rw [ev, ih, add_left_comm]

set_option maxHeartbeats 500000 in
def update (p : T) (u : List T) (x : T) : List T :=
  let b := p.1 + x.1
  if D b b = 1 then
    let z := p.2.2 * x.2.2
    insertTerm (b,p.2.1+x.2.1,(if D p.1 x.1 % 2 == 0 then z else -z) % 3) u
  else u
set_option maxHeartbeats 500000 in
def factor (p : T) (b : R) : K :=
  if D p.1 (b-p.1) % 2 = 0 then val c p else -val c p

set_option maxHeartbeats 500000 in
theorem ev_update (h3 : (3 : K) = 0) (p x : T) (u : List T) (b : R) (hb : D b b = 1) :
    ev c (update p u x) b = ev c u b + factor c p b * term c x (b-p.1) := by
  have eq : p.1 + x.1 = b ↔ x.1 = b - p.1 := by rw [add_comm, eq_sub_iff_add_eq]
  by_cases h : x.1 = b-p.1
  · have he := eq.mpr h
    unfold update
    dsimp only
    rw [he, ite_eq_left hb, ev_insert c h3, add_comm]
    congr 1
    simp only [term, h, ite_true, val, factor, mod3 h3, beq_iff_eq]
    split <;> simp [pow_add, mul_mul_mul_comm, mul_assoc, mul_comm, mul_left_comm]
  · unfold update
    dsimp only
    split
    · rw [ev_insert c h3]; simp [term,h,mt eq.mp h]
    · simp [term,h]

set_option maxHeartbeats 500000 in
theorem ev_fold (h3 : (3 : K) = 0) (p : T) (v u : List T) (b : R) (hb : D b b = 1) :
    ev c (v.foldl (update p) u) b = ev c u b + factor c p b * ev c v (b-p.1) := by
  induction v generalizing u with
  | nil => simp [ev]
  | cons x xs ih =>
    rw [List.foldl_cons, ih, ev_update c h3 p x u b hb, ev, mul_add, add_assoc]

set_option maxHeartbeats 500000 in
theorem ev_act (h3 : (3 : K) = 0) (p : T) (v : List T) (b : R) (hb : D b b = 1) :
    ev c (act v p) b = ev c v b + factor c p b * ev c v (b-p.1) :=
  ev_fold c h3 p v v b hb
end LiuA45
end

/- Step -/
section
namespace LiuA45
set_option maxHeartbeats 500000 in
abbrev Space (K : Type) := (Fin 8 → K) × (R → K)
variable {K : Type} [CommRing K] (c : K)
set_option maxHeartbeats 500000 in
def step (v : Space K) (p : R × K) : Space K :=
  let a := p.1
  let z := p.2
  let m := ∑ i : Fin 8, ((D a (e i) + D (e i) a : ℤ) : K) * v.1 i
  ((fun i : Fin 8 => v.1 i - z * v.2 (-a) * (a i : K)),
   (fun b : R =>
      if D b b = 1 then
        v.2 b + (if b = a then z ^ 2 * v.2 (-a) - z * m else 0) +
          (if D (b - a) (b - a) = 1 then
            (if D a (b - a) % 2 = 0 then z else -z) * v.2 (b - a)
           else 0)
      else 0))
set_option maxHeartbeats 500000 in
def letter (p : T) := (p.1,val c p)
set_option maxHeartbeats 500000 in
def Valid (v : List T) := ∀ x ∈ v, D x.1 x.1 = 1
set_option maxHeartbeats 500000 in
theorem valid_insert {v : List T} {t : T} (hv : Valid v) (ht : D t.1 t.1 = 1) :
    Valid (insertTerm t v) := by
  induction v with
  | nil => simpa [Valid,insertTerm] using ht
  | cons x xs ih =>
    have hx := hv x (by simp)
    have hxs : Valid xs := fun y hy => hv y (List.mem_cons_of_mem _ hy)
    rw [insertTerm]
    split
    · dsimp only
      split
      · exact hxs
      · intro y hy; rcases List.mem_cons.mp hy with rfl|hy
        · exact ht
        · exact hxs y hy
    · intro y hy; rcases List.mem_cons.mp hy with rfl|hy
      · exact hx
      · exact ih hxs y hy
set_option maxHeartbeats 500000 in
theorem valid_fold (p : T) (v u : List T) (hu : Valid u) : Valid (v.foldl (update p) u) := by
  induction v generalizing u with
  | nil => exact hu
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    unfold update
    dsimp only
    split
    next h => exact valid_insert hu h
    · exact hu

set_option maxHeartbeats 500000 in
theorem ev_absent (v : List T) (b : R) (h : ∀ x ∈ v, x.1 ≠ b) : ev c v b = 0 := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    have hh := h x (by simp)
    rw [ev, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp [term,hh]

set_option maxHeartbeats 500000 in
theorem step_eq (h3 : (3 : K) = 0) (p : T) (v : List T) (hv : Valid v)
    (ho : ∀ x ∈ v, x.1 ≠ -p.1) : step (0, ev c v) (letter c p) = (0, ev c (act v p)) := by
  have hz := ev_absent c v _ ho
  have hv' : Valid (act v p) := valid_fold p v v hv
  apply Prod.ext
  · funext i; simp [step,letter,hz]
  · funext b
    by_cases hb : D b b = 1
    · have hs := ev_act c h3 p v b hb
      by_cases hd : D (b-p.1) (b-p.1) = 1
      · simp [step,letter,hz,hb,hd,hs,factor]
      · have ha := ev_absent c v (b-p.1) (fun x hx he => hd (he ▸ hv x hx))
        simp [step,letter,hz,hb,hd,hs,ha]
    · have ha := ev_absent c (act v p) b (fun x hx he => hb (he ▸ hv' x hx))
      simp [step,letter,hb,ha]

set_option maxHeartbeats 500000 in
theorem fold_eq (h3 : (3 : K) = 0) (w v : List T) (hv : Valid v) (hw : checks v w = true) :
    (∀ p ∈ w.map (letter c), D p.1 p.1 = 1) ∧
    (w.map (letter c)).foldl step (0,ev c v) = (0,ev c (w.foldl act v)) := by
  induction w generalizing v with
  | nil => simp
  | cons p ps ih =>
    simp only [checks,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at hw
    have hi := ih (act v p) (valid_fold p v v hv) hw.2
    refine ⟨?_, ?_⟩
    · intro z hz; rcases List.mem_cons.mp hz with rfl|hz
      · exact hw.1.1
      · exact hi.1 z hz
    · rw [List.map_cons,List.foldl_cons,List.foldl_cons,step_eq c h3 p v hv hw.1.2]
      exact hi.2
end LiuA45
end

/- RootAction -/
section
namespace LiuA45
variable {K : Type} [CommRing K]
set_option maxHeartbeats 2000000 in
def tor (a : R) (v : Space K) := ∑ i, (H a (e i) : K) * v.1 i
set_option maxHeartbeats 2000000 in
theorem zeroD : D 0 0 = 0 := by decide
set_option maxHeartbeats 2000000 in
theorem neqneg (a : R) (ha : D a a = 1) : -a ≠ a := by
  intro h
  have t : a = 0 := by
    funext i
    have hi := congrFun h i
    simp only [Pi.neg_apply] at hi
    simp only [Pi.zero_apply]; omega
  rw [t,zeroD] at ha; omega
set_option maxHeartbeats 2000000 in
theorem neg_coord (a : R) (ha : D a a = 1) (v : Space K) (z : K) :
    (step v (a,z)).2 (-a) = v.2 (-a) := by
  have h : D (-a-a) (-a-a) ≠ 1 := by rw [diff,Dneg,Hsymm,Hneg,H,ha]; omega
  simp only [step,Dneg,ha,ite_true,if_neg (neqneg a ha),if_neg h,add_zero]
set_option maxHeartbeats 2000000 in
theorem prior (a b : R) (ha : D a a = 1) (hb : D b b = 1)
    (hr : D (b-a) (b-a) = 1) (v : Space K) (z : K) :
    (step v (a,z)).2 (b-a) = v.2 (b-a) := by
  have hn : b-a ≠ a := by
    intro h
    have he := sub_eq_iff_eq_add.mp h
    rw [he,plus,H,ha] at hb
    omega
  simp only [step,hr,ite_true,if_neg hn,if_neg (one_step a b ha hb hr),add_zero]
set_option maxHeartbeats 2000000 in
theorem tor_step (a : R) (ha : D a a = 1) (v : Space K) (z : K) :
    tor a (step v (a,z)) = tor a v - z * v.2 (-a) * 2 := by
  have he : (∑ i, (a i : K) * (H a (e i) : K)) = 2 := by
    have h := congrArg (fun x : ℤ => (x : K)) (sum_pair a)
    simpa [ha] using h
  unfold tor
  simp only [step,mul_sub,Finset.sum_sub_distrib]
  congr 1
  rw [← he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
set_option maxHeartbeats 2000000 in
theorem along (a : R) (ha : D a a = 1) (v : Space K) (z : K) :
    (step v (a,z)).2 a = v.2 a + (z^2*v.2 (-a)-z*tor a v) := by
  simp [step,ha,zeroD,tor,H]
set_option maxHeartbeats 2000000 in
theorem step_add (a : R) (ha : D a a = 1) (v : Space K) (z w : K) :
    step (step v (a,z)) (a,w) = step v (a,z+w) := by
  apply Prod.ext
  · funext i
    change (step v (a,z)).1 i - w * (step v (a,z)).2 (-a) * (a i : K) = _
    rw [neg_coord a ha]
    simp only [step]; ring
  funext b
  by_cases hb : D b b = 1
  · by_cases he : b = a
    · subst b
      rw [along a ha,along a ha,along a ha,neg_coord a ha,tor_step a ha]; ring
    by_cases hr : D (b-a) (b-a) = 1
    · have h (u : Space K) (t : K) :
          (step u (a,t)).2 b = u.2 b +
            (if D a (b-a) % 2 = 0 then t else -t) * u.2 (b-a) := by simp [step,hb,he,hr]
      rw [h,h,h,prior a b ha hb hr]
      split <;> ring
    · simp [step,hb,he,hr]
  · simp [step,hb]
end LiuA45
end

/- Initial -/
section
namespace LiuA45
set_option maxHeartbeats 1800000 in
def datum {K : Type} [CommRing K] (c : K) (b : R) : K :=
  if ∃ i : Fin 8, b = -(e i) then 1 else if b = θ then c else 0
set_option maxHeartbeats 1800000 in
theorem valid_initial : Valid initial := by
  have h : (initial.all fun x => decide (D x.1 x.1 = 1)) = true := by decide +kernel
  simpa only [Valid,List.all_eq_true,decide_eq_true_eq] using h
set_option maxHeartbeats 1800000 in
theorem ev_initial {K : Type} [CommRing K] (c : K) : ev c initial = datum c := by
  funext b
  rw [datum]
  have hn : (List.finRange 8) = [0,1,2,3,4,5,6,7] := by decide
  split
  next h =>
    obtain ⟨i,rfl⟩ := h
    fin_cases i <;> simp +decide [initial,hn,ev,term,val]
  next h =>
    have he : ev c ((List.finRange 8).map fun i => (-e i,0,1)) b = 0 := by
      apply ev_absent
      intro x hx hxb
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact h ⟨i,hxb.symm⟩
    rw [initial,ev,he,add_zero]
    simp [term,val,eq_comm]
variable {k : Type} [Field k] [CharP k 3]
set_option maxHeartbeats 1800000 in
theorem charThree : (3 : PowerSeries k) = 0 := by
  have h : (3:k) = 0 := by simpa using CharP.cast_eq_zero k 3
  simpa only [map_ofNat, map_zero] using congrArg (PowerSeries.C (R := k)) h

set_option maxHeartbeats 1800000 in
def wt (κ : Fin 8 → ℕ) (b : R) := (∑ i, b i * (κ i : ℤ)).toNat
omit [CharP k 3] in
set_option maxHeartbeats 1800000 in
theorem div_ev (c : PowerSeries k) (hc : PowerSeries.order c = 1)
    (κ : Fin 8 → ℕ) (v : List T) (h : ∀ x ∈ v, wt κ x.1 ≤ x.2.1) (b : R) :
    PowerSeries.X ^ wt κ b ∣ ev c v b := by
  induction v with
  | nil => exact dvd_zero _
  | cons x xs ih =>
    rw [ev]
    apply dvd_add _ (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
    rw [term]
    split
    next he =>
      subst b
      have hd := PowerSeries.X_pow_order_dvd (φ := c)
      rw [hc] at hd
      have hx : PowerSeries.X ∣ c := by simpa using hd
      exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (h x (by simp))).trans (pow_dvd_pow_of_dvd hx x.2.1)) _
    · exact dvd_zero _
set_option maxHeartbeats 1800000 in
def Attained (c : PowerSeries k) (κ : Fin 8 → ℕ) :=
  ∃ w : List (R × PowerSeries k), (∀ p ∈ w, D p.1 p.1 = 1) ∧
    ∀ b : R, D b b = 1 → PowerSeries.X ^ wt κ b ∣ (w.foldl step (0,datum c)).2 b

set_option maxHeartbeats 1800000 in
theorem certify (c : PowerSeries k) (hc : PowerSeries.order c = 1) (κ : Fin 8 → ℕ)
    (w : List T) (hw : checks initial w = true)
    (hd : ∀ x ∈ w.foldl act initial, wt κ x.1 ≤ x.2.1) : Attained c κ := by
  obtain ⟨h₁,h₂⟩ := fold_eq c charThree w initial valid_initial hw
  refine ⟨w.map (letter c), h₁, fun b _ => ?_⟩
  rw [← ev_initial, h₂]
  exact div_ev c hc κ _ hd b
end LiuA45
end

/- Height -/
section
namespace LiuA45
variable {k : Type} [Field k]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
def r21102221 : R := ![2,1,1,0,2,2,2,1]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
def r21112211 : R := ![2,1,1,1,2,2,1,1]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
def r21212111 : R := ![2,1,2,1,2,1,1,1]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
def r21212210 : R := ![2,1,2,1,2,2,1,0]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
def r31212110 : R := ![3,1,2,1,2,1,1,0]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
def r32212100 : R := ![3,2,2,1,2,1,0,0]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
def r21112221 : R := ![2,1,1,1,2,2,2,1]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
def r21212211 : R := ![2,1,2,1,2,2,1,1]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
def r31212111 : R := ![3,1,2,1,2,1,1,1]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
def r31212210 : R := ![3,1,2,1,2,2,1,0]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
def r32212110 : R := ![3,2,2,1,2,1,1,0]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
def Z11 (s : k) (X : R → k) (b : R) : k :=
  (if b = θ then s else 0) +
  ∑ i : Fin 8, if D (b + e i) (b + e i) = 1 then
      (if D (b + e i) (-e i) % 2 = 0 then X (b + e i) else -X (b + e i)) else 0
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem z21102221 (s : k) (X : R → k) : Z11 s X r21102221 = X r21112221 := by
  have e3 : r21102221 + e 3 = r21112221 := by decide
  simp +decide [Z11, Fin.sum_univ_eight, e3]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem z21112211 (s : k) (X : R → k) : Z11 s X r21112211 = X r21212211 + X r21112221 := by
  have e2 : r21112211 + e 2 = r21212211 := by decide
  have e6 : r21112211 + e 6 = r21112221 := by decide
  simp +decide [Z11, Fin.sum_univ_eight, e2, e6]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem z21212111 (s : k) (X : R → k) : Z11 s X r21212111 = -X r31212111 + X r21212211 := by
  have e0 : r21212111 + e 0 = r31212111 := by decide
  have e5 : r21212111 + e 5 = r21212211 := by decide
  simp +decide [Z11, Fin.sum_univ_eight, e0, e5]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem z21212210 (s : k) (X : R → k) : Z11 s X r21212210 = -X r31212210 + X r21212211 := by
  have e0 : r21212210 + e 0 = r31212210 := by decide
  have e7 : r21212210 + e 7 = r21212211 := by decide
  simp +decide [Z11, Fin.sum_univ_eight, e0, e7]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem z31212110 (s : k) (X : R → k) : Z11 s X r31212110 = -X r32212110 + X r31212210 + X r31212111 := by
  have e1 : r31212110 + e 1 = r32212110 := by decide
  have e5 : r31212110 + e 5 = r31212210 := by decide
  have e7 : r31212110 + e 7 = r31212111 := by decide
  simp +decide [Z11, Fin.sum_univ_eight, e1, e5, e7]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem z32212100 (s : k) (X : R → k) : Z11 s X r32212100 = s + X r32212110 := by
  have e6 : r32212100 + e 6 = r32212110 := by decide
  simp +decide [Z11, Fin.sum_univ_eight, e6]
set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4000 in
theorem detects (s : k) (X : R → k) :
    2 * Z11 s X r21102221 - 2 * Z11 s X r21112211 + Z11 s X r21212111 +
    Z11 s X r21212210 + Z11 s X r31212110 + Z11 s X r32212100 = s := by
  rw [z21102221, z21112211, z21212111, z21212210, z31212110, z32212100]
  ring
end LiuA45
end

/- FirstJet -/
section
namespace LiuA45
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 900000 in
def xi (k : Type) [Field k] (b : R) : k := if ∃ i, b = -e i then 1 else 0

set_option maxHeartbeats 900000 in
def Standard (v : Space (PowerSeries k)) : Prop :=
  (∀ i, constantCoeff (v.1 i) = 0) ∧ ∀ b, constantCoeff (v.2 b) = xi k b

set_option maxHeartbeats 900000 in
theorem xi_valid (b : R) (hb : D b b ≠ 1) : xi k b = 0 := by
  have hn : ¬ ∃ i, b = -e i := by
    rintro ⟨i,rfl⟩
    exact hb ((show ∀ j, D (-e j) (-e j) = 1 by decide) i)
  simp [xi,hn]

set_option maxHeartbeats 900000 in
theorem xi_sum (b : R) : xi k b = ∑ i : Fin 8, if b = -e i then (1 : k) else 0 := by
  unfold xi
  split
  next h =>
    obtain ⟨i,rfl⟩ := h
    have hi : Function.Injective e := by
      intro i j he
      exact (show ∀ i j, e i = e j → i = j by decide) i j he
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      exact ite_eq_right (fun he => hj (hi (neg_injective he).symm))
    · simp
  next h =>
    symm
    exact Finset.sum_eq_zero (fun i _ => ite_eq_right (fun he => h ⟨i,he⟩))

set_option maxHeartbeats 900000 in
theorem const_init (c : PowerSeries k) (hc : c.order = 1) : Standard (0,datum c) := by
  have hz : constantCoeff c = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact coeff_of_lt_order _ (by simp [hc])
  constructor
  · intro i; simp
  · intro b; simp only [datum,xi]; split_ifs <;> simp [hz]

set_option maxHeartbeats 900000 in
theorem const_step (v : Space (PowerSeries k)) (hv : Standard v) (a : R)
    (z : PowerSeries k) (hz : constantCoeff z = 0) : Standard (step v (a,z)) := by
  constructor
  · intro i; simp [step,hz,hv.1]
  · intro b
    by_cases hb : D b b = 1
    · simp only [step,hb,ite_true, map_add,hv.2]
      split_ifs <;> simp [hz]
    · simp [step,hb,xi_valid b hb]

set_option maxHeartbeats 900000 in
theorem linear_coeff (z y : PowerSeries k) (hz : constantCoeff z = 0) :
    coeff 1 (z*y) = coeff 1 z * constantCoeff y := by
  have h : Finset.antidiagonal (1:ℕ) = {((0:ℕ),(1:ℕ)),((1:ℕ),(0:ℕ))} := by decide
  simp [coeff_mul,h,coeff_zero_eq_constantCoeff_apply,hz]

set_option maxHeartbeats 900000 in
def spike (a : R) (x : k) (r : R) : k := if a = r then x else 0

set_option maxHeartbeats 900000 in
theorem tangent (a b : R) (ha : D a a = 1) (x : k) :
    (if D (b-a) (b-a) = 1 then
      (if D a (b-a) % 2 = 0 then x else -x) * xi k (b-a) else 0) =
        Z11 0 (spike a x) b := by
  let s := if D a (b-a) % 2 = 0 then x else -x
  have hr : (if D (b-a) (b-a) = 1 then s * xi k (b-a) else 0) = s * xi k (b-a) := by
    split
    · rfl
    next h => rw [xi_valid _ h,mul_zero]
  rw [hr, Z11, ite_self, zero_add, xi_sum, Finset.mul_sum]
  unfold s
  apply Finset.sum_congr rfl
  intro i _
  have he : b-a = -e i ↔ a = b + e i := by
    rw [sub_eq_iff_eq_add, add_comm (-e i), ← sub_eq_add_neg, eq_sub_iff_add_eq, eq_comm]
  by_cases h : a = b + e i
  · have hb := he.mpr h
    rw [hb, ← h, ha]
    simp [spike]
  · simp [spike,h,mt he.mp h]
end LiuA45
end

/- Detect -/
section
namespace LiuA45
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1200000 in
theorem jet_step (v : Space (PowerSeries k)) (hv : Standard v) (a : R)
    (z : PowerSeries k) (hz : constantCoeff z = 0) (ha : D a a = 1)
    (b : R) (hb : D b b = 1) :
    coeff 1 ((step v (a,z)).2 b) = coeff 1 (v.2 b) + Z11 0 (spike a (coeff 1 z)) b := by
  let m := ∑ i : Fin 8, ((D a (e i) + D (e i) a : ℤ) : PowerSeries k) * v.1 i
  have hm : constantCoeff m = 0 := by simp [m, map_sum, hv.1]
  have hq : coeff 1 (z^2*v.2 (-a) - z*m) = 0 := by
    rw [map_sub, pow_two, mul_assoc, linear_coeff _ _ hz, linear_coeff _ _ hz]
    simp [hm,hz]
  have hzero : coeff 1 (if b=a then z^2*v.2 (-a) - z*m else 0) = 0 := by
    split
    · exact hq
    · exact map_zero _
  rw [← tangent a b ha]
  simp only [step,hb,ite_true,map_add]
  rw [hzero, add_zero]
  split_ifs <;> simp [linear_coeff _ _ hz, hv.2]

set_option maxHeartbeats 1200000 in
noncomputable def detect (v : Space (PowerSeries k)) : k :=
  2 * coeff 1 (v.2 r21102221) - 2 * coeff 1 (v.2 r21112211) + coeff 1 (v.2 r21212111) +
    coeff 1 (v.2 r21212210) + coeff 1 (v.2 r31212110) + coeff 1 (v.2 r32212100)

set_option maxHeartbeats 1200000 in
theorem detect_step (v : Space (PowerSeries k)) (hv : Standard v) (a : R)
    (z : PowerSeries k) (hz : constantCoeff z = 0) (ha : D a a = 1) :
    detect (step v (a,z)) = detect v := by
  unfold detect
  rw [jet_step v hv a z hz ha r21102221 (by decide), jet_step v hv a z hz ha r21112211 (by decide),
    jet_step v hv a z hz ha r21212111 (by decide), jet_step v hv a z hz ha r21212210 (by decide),
    jet_step v hv a z hz ha r31212110 (by decide), jet_step v hv a z hz ha r32212100 (by decide)]

  linear_combination detects 0 (spike a (coeff 1 z))

set_option maxHeartbeats 1200000 in
def Normalized (w : List (R × PowerSeries k)) :=
  ∀ p ∈ w, D p.1 p.1 = 1 ∧ constantCoeff p.2 = 0
set_option maxHeartbeats 1200000 in
theorem detect_fold (w : List (R × PowerSeries k)) (hw : Normalized w)
    (v : Space (PowerSeries k)) (hv : Standard v) : detect (w.foldl step v) = detect v := by
  induction w generalizing v with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨ha,hz⟩ := hw p (by simp)
    have hp : Normalized ps := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    rw [List.foldl_cons, ih hp _ (const_step v hv p.1 p.2 hz), detect_step v hv p.1 p.2 hz ha]

set_option maxHeartbeats 1200000 in
theorem detect_init (c : PowerSeries k) : detect (0, datum c) = coeff 1 c := by
  simp +decide [detect,datum]
set_option maxHeartbeats 1200000 in
theorem jet_nonzero (c : PowerSeries k) (hc : c.order = 1)
    (w : List (R × PowerSeries k)) (hw : Normalized w) :
    detect (w.foldl step (0,datum c)) ≠ 0 := by
  rw [detect_fold _ hw _ (const_init c hc), detect_init]
  intro h
  have ho := (PowerSeries.X_pow_dvd_iff (φ := c) (n := 2)).mpr (by
    intro j hj
    have he : j = 0 ∨ j = 1 := by omega
    rcases he with rfl|rfl
    · exact coeff_of_lt_order _ (by simp [hc])
    · exact h)
  obtain ⟨a,ha⟩ := ho
  rw [ha, PowerSeries.order_mul, PowerSeries.order_X_pow] at hc
  have hle : (2 : ℕ∞) ≤ 1 := hc ▸ self_le_add_right _ _
  exact (show ¬ (2 : ℕ∞) ≤ 1 by decide) hle
end LiuA45
end

/- Classify -/
section
namespace LiuA45
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 2000000 in
def Fits (κ : Fin 8 → ℕ) (v : Space (PowerSeries k)) : Prop :=
  ∀ b, D b b = 1 → X ^ wt κ b ∣ v.2 b

end LiuA45
end

/- Parabolic -/
section
namespace LiuA45
open PowerSeries
variable {k : Type} [Field k]
set_option maxHeartbeats 1400000 in
def wtZ (κ : Fin 8 → ℕ) (a : R) := ∑ i, a i * (κ i : ℤ)
set_option maxHeartbeats 1400000 in
theorem wtZ_sub (κ : Fin 8 → ℕ) (x a : R) :
    wtZ κ (x-a) = wtZ κ x - wtZ κ a := by simp [wtZ,sub_mul,Finset.sum_sub_distrib]
set_option maxHeartbeats 1400000 in
theorem fits_step (κ : Fin 8 → ℕ) (a : R) (h : wtZ κ a ≤ 0) (v : Space (PowerSeries k))
    (hf : Fits κ v) (z : PowerSeries k) : Fits κ (step v (a,z)) := by
  intro b hb
  by_cases he : b = a
  · subst b
    have hzero : wt κ a = 0 := Int.toNat_eq_zero.mpr h
    simp [hzero]
  simp only [step,hb,ite_true,if_neg he,add_zero]
  apply dvd_add (hf b hb)
  split
  next hr =>
    have hw : wt κ b ≤ wt κ (b-a) := by
      change (wtZ κ b).toNat ≤ (wtZ κ (b-a)).toNat
      rw [wtZ_sub]; omega
    exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ hw) (hf _ hr)) _
  next => exact dvd_zero _
set_option maxHeartbeats 1400000 in
def Supported {K : Type} [CommRing K] (v : Space K) : Prop :=
  ∀ x, D x x ≠ 1 → v.2 x = 0
set_option maxHeartbeats 1400000 in
theorem supported_step {K : Type} [CommRing K] (v : Space K) (p : R × K) : Supported (step v p) :=
  fun x hx => by simp [step,hx]
set_option maxHeartbeats 1400000 in
theorem step_zero {K : Type} [CommRing K] (v : Space K) (hv : Supported v) (a : R) :
    step v (a,0) = v := by
  apply Prod.ext
  · funext i; simp [step]
  funext b
  by_cases h : D b b = 1
  · simp [step,h]
  · simp [step,h,hv b h]
set_option maxHeartbeats 1400000 in
theorem undo {K : Type} [CommRing K] (v : Space K) (hv : Supported v)
    (a : R) (ha : D a a = 1) (z : K) : step (step v (a,z)) (a,-z) = v := by
  rw [step_add a ha,add_neg_cancel,step_zero v hv]
set_option maxHeartbeats 1400000 in
theorem fits_iff (κ : Fin 8 → ℕ) (a : R) (ha : D a a = 1) (h : wtZ κ a ≤ 0)
    (v : Space (PowerSeries k)) (hv : Supported v) (z : PowerSeries k) :
    Fits κ (step v (a,z)) ↔ Fits κ v := by
  refine ⟨fun hf => ?_,fun hf => fits_step κ a h v hf z⟩
  have hh := fits_step κ a h _ hf (-z)
  rwa [undo _ hv _ ha] at hh
end LiuA45
end

/- Negative -/
section
namespace LiuA45
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1800000 in
def Negative (v : Space K) := (∀ i, v.1 i = 0) ∧
    (∀ b, 0 ≤ ht b → v.2 b = 0) ∧ (∀ i, v.2 (-e i) = 1)
set_option maxHeartbeats 1800000 in
theorem ht_neg (x : R) : ht (-x) = -ht x := by simp [ht]
set_option maxHeartbeats 1800000 in
theorem ht_sub (x y : R) : ht (x-y) = ht x - ht y := by simp [ht, Finset.sum_sub_distrib]
set_option maxHeartbeats 1800000 in
theorem neg_initial : Negative (0,datum (0 : K)) := by
  refine ⟨fun i => rfl, ?_, ?_⟩
  · intro b hb
    have h : ¬ ∃ i, b = -e i := by
      rintro ⟨i,rfl⟩
      rw [ht_neg,hte] at hb
      omega
    simp [datum,h]
  · intro i
    simp [datum]
set_option maxHeartbeats 1800000 in
theorem neg_step (v : Space K) (hv : Negative v) (a : R) (ha : ht a < 0) (z : K) :
    Negative (step v (a,z)) := by
  have ho := hv.2.1 (-a) (by rw [ht_neg]; omega)
  have he (b : R) (hb : -1 ≤ ht b) (hr : D b b = 1) :
      (step v (a,z)).2 b = v.2 b := by
    have hzero := hv.2.1 (b-a) (by rw [ht_sub]; omega)
    simp [step,hr,ho,hzero,hv.1]
  refine ⟨fun i => by simp [step,ho,hv.1], ?_, ?_⟩
  · intro b hb
    by_cases hr : D b b = 1
    · rw [he b (by omega) hr,hv.2.1 b hb]
    · exact supported_step _ _ b hr
  · intro i
    rw [he _ (by simp [ht_neg,hte]) (by rw [Dneg,root_e]),hv.2.2]
set_option maxHeartbeats 1800000 in
theorem neg_fold (v : Space K) (hv : Negative v) (w : List (R × K))
    (hw : ∀ p ∈ w, ht p.1 < 0) : Negative (w.foldl step v) := by
  induction w generalizing v with
  | nil => exact hv
  | cons p ps ih =>
    rw [List.foldl_cons]
    exact ih _ (neg_step v hv p.1 (hw p (by simp)) p.2)
      (fun x hx => hw x (List.mem_cons_of_mem _ hx))
set_option maxHeartbeats 1800000 in
theorem negative_weight (κ : Fin 8 → ℕ) (b : R) (hb : D b b = 1) (hh : ht b < 0) :
    wtZ κ b ≤ 0 := by
  have h := sign (-b) (by rw [Dneg,hb]) (by rw [ht_neg]; omega)
  apply Finset.sum_nonpos
  intro i _
  apply mul_nonpos_of_nonpos_of_nonneg _ (Int.natCast_nonneg _)
  simpa using h i
end LiuA45
end

/- AllRoots -/
section
namespace LiuA45
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots24 : List R := [![5,3,4,2,4,3,2,1]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover24 : Covers 24 roots24 := next 23 _ _ cover23 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots25 : List R := [![6,3,4,2,4,3,2,1]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover25 : Covers 25 roots25 := next 24 _ _ cover24 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots26 : List R := [![6,3,4,2,5,3,2,1]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover26 : Covers 26 roots26 := next 25 _ _ cover25 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots27 : List R := [![6,3,4,2,5,4,2,1]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover27 : Covers 27 roots27 := next 26 _ _ cover26 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots28 : List R := [![6,3,4,2,5,4,3,1]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover28 : Covers 28 roots28 := next 27 _ _ cover27 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots29 : List R := [![6,3,4,2,5,4,3,2]]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover29 : Covers 29 roots29 := next 28 _ _ cover28 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots30 : List R := []
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cover30 : Covers 30 roots30 := next 29 _ _ cover29 (by decide) (by decide +kernel)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def positives : List R := ([roots1, roots2, roots3, roots4, roots5, roots6, roots7, roots8, roots9, roots10, roots11, roots12, roots13, roots14, roots15, roots16, roots17, roots18, roots19, roots20, roots21, roots22, roots23, roots24, roots25, roots26, roots27, roots28, roots29] : List (List R)).flatten
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem gt29 (x : R) (hr : D x x = 1) (n : ℕ) (hh : ht x = 30+n) : False := by
  induction n generalizing x with
  | zero => simpa [roots30] using cover30 x hr (by omega)
  | succ n ih =>
    have hs (i : Fin 8) : x ≠ e i := by intro h; rw [h,hte] at hh; omega
    obtain ⟨i,_,hp⟩ := pred_root x hr (sign x hr (by omega)) hs
    exact ih _ hp (by rw [ht_sub,hte]; omega)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem positive_root (x : R) (hr : D x x = 1) (hp : 0 < ht x) : x ∈ positives := by
  have bound : ht x ≤ 29 := by
    by_contra! h
    exact gt29 x hr (ht x-30).toNat (by omega)
  apply List.mem_flatten.mpr
  by_cases h1 : ht x = 1
  · exact ⟨roots1, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover1 x hr h1⟩
  by_cases h2 : ht x = 2
  · exact ⟨roots2, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover2 x hr h2⟩
  by_cases h3 : ht x = 3
  · exact ⟨roots3, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover3 x hr h3⟩
  by_cases h4 : ht x = 4
  · exact ⟨roots4, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover4 x hr h4⟩
  by_cases h5 : ht x = 5
  · exact ⟨roots5, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover5 x hr h5⟩
  by_cases h6 : ht x = 6
  · exact ⟨roots6, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover6 x hr h6⟩
  by_cases h7 : ht x = 7
  · exact ⟨roots7, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover7 x hr h7⟩
  by_cases h8 : ht x = 8
  · exact ⟨roots8, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover8 x hr h8⟩
  by_cases h9 : ht x = 9
  · exact ⟨roots9, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover9 x hr h9⟩
  by_cases h10 : ht x = 10
  · exact ⟨roots10, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover10 x hr h10⟩
  by_cases h11 : ht x = 11
  · exact ⟨roots11, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover11 x hr h11⟩
  by_cases h12 : ht x = 12
  · exact ⟨roots12, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover12 x hr h12⟩
  by_cases h13 : ht x = 13
  · exact ⟨roots13, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover13 x hr h13⟩
  by_cases h14 : ht x = 14
  · exact ⟨roots14, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover14 x hr h14⟩
  by_cases h15 : ht x = 15
  · exact ⟨roots15, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover15 x hr h15⟩
  by_cases h16 : ht x = 16
  · exact ⟨roots16, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover16 x hr h16⟩
  by_cases h17 : ht x = 17
  · exact ⟨roots17, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover17 x hr h17⟩
  by_cases h18 : ht x = 18
  · exact ⟨roots18, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover18 x hr h18⟩
  by_cases h19 : ht x = 19
  · exact ⟨roots19, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover19 x hr h19⟩
  by_cases h20 : ht x = 20
  · exact ⟨roots20, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover20 x hr h20⟩
  by_cases h21 : ht x = 21
  · exact ⟨roots21, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover21 x hr h21⟩
  by_cases h22 : ht x = 22
  · exact ⟨roots22, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover22 x hr h22⟩
  by_cases h23 : ht x = 23
  · exact ⟨roots23, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover23 x hr h23⟩
  by_cases h24 : ht x = 24
  · exact ⟨roots24, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover24 x hr h24⟩
  by_cases h25 : ht x = 25
  · exact ⟨roots25, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover25 x hr h25⟩
  by_cases h26 : ht x = 26
  · exact ⟨roots26, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover26 x hr h26⟩
  by_cases h27 : ht x = 27
  · exact ⟨roots27, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover27 x hr h27⟩
  by_cases h28 : ht x = 28
  · exact ⟨roots28, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover28 x hr h28⟩
  by_cases h29 : ht x = 29
  · exact ⟨roots29, by simp only [List.mem_cons,List.not_mem_nil,or_true,true_or,or_self], cover29 x hr h29⟩
  omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem height_ne (x : R) (hr : D x x = 1) : ht x ≠ 0 := by
  intro hh
  have hx : x ≠ 0 := by intro h; rw [h,zeroD] at hr; omega
  let p : R := fun i => max (x i) 0
  let n : R := fun i => max (-x i) 0
  have hp (i : Fin 8) : 0 ≤ p i := le_max_right _ _
  have hn (i : Fin 8) : 0 ≤ n i := le_max_right _ _
  have hpn (i : Fin 8) : p i * n i = 0 := by
    apply mul_eq_zero.mpr
    unfold p n; omega
  have he : p-n=x := by funext i; simp [p,n] <;> omega
  have hh' := ht_sub p n
  rw [he,hh] at hh'
  have p0 : p ≠ 0 := by
    intro h
    have hn0 : ht n = 0 := by rw [h] at hh'; simp [ht] at hh'; exact hh'
    have hz : n = 0 := by
      funext i; exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hn0 i (by simp)
    exact hx (by rw [← he,h,hz,sub_zero])
  have n0 : n ≠ 0 := by
    intro h
    have hp0 : ht p = 0 := by rw [h] at hh'; simp [ht] at hh'; exact hh'.symm
    apply p0
    funext i; exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp j)).mp hp0 i (by simp)
  have a := dpos p p0
  have b := dpos n n0
  have c := cross p n hp hn hpn
  have d := cross n p hn hp (by intro i; rw [mul_comm]; exact hpn i)
  have z := diff p n
  rw [he,hr,H] at z
  omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def roots : List R := positives ++ positives.map Neg.neg
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem mem_roots (x : R) (hr : D x x = 1) : x ∈ roots := by
  have hn := height_ne x hr
  rcases lt_or_gt_of_ne hn with h|h
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨-x,positive_root _ (by rw [Dneg,hr])
      (by rw [ht_neg]; omega),neg_neg _⟩)
  · exact List.mem_append_left _ (positive_root _ hr h)
end LiuA45
end

/- Reflect -/
section
namespace LiuA45
set_option maxHeartbeats 1000000 in
def reflR (a b : R) : R := b - H a b • a
set_option maxHeartbeats 1000000 in
theorem Dsmul_l (a b : R) (z : ℤ) : D (z • a) b = z * D a b := by
  simp only [D,Pi.smul_apply,smul_eq_mul]; ring
set_option maxHeartbeats 1000000 in
theorem Dsmul_r (a b : R) (z : ℤ) : D a (z • b) = z * D a b := by
  simp only [D,Pi.smul_apply,smul_eq_mul]; ring
set_option maxHeartbeats 1000000 in
theorem Hsmul (a b : R) (z : ℤ) : H a (z • b) = z * H a b := by
  rw [H,H,Dsmul_l,Dsmul_r,mul_add]
set_option maxHeartbeats 1000000 in
theorem Hsub (a b c : R) : H a (b-c) = H a b - H a c := by
  rw [sub_eq_add_neg,Hsum,Hneg,sub_eq_add_neg]
set_option maxHeartbeats 1000000 in
theorem Hrefl (a b : R) (ha : D a a = 1) : H a (reflR a b) = -H a b := by
  rw [reflR,Hsub,Hsmul,show H a a = 2 by simp [H,ha]]; omega
set_option maxHeartbeats 1000000 in
theorem invol (a b : R) (ha : D a a = 1) : reflR a (reflR a b) = b := by
  rw [reflR,Hrefl a b ha,reflR,neg_smul,sub_neg_eq_add,sub_add_cancel]
set_option maxHeartbeats 1000000 in
theorem refl_norm (a b : R) (ha : D a a = 1) : D (reflR a b) (reflR a b) = D b b := by
  rw [reflR,diff,Dsmul_l,Dsmul_r,Hsmul,Hsymm b a,ha]
  ring
set_option maxHeartbeats 1000000 in
theorem refl_neg (a b : R) : reflR a (-b) = -(reflR a b) := by
  rw [reflR,Hneg,neg_smul,reflR,neg_sub_neg,neg_sub]
set_option maxHeartbeats 1000000 in
theorem refl_self (a : R) (ha : D a a = 1) : reflR a a = -a := by
  rw [reflR,show H a a = 2 by simp [H,ha],two_smul]; abel
set_option maxHeartbeats 1000000 in
theorem refl_height (i : Fin 8) (b : R) :
    ht (reflR (e i) b) = ht b - H (e i) b := by
  simp [reflR,ht,e,Finset.sum_sub_distrib, mul_ite]
set_option maxHeartbeats 1000000 in
theorem refl_pos (i : Fin 8) (b : R) (hb : D b b = 1) (hp : 0 < ht b) (hne : b ≠ e i) :
    0 < ht (reflR (e i) b) := by
  have hop : b ≠ -e i := by intro h; simp [h,ht, e] at hp
  have h := (pair_range b (e i) hb (root_e i) hne hop).2
  rw [refl_height,Hsymm]
  by_cases he : ht b = 1
  · have hm := cover1 _ hb he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    have h0 : H (e j) (e i) ≤ 0 := by
      have hl : ∀ i j : Fin 8, i ≠ j → H (e j) (e i) ≤ 0 := by decide +kernel
      exact hl i j (by intro h; subst i; contradiction)
    omega
  · omega
end LiuA45
end

/- Weyl -/
section
namespace LiuA45
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1600000 in
def weyl (a : R) (v : Space K) := step (step (step v (a,1)) (-a,1)) (a,1)
set_option maxHeartbeats 1600000 in
theorem tor_neg (a : R) (v : Space K) : tor (-a) v = -tor a v := by
  have h (i : Fin 8) : H (-a) (e i) = -H a (e i) := by
    rw [Hsymm,Hneg,Hsymm]
  simp [tor,h]
set_option maxHeartbeats 1600000 in
theorem tor_mid (a : R) (ha : D a a = 1) (v : Space K) :
    tor a (step (step v (a,1)) (-a,1)) = 2*v.2 a - tor a v := by
  have he := tor_step (-a) (by rw [Dneg,ha]) (step v (a,1)) 1
  rw [tor_neg,tor_neg,neg_neg,tor_step a ha,along a ha] at he
  rw [← neg_neg (tor a (step (step v (a,1)) (-a,1))),he]
  ring
set_option maxHeartbeats 1600000 in
theorem mid_neg (a : R) (ha : D a a = 1) (v : Space K) :
    (step (step v (a,1)) (-a,1)).2 (-a) = v.2 a := by
  rw [along (-a) (by rw [Dneg,ha]),neg_neg,neg_coord a ha,along a ha,tor_neg,tor_step a ha]
  ring
set_option maxHeartbeats 1600000 in
theorem weyl_neg (a : R) (ha : D a a = 1) (v : Space K) : (weyl a v).2 (-a) = v.2 a := by
  rw [weyl,neg_coord a ha,mid_neg a ha]
set_option maxHeartbeats 1600000 in
theorem weyl_pos (a : R) (ha : D a a = 1) (v : Space K) : (weyl a v).2 a = v.2 (-a) := by
  have t := neg_coord (-a) (by rw [Dneg,ha]) (step v (a,1)) 1
  rw [neg_neg,along a ha] at t
  rw [weyl,along a ha,mid_neg a ha,tor_mid a ha,t]
  ring
set_option maxHeartbeats 1600000 in
theorem weyl_cart (a : R) (ha : D a a = 1) (v : Space K) (i : Fin 8) :
    (weyl a v).1 i = v.1 i - tor a v * (a i : K) := by
  have h (u : Space K) (b : R) : (step u (b,1)).1 i = u.1 i - u.2 (-b) * (b i : K) :=
    by simp [step]
  rw [weyl,h,mid_neg a ha,h,neg_neg,along a ha,h,Pi.neg_apply,Int.cast_neg]
  ring
set_option maxHeartbeats 1600000 in
def eps (K : Type) [CommRing K] (a b : R) : K := if D a b % 2 = 0 then 1 else -1
set_option maxHeartbeats 1600000 in
theorem eps_flip (a b : R) (ha : D a a = 1) : eps K (-a) b = -eps K a (b-a) := by
  have h : D a (b-a) = D a b - 1 := by
    rw [sub_eq_add_neg,Dadd_right,Dneg_right,ha]; omega
  simp only [eps,Dneg_left,h]
  split_ifs <;> first | omega | simp
set_option maxHeartbeats 1600000 in
theorem eps_square (a b : R) : eps K a b * eps K a b = 1 := by unfold eps; split <;> simp
end LiuA45
end

/- LieOps -/
section
namespace LiuA45
set_option maxHeartbeats 1800000 in
def rootSet : Finset R := roots.toFinset.filter (fun b => D b b = 1)
set_option maxHeartbeats 1800000 in
theorem root_iff (b : R) : b ∈ rootSet ↔ D b b = 1 := by
  simp only [rootSet,Finset.mem_filter,List.mem_toFinset]
  exact ⟨And.right,fun h => ⟨mem_roots _ h,h⟩⟩
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1800000 in
def rootVec (K : Type) [CommRing K] (a : R) : Space K := (0,fun b => if b = a then 1 else 0)
set_option maxHeartbeats 1800000 in
def cartVec (K : Type) [CommRing K] (a : R) : Space K := (fun i => (a i : K),0)
set_option maxHeartbeats 1800000 in
def der (a : R) (v : Space K) : Space K :=
  (fun i => -(v.2 (-a) * (a i : K)),fun b =>
    if D b b = 1 then
      (if b = a then -tor a v else 0) +
      (if D (b-a) (b-a) = 1 then eps K a (b-a)*v.2 (b-a) else 0)
    else 0)
set_option maxHeartbeats 1800000 in
def bracket (v w : Space K) : Space K :=
  ((0,fun b => tor b v * w.2 b) : Space K) + ∑ a ∈ rootSet, v.2 a • der a w
set_option maxHeartbeats 1800000 in
theorem der_support (a : R) (v : Space K) : Supported (der a v) :=
  fun b h => by simp [der,h]
set_option maxHeartbeats 1800000 in
theorem bracket_root (a : R) (ha : D a a = 1) (v : Space K) :
    bracket (rootVec K a) v = der a v := by
  unfold bracket
  rw [Finset.sum_eq_single_of_mem a ((root_iff _).mpr ha)]
  · simp [rootVec,tor]; rfl
  · intro b _ h; simp [rootVec,h]
set_option maxHeartbeats 1800000 in
theorem tor_cart (a b : R) : tor a (cartVec K b) = (H a b : K) := by
  have h : (∑ i, H a (e i) * b i) = H a b := by
    simp +decide [Fin.sum_univ_eight,H,D,e]
    ring
  have he := congrArg (fun z : ℤ => (z : K)) h
  simpa [cartVec,tor] using he
set_option maxHeartbeats 1800000 in
theorem der_cart (a b : R) (ha : D a a = 1) :
    der a (cartVec K b) = -(H a b : K) • rootVec K a := by
  apply Prod.ext
  · funext i; simp [der,cartVec,rootVec]
  funext c
  by_cases h : c = a
  · subst c; simp only [der,tor_cart]; simp [rootVec,ha,cartVec]
  · simp [der,h,rootVec,cartVec]
set_option maxHeartbeats 1800000 in
theorem der_root (a b : R) (ha : D a a = 1) (hb : D b b = 1) :
    der a (rootVec K b) =
      if b = -a then -cartVec K a else
      if D (a+b) (a+b) = 1 then eps K a b • rootVec K (a+b) else 0 := by
  have hz : tor a (rootVec K b) = 0 := by simp [tor,rootVec]
  by_cases he : b = -a
  · subst b
    apply Prod.ext
    · funext i; simp [der,rootVec,cartVec]
    funext c
    have hn : D c c = 1 → c-a ≠ -a := by
      intro hc h
      have hc0 : c = 0 := by rw [sub_eq_iff_eq_add.mp h,neg_add_cancel]
      rw [hc0,zeroD] at hc; omega
    by_cases hc : D c c = 1
    · simp only [der,hz]; simp [hc,cartVec,rootVec,hn hc]
    · simp [der,hc,cartVec]
  apply Prod.ext
  · funext i; simp [der,rootVec,he,Ne.symm he]; split <;> simp [rootVec]
  funext c
  by_cases h : c = a+b
  · subst c
    by_cases hr : D (a+b) (a+b) = 1 <;> simp only [der,hz] <;> simp [he,hr,hb,rootVec]
  have hn : c-a ≠ b := by intro e; apply h; rw [sub_eq_iff_eq_add.mp e,add_comm]
  by_cases hr : D (a+b) (a+b) = 1 <;> simp only [der,hz] <;> simp [he,hr,hn,rootVec,h]
end LiuA45
end

/- Bilinear -/
section
namespace LiuA45
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1500000 in
theorem tor_add (a : R) (v w : Space K) : tor a (v+w) = tor a v + tor a w := by
  simp [tor,mul_add,Finset.sum_add_distrib]
set_option maxHeartbeats 1500000 in
theorem tor_smul (a : R) (z : K) (v : Space K) : tor a (z • v) = z * tor a v := by
  simp [tor,Finset.mul_sum,mul_left_comm]
set_option maxHeartbeats 1500000 in
theorem der_add (a : R) (v w : Space K) : der a (v+w) = der a v + der a w := by
  apply Prod.ext
  · funext i; simp [der,add_mul,add_comm]
  funext b
  simp [der,tor_add]
  split_ifs <;> ring
set_option maxHeartbeats 1500000 in
theorem der_smul (a : R) (z : K) (v : Space K) : der a (z • v) = z • der a v := by
  apply Prod.ext
  · funext i; simp [der,mul_assoc]
  funext b
  simp [der,tor_smul]
  split_ifs <;> ring
set_option maxHeartbeats 1500000 in
theorem br_add_l (v w x : Space K) : bracket (v+w) x = bracket v x + bracket w x := by
  have h : ((0,fun b => tor b (v+w)*x.2 b) : Space K) =
      ((0,fun b => tor b v*x.2 b) : Space K) + ((0,fun b => tor b w*x.2 b) : Space K) := by
    apply Prod.ext
    · simp
    funext b; simp [tor_add,add_mul]
  unfold bracket
  rw [h]
  simp only [Prod.snd_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  abel
set_option maxHeartbeats 1500000 in
theorem br_add_r (v w x : Space K) : bracket v (w+x) = bracket v w + bracket v x := by
  have h : ((0,fun b => tor b v*(w+x).2 b) : Space K) =
      ((0,fun b => tor b v*w.2 b) : Space K) + ((0,fun b => tor b v*x.2 b) : Space K) := by
    apply Prod.ext
    · simp
    funext b; simp [mul_add]
  unfold bracket
  rw [h]
  simp only [der_add,smul_add,Finset.sum_add_distrib]
  abel
set_option maxHeartbeats 1500000 in
theorem br_smul_l (z : K) (v w : Space K) : bracket (z • v) w = z • bracket v w := by
  unfold bracket
  rw [smul_add,Finset.smul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply Prod.ext
    · simp
    funext b; simp [tor_smul,mul_assoc]
  simp [mul_smul]
set_option maxHeartbeats 1500000 in
theorem br_smul_r (z : K) (v w : Space K) : bracket v (z • w) = z • bracket v w := by
  unfold bracket
  rw [smul_add,Finset.smul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · apply Prod.ext
    · simp
    funext b; simp [mul_left_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [der_smul,smul_comm]
set_option maxHeartbeats 1500000 in
theorem br_cart_root (a b : R) : bracket (cartVec K a) (rootVec K b) = (H b a : K) • rootVec K b := by
  have hz : ∑ c ∈ rootSet, (cartVec K a).2 c • der c (rootVec K b) = 0 := by simp [cartVec]
  rw [bracket,hz,add_zero]
  apply Prod.ext
  · simp [rootVec]
  funext c
  by_cases h : c=b <;> simp [tor_cart,rootVec,h]
set_option maxHeartbeats 1500000 in
theorem br_cart_cart (a b : R) : bracket (cartVec K a) (cartVec K b) = 0 := by
  simp [bracket,cartVec]
  rfl
end LiuA45
end

/- Span -/
section
namespace LiuA45
variable {K : Type} [CommRing K]
theorem basis_expand (v : Space K) (hv : Supported v) :
    v = (∑ i, v.1 i • cartVec K (e i)) + ∑ a ∈ rootSet, v.2 a • rootVec K a := by
  apply Prod.ext
  · funext i
    simp [Prod.fst_sum,Finset.sum_apply,cartVec,rootVec,e,mul_ite]
  funext b
  by_cases hb : D b b = 1
  · simp [Prod.snd_sum,Finset.sum_apply,cartVec,rootVec,mul_ite,root_iff,hb]
  · simp [Prod.snd_sum,Finset.sum_apply,cartVec,rootVec,mul_ite,root_iff,hb,hv b hb]

theorem span_ind (P : Space K → Prop) (v : Space K) (hv : Supported v)
    (cart : ∀ a, P (cartVec K a)) (root : ∀ a, D a a = 1 → P (rootVec K a))
    (add : ∀ v w, P v → P w → P (v+w)) (smul : ∀ (z : K) v, P v → P (z • v)) : P v := by
  have hz : P 0 := by simpa using smul 0 _ (cart 0)
  rw [basis_expand v hv]
  apply add
  · exact Finset.sum_induction _ _ (fun _ _ => add _ _) hz (fun i _ => smul _ _ (cart _))
  · exact Finset.sum_induction _ _ (fun _ _ => add _ _) hz
      (fun i hi => smul _ _ (root _ ((root_iff i).mp hi)))
theorem support_cart (a : R) : Supported (cartVec K a) := fun _ _ => rfl
theorem support_root (a : R) (ha : D a a = 1) : Supported (rootVec K a) := by
  intro b hb
  have h : b ≠ a := by rintro rfl; contradiction
  simp [rootVec,h]
theorem support_br (v w : Space K) (hw : Supported w) : Supported (bracket v w) := by
  intro b hb
  simp [bracket,Prod.snd_sum,Finset.sum_apply,hw b hb,der,hb]
end LiuA45
end

/- Epsilon -/
section
namespace LiuA45
variable {K : Type} [CommRing K]
theorem eps_l (a b c : R) : eps K (a+b) c = eps K a c * eps K b c := by
  simp only [eps,Dadd_left]
  split_ifs <;> first | omega | simp
theorem eps_r (a b c : R) : eps K a (b+c) = eps K a b * eps K a c := by
  simp only [eps,Dadd_right]
  split_ifs <;> first | omega | simp
theorem eps_self (a : R) (ha : D a a = 1) : eps K a a = -1 := by simp [eps,ha]
theorem eps_neg_l (a b : R) : eps K (-a) b = eps K a b := by
  simp only [eps,Dneg_left]
  split_ifs <;> first | omega | rfl
theorem eps_neg_r (a b : R) : eps K a (-b) = eps K a b := by
  simp only [eps,Dneg_right]
  split_ifs <;> first | omega | rfl
theorem eps_skew (a b : R) (h : H a b = -1 ∨ H a b = 1) : eps K a b = -eps K b a := by
  unfold H at h; unfold eps
  split_ifs <;> first | omega | simp
theorem eps_sym (a b : R) (h : H a b = 0) : eps K a b = eps K b a := by
  unfold H at h; unfold eps
  split_ifs <;> first | omega | rfl
end LiuA45
end

/- SkewBracket -/
section
namespace LiuA45
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1200000 in
theorem cart_neg (a : R) : cartVec K (-a) = -cartVec K a := by
  apply Prod.ext
  · funext i; simp [cartVec]
  simp [cartVec]
set_option maxHeartbeats 1200000 in
theorem cart_add (a b : R) : cartVec K (a+b) = cartVec K a + cartVec K b := by
  apply Prod.ext
  · funext i; simp [cartVec]
  simp [cartVec]
set_option maxHeartbeats 1200000 in
theorem bracket_rr (a b : R) (ha : D a a = 1) (hb : D b b = 1) :
    bracket (rootVec K a) (rootVec K b) =
      if b = -a then -cartVec K a else
      if D (a+b) (a+b) = 1 then eps K a b • rootVec K (a+b) else 0 := by
  rw [bracket_root a ha,der_root a b ha hb]
set_option maxHeartbeats 1200000 in
theorem rr_skew (a b : R) (ha : D a a = 1) (hb : D b b = 1) :
    bracket (rootVec K a) (rootVec K b) = -bracket (rootVec K b) (rootVec K a) := by
  rw [bracket_rr _ _ ha hb,bracket_rr _ _ hb ha]
  by_cases he : b = -a
  · subst b; simp [cart_neg]
  have he' : a ≠ -b := by intro h; apply he; rw [h,neg_neg]
  by_cases hr : D (a+b) (a+b) = 1
  · have hh : H a b = -1 := by rw [plus,ha,hb] at hr; omega
    simp [he,he',add_comm b a,hr,eps_skew a b (Or.inl hh)]
  · simp [he,he',add_comm b a,hr]
set_option maxHeartbeats 1200000 in
theorem cart_skew (a : R) (v : Space K) (hv : Supported v) :
    bracket (cartVec K a) v = -bracket v (cartVec K a) := by
  refine span_ind (fun v => bracket (cartVec K a) v = -bracket v (cartVec K a)) v hv ?_ ?_ ?_ ?_
  · intro b; rw [br_cart_cart,br_cart_cart,neg_zero]
  · intro b hb; rw [br_cart_root,bracket_root b hb,der_cart b a hb,neg_smul,neg_neg]
  · intro x y hx hy; rw [br_add_r,br_add_l,hx,hy]; abel
  · intro z v h; rw [br_smul_r,br_smul_l,h,smul_neg]
set_option maxHeartbeats 1200000 in
theorem root_skew (a : R) (ha : D a a = 1) (v : Space K) (hv : Supported v) :
    bracket (rootVec K a) v = -bracket v (rootVec K a) := by
  refine span_ind (fun v => bracket (rootVec K a) v = -bracket v (rootVec K a)) v hv ?_ ?_ ?_ ?_
  · intro b; rw [cart_skew _ _ (support_root a ha),neg_neg]
  · intro b hb; exact rr_skew a b ha hb
  · intro x y hx hy; rw [br_add_r,br_add_l,hx,hy]; abel
  · intro z v h; rw [br_smul_r,br_smul_l,h,smul_neg]
set_option maxHeartbeats 1200000 in
theorem br_skew (v w : Space K) (hv : Supported v) (hw : Supported w) :
    bracket v w = -bracket w v := by
  refine span_ind (fun v => bracket v w = -bracket w v) v hv ?_ ?_ ?_ ?_
  · intro b; exact cart_skew b w hw
  · intro b hb; exact root_skew b hb w hw
  · intro x y hx hy; rw [br_add_l,br_add_r,hx,hy]; abel
  · intro z x h; rw [br_smul_l,br_smul_r,h,smul_neg]
end LiuA45
end

/- JacobiBase -/
section
namespace LiuA45
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1100000 in
theorem br_neg_l (x y : Space K) : bracket (-x) y = -bracket x y := by
  simpa using br_smul_l (-1 : K) x y
set_option maxHeartbeats 1100000 in
theorem br_neg_r (x y : Space K) : bracket x (-y) = -bracket x y := by
  simpa using br_smul_r (-1 : K) x y
set_option maxHeartbeats 1100000 in
theorem br_zero_l (x : Space K) : bracket 0 x = 0 := by
  simpa using br_smul_l (0 : K) x x
set_option maxHeartbeats 1100000 in
theorem br_zero_r (x : Space K) : bracket x 0 = 0 := by
  simpa using br_smul_r (0 : K) x x
set_option maxHeartbeats 1100000 in
def J (x y z : Space K) := bracket (bracket x y) z + bracket (bracket y z) x + bracket (bracket z x) y
set_option maxHeartbeats 1100000 in
theorem Jrotate (x y z : Space K) : J x y z = J y z x := by unfold J; abel
set_option maxHeartbeats 1100000 in
theorem Jflip (x y z : Space K) (hx : Supported x) (hy : Supported y) (hz : Supported z) :
    J x y z = -J y x z := by
  unfold J
  rw [br_skew x y hx hy,br_skew y z hy hz,br_skew z x hz hx,br_neg_l,br_neg_l,br_neg_l]
  abel
set_option maxHeartbeats 1100000 in
theorem Jadd (x y z w : Space K) : J (x+y) z w = J x z w + J y z w := by
  simp only [J,br_add_l,br_add_r]; abel
set_option maxHeartbeats 1100000 in
theorem Jsmul (s : K) (x y z : Space K) : J (s • x) y z = s • J x y z := by
  simp only [J,br_smul_l,br_smul_r,smul_add]
set_option maxHeartbeats 1100000 in
theorem Jspan (x y z : Space K) (hx : Supported x)
    (hc : ∀ a, J (cartVec K a) y z = 0)
    (hr : ∀ b, D b b = 1 → J (rootVec K b) y z = 0) : J x y z = 0 := by
  refine span_ind (fun u => J u y z = 0) x hx hc hr ?_ ?_
  · intro v w h g; rw [Jadd,h,g,add_zero]
  · intro t v h; rw [Jsmul,h,smul_zero]
set_option maxHeartbeats 1100000 in
theorem Jrepeat (x z : Space K) (hx : Supported x) (hz : Supported z) (hh : bracket x x = 0) :
    J x x z = 0 := by
  rw [J,hh,br_zero_l,zero_add,br_skew z x hz hx,br_neg_l,add_neg_cancel]
set_option maxHeartbeats 1100000 in
theorem br_rr_same (a : R) (ha : D a a = 1) : bracket (rootVec K a) (rootVec K a) = 0 := by
  have hn : D (a+a) (a+a) ≠ 1 := by rw [plus,H,ha]; omega
  simp [bracket_rr a a ha ha,Ne.symm (neqneg a ha),hn]
set_option maxHeartbeats 1100000 in
def triple (K : Type) [CommRing K] (a b c : R) := J (rootVec K a) (rootVec K b) (rootVec K c)
end LiuA45
end

/- JacobiRoots -/
section
namespace LiuA45
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1500000 in
def nest (K : Type) [CommRing K] (a b c : R) := bracket (bracket (rootVec K a) (rootVec K b)) (rootVec K c)
set_option maxHeartbeats 1500000 in
theorem nested (a b c : R) (ha : D a a = 1) (hb : D b b = 1) (hc : D c c = 1)
    (hop : b ≠ -a) (hz : a+b+c ≠ 0) :
    nest K a b c = if D (a+b) (a+b) = 1 ∧ D (a+b+c) (a+b+c) = 1 then
      (eps K a b * eps K (a+b) c) • rootVec K (a+b+c) else 0 := by
  have hn : c ≠ -(a+b) := by intro h; apply hz; rw [h,add_neg_cancel]
  rw [nest,bracket_rr _ _ ha hb,ite_eq_right hop]
  by_cases h : D (a+b) (a+b) = 1
  · rw [ite_eq_left h,br_smul_l,bracket_rr _ _ h hc,ite_eq_right hn]
    by_cases e : D (a+b+c) (a+b+c) = 1 <;> simp [h,e,mul_smul]
  · simp [h,br_zero_l]
set_option maxHeartbeats 1500000 in
theorem nest_zero (a b c : R) (ha : D a a = 1) (hb : D b b = 1) (hc : D c c = 1)
    (hz : a+b+c = 0) : nest K a b c = eps K a b • cartVec K c := by
  have h : a+b = -c := eq_neg_of_add_eq_zero_left hz
  have hs : D (a+b) (a+b) = 1 := by rw [h,Dneg,hc]
  have hn : b ≠ -a := by intro he; rw [he,add_neg_cancel,zeroD] at hs; omega
  rw [nest,bracket_rr _ _ ha hb,ite_eq_right hn,ite_eq_left hs,br_smul_l,
    bracket_rr _ _ hs hc,h,neg_neg,ite_eq_left rfl,cart_neg,neg_neg]
set_option maxHeartbeats 1500000 in
theorem eps_cycle (a b c : R) (ha : D a a = 1) (hb : D b b = 1) (hc : D c c = 1)
    (hz : a+b+c = 0) : eps K b c = eps K a b := by
  have h : c = -(a+b) := eq_neg_of_add_eq_zero_right hz
  have hp : H a b = -1 := by rw [h,Dneg,plus,ha,hb] at hc; omega
  rw [h,eps_neg_r,eps_r,eps_self b hb,eps_skew b a (Or.inl (by rw [Hsymm,hp]))]
  ring
set_option maxHeartbeats 1500000 in
theorem triple_zero_sum (a b c : R) (ha : D a a = 1) (hb : D b b = 1) (hc : D c c = 1)
    (hz : a+b+c = 0) : triple K a b c = 0 := by
  have h1 : b+c+a = 0 := by rw [← hz]; abel
  have h2 : c+a+b = 0 := by rw [← hz]; abel
  change nest K a b c + nest K b c a + nest K c a b = 0
  rw [nest_zero _ _ _ ha hb hc hz,nest_zero _ _ _ hb hc ha h1,nest_zero _ _ _ hc ha hb h2,
    eps_cycle _ _ _ hb hc ha h1,eps_cycle _ _ _ ha hb hc hz,← smul_add,← smul_add,← cart_add,
    ← cart_add,h2]
  have h0 : cartVec K 0 = 0 := by
    apply Prod.ext
    · funext i; simp [cartVec]
    · rfl
  rw [h0,smul_zero]
end LiuA45
end

/- JacobiRegular -/
section
namespace LiuA45
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1500000 in
theorem triple_cyc (a b c : R) : triple K a b c = triple K b c a := Jrotate _ _ _
set_option maxHeartbeats 1500000 in
theorem chain_cancel (a b c : R) (ha : D a a = 1) (hb : D b b = 1) (hc : D c c = 1)
    (hab : b ≠ -a) (hbc : c ≠ -b) (hca : a ≠ -c)
    (hz : a+b+c ≠ 0) (hr : D (a+b+c) (a+b+c) = 1)
    (hp : H a b = -1) (hq : H b c = -1) (ht : H c a = 0) :
    triple K a b c = 0 := by
  have h1 : b+c+a = a+b+c := by abel
  have h2 : c+a+b = a+b+c := by abel
  have hab' : D (a+b) (a+b) = 1 := by rw [plus,ha,hb,hp]; omega
  have hbc' : D (b+c) (b+c) = 1 := by rw [plus,hb,hc,hq]; omega
  have hca' : D (c+a) (c+a) ≠ 1 := by rw [plus,hc,ha,ht]; omega
  change nest K a b c + nest K b c a + nest K c a b = 0
  rw [nested _ _ _ ha hb hc hab hz,nested _ _ _ hb hc ha hbc (by rw [h1]; exact hz),
    nested _ _ _ hc ha hb hca (by rw [h2]; exact hz),h1,h2]
  simp only [hab',hbc',hca',hr,not_false_eq_true,and_self,ite_true,false_and,ite_false,add_zero]
  rw [← add_smul,eps_l,eps_l,eps_sym c a ht,eps_skew b a (Or.inl (by rw [Hsymm,hp]))]
  have he : eps K a b * (eps K a c * eps K b c) +
      eps K b c * (-eps K a b * eps K a c) = 0 := by ring
  rw [he,zero_smul]
set_option maxHeartbeats 1500000 in
theorem triple_regular (a b c : R) (ha : D a a = 1) (hb : D b b = 1) (hc : D c c = 1)
    (hab : b ≠ -a) (hbc : c ≠ -b) (hca : a ≠ -c) : triple K a b c = 0 := by
  by_cases hz : a+b+c = 0
  · exact triple_zero_sum _ _ _ ha hb hc hz
  have h1 : b+c+a = a+b+c := by abel
  have h2 : c+a+b = a+b+c := by abel
  by_cases hr : D (a+b+c) (a+b+c) = 1
  · have m (x y : R) (hx : D x x = 1) (hy : D y y = 1) (he : y ≠ -x) : -1 ≤ H x y := by
      have t := dpos (x+y) (by intro h; exact he (eq_neg_of_add_eq_zero_right h))
      rw [plus,hx,hy] at t; omega
    have f := m a b ha hb hab
    have g := m b c hb hc hbc
    have h := m c a hc ha hca
    have e := hr
    rw [plus,plus,ha,hb,hc,Hsymm (a+b) c,Hsum,Hsymm c b] at e
    have cases : (H a b = -1 ∧ H b c = -1 ∧ H c a = 0) ∨
        (H b c = -1 ∧ H c a = -1 ∧ H a b = 0) ∨
        (H c a = -1 ∧ H a b = -1 ∧ H b c = 0) := by omega
    rcases cases with ⟨p,q,r⟩|⟨p,q,r⟩|⟨p,q,r⟩
    · exact chain_cancel _ _ _ ha hb hc hab hbc hca hz hr p q r
    · rw [triple_cyc]
      exact chain_cancel _ _ _ hb hc ha hbc hca hab (h1 ▸ hz) (by rw [h1]; exact hr) p q r
    · rw [triple_cyc,triple_cyc b c a]
      exact chain_cancel _ _ _ hc ha hb hca hab hbc (h2 ▸ hz) (by rw [h2]; exact hr) p q r
  change nest K a b c + nest K b c a + nest K c a b = 0
  rw [nested _ _ _ ha hb hc hab hz,nested _ _ _ hb hc ha hbc (by rw [h1]; exact hz),
    nested _ _ _ hc ha hb hca (by rw [h2]; exact hz),h1,h2]
  simp [hr]
end LiuA45
end

/- JacobiOpposite -/
section
namespace LiuA45
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1400000 in
theorem opp_first (a c : R) (ha : D a a = 1) :
    nest K a (-a) c = -(H a c : K) • rootVec K c := by
  rw [nest,bracket_rr _ _ ha (by rw [Dneg,ha]),ite_eq_left rfl,br_neg_l,br_cart_root,Hsymm,neg_smul]
set_option maxHeartbeats 1400000 in
theorem triple_opp (a c : R) (ha : D a a = 1) (hc : D c c = 1) :
    triple K a (-a) c = 0 := by
  have hn : D (-a) (-a) = 1 := by rw [Dneg,ha]
  by_cases he : c = a
  · subst c; rw [triple_cyc,triple_cyc (-a) a a]
    exact Jrepeat _ _ (support_root a ha) (support_root _ hn) (br_rr_same a ha)
  by_cases hg : c = -a
  · subst c; rw [triple_cyc]
    exact Jrepeat _ _ (support_root _ hn) (support_root _ ha) (br_rr_same _ hn)
  have h1 : -a+c+a = c := by abel
  have h2 : c+a+ -a = c := by abel
  have h0 : c ≠ 0 := by intro h; rw [h,zeroD] at hc; omega
  have hh : H a c = 0 ∨ H a c = 1 ∨ H a c = -1 := by
    have h := pair_range c a hc ha he hg
    rw [Hsymm c a] at h; omega
  have d1 : D (-a+c) (-a+c) = 1 ↔ H a c = 1 := by
    rw [plus,hn,hc,Hsymm (-a),Hneg,Hsymm]; omega
  have d2 : D (c+a) (c+a) = 1 ↔ H a c = -1 := by rw [plus,hc,ha,Hsymm]; omega
  change nest K a (-a) c + nest K (-a) c a + nest K c a (-a) = 0
  rw [opp_first _ _ ha,nested _ _ _ hn hc ha (by simpa using he) (by rw [h1]; exact h0),
    nested _ _ _ hc ha hn (by intro h; apply hg; rw [h,neg_neg]) (by rw [h2]; exact h0),
    h1,h2]
  simp only [d1,d2]
  rcases hh with h|h|h
  · simp [h,hc]
  · have ht : eps K (-a) c * eps K (-a+c) a = 1 := by
      rw [eps_l,eps_neg_l,eps_neg_l,eps_self a ha,eps_skew c a (Or.inr (by rw [Hsymm,h]))]
      simpa using eps_square (K := K) a c
    simp [h,hc,ht]
  · have ht : eps K c a * eps K (c+a) (-a) = -1 := by
      rw [eps_neg_r,eps_l,eps_self a ha,← mul_assoc,eps_square,one_mul]
    simp [h,hc,ht]
set_option maxHeartbeats 1400000 in
theorem Jroots (a b c : R) (ha : D a a = 1) (hb : D b b = 1) (hc : D c c = 1) :
    triple K a b c = 0 := by
  by_cases h : b = -a
  · subst b; exact triple_opp _ _ ha hc
  by_cases g : c = -b
  · subst c; rw [triple_cyc]; exact triple_opp _ _ hb ha
  by_cases t : a = -c
  · subst a; rw [triple_cyc,triple_cyc b c (-c)]; exact triple_opp _ _ hc hb
  exact triple_regular _ _ _ ha hb hc h g t
end LiuA45
end

/- Jacobi -/
section
namespace LiuA45
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1600000 in
theorem br_rc (a b : R) (ha : D a a = 1) :
    bracket (rootVec K a) (cartVec K b) = -(H a b : K) • rootVec K a := by
  rw [bracket_root _ ha,der_cart _ _ ha]
set_option maxHeartbeats 1600000 in
theorem Jccr (a b c : R) (hc : D c c = 1) :
    J (cartVec K a) (cartVec K b) (rootVec K c) = 0 := by
  rw [J,br_cart_cart,br_zero_l,zero_add,br_cart_root,br_smul_l,br_rc c a hc,
    br_smul_l,br_rc c b hc,smul_smul,smul_smul,← add_smul]
  rw [show (H c b : K) * -(H c a : K) + -(H c a : K) * -(H c b : K) = 0 by ring,zero_smul]
set_option maxHeartbeats 1600000 in
theorem Jcrr (a b c : R) (hb : D b b = 1) (hc : D c c = 1) :
    J (cartVec K a) (rootVec K b) (rootVec K c) = 0 := by
  rw [J,br_cart_root,br_smul_l,br_rc c a hc,br_smul_l,rr_skew c b hc hb,smul_neg,neg_smul,neg_neg]
  by_cases he : c = -b
  · subst c
    have e : H (-b) a = -H b a := by rw [Hsymm,Hneg,Hsymm]
    rw [bracket_rr b _ hb hc,ite_eq_left rfl,br_neg_l,br_cart_cart,neg_zero,add_zero,e,
      Int.cast_neg,neg_smul,add_neg_cancel]
  by_cases hr : D (b+c) (b+c) = 1
  · have h : H (b+c) a = H b a + H c a := by rw [Hsymm,Hsum,Hsymm a b,Hsymm a c]
    rw [bracket_rr b c hb hc,ite_eq_right he,ite_eq_left hr,br_smul_l,br_rc _ _ hr,
      smul_comm (eps K b c),h,Int.cast_add,neg_smul,add_smul]
    abel
  · rw [bracket_rr b c hb hc,ite_eq_right he,ite_eq_right hr,br_zero_l]; simp

set_option maxHeartbeats 1600000 in
theorem Jcart (a : R) (x y : Space K) (hx : Supported x) (hy : Supported y) :
    J (cartVec K a) x y = 0 := by
  rw [Jrotate]
  refine Jspan _ _ _ hx ?_ ?_
  · intro b; rw [Jrotate]
    refine Jspan _ _ _ hy ?_ ?_
    · intro c; simp [J,br_cart_cart,br_zero_l]
    · intro c hc; rw [Jrotate]; exact Jccr a b c hc
  · intro b hb; rw [Jrotate]
    refine Jspan _ _ _ hy ?_ ?_
    · intro c; exact Jccr c a b hb
    · intro c hc; rw [Jrotate]; exact Jcrr a b c hb hc

set_option maxHeartbeats 1600000 in
theorem jacobi (x y z : Space K) (hx : Supported x) (hy : Supported y) (hz : Supported z) :
    J x y z = 0 := by
  refine Jspan _ _ _ hx (fun a => Jcart a y z hy hz) ?_
  intro a ha; rw [Jrotate]
  refine Jspan _ _ _ hy (fun b => Jcart b _ _ hz (support_root a ha)) ?_
  intro b hb; rw [Jrotate]
  refine Jspan _ _ _ hz (fun c => Jcart c _ _ (support_root a ha) (support_root b hb)) ?_
  intro c hc; exact Jroots c a b hc ha hb
end LiuA45
end

/- ExpRoot -/
section
namespace LiuA45
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1800000 in
def quadratic (a : R) (v : Space K) : Space K := v.2 (-a) • rootVec K a
set_option maxHeartbeats 1800000 in
theorem step_exp (a : R) (ha : D a a = 1) (v : Space K) (hv : Supported v) (z : K) :
    step v (a,z) = v + z • der a v + z^2 • quadratic a v := by
  apply Prod.ext
  · funext i; simp [step,der,quadratic,rootVec]; ring
  funext b
  by_cases hb : D b b = 1
  · by_cases he : b = a
    · subst b
      simp [step,der,quadratic,rootVec,ha,tor,H,zeroD]
      ring
    simp [step,der,quadratic,rootVec,he,hb,eps]
  · have hn : b ≠ a := by intro h; rw [h] at hb; contradiction
    simp [step,der,quadratic,rootVec,hn,hb,hv b hb]
set_option maxHeartbeats 1800000 in
theorem tor_der (a : R) (ha : D a a = 1) (v : Space K) :
    tor a (der a v) = -(v.2 (-a)*2) := by
  have he : (∑ i, (a i : K) * (H a (e i) : K)) = 2 := by
    have h := congrArg (fun x : ℤ => (x : K)) (sum_pair a)
    simpa [ha] using h
  unfold tor
  rw [← he,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [der]
  ring
set_option maxHeartbeats 1800000 in
theorem der_negzero (a : R) (ha : D a a = 1) (v : Space K) : (der a v).2 (-a) = 0 := by
  have h : D (-a-a) (-a-a) ≠ 1 := by rw [diff,Dneg,Hsymm,Hneg,H,ha]; omega
  simp [der,Dneg,ha,neqneg a ha,h]
set_option maxHeartbeats 1800000 in
theorem der_sq (a : R) (ha : D a a = 1) (v : Space K) :
    der a (der a v) = (2:K) • quadratic a v := by
  apply Prod.ext
  · funext i
    rw [der]; dsimp only; rw [der_negzero a ha]
    simp [quadratic,rootVec]
  funext b
  by_cases he : b = a
  · subst b
    rw [der]; dsimp only; rw [tor_der a ha]
    simp [ha,zeroD,quadratic,rootVec]
    ring
  by_cases hb : D b b = 1
  · by_cases hr : D (b-a) (b-a) = 1
    · have hn : b-a ≠ a := by
        intro h
        rw [sub_eq_iff_eq_add.mp h,plus,H,ha] at hb
        omega
      simp [der,he,hb,hr,hn,one_step a b ha hb hr,quadratic,rootVec]
    · simp [der,he,hb,hr,quadratic,rootVec]
  · simp [der,hb,quadratic,rootVec,he]
end LiuA45
end

/- Derivation -/
section
namespace LiuA45
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1500000 in
theorem derivation (x v w : Space K) (hx : Supported x) (hv : Supported v) (hw : Supported w) :
    bracket x (bracket v w) = bracket (bracket x v) w + bracket v (bracket x w) := by
  have h := jacobi x v w hx hv hw
  rw [J,br_skew (bracket v w) x (support_br v w hw) hx,br_skew w x hw hx,br_neg_l,
    br_skew (bracket x w) v (support_br x w hw) hv,neg_neg] at h
  calc
    _ = bracket x (bracket v w) + 0 := by rw [add_zero]
    _ = _ := by rw [← h]; abel
set_option maxHeartbeats 1500000 in
theorem dbr (a : R) (ha : D a a = 1) (v w : Space K) (hv : Supported v) (hw : Supported w) :
    der a (bracket v w) = bracket (der a v) w + bracket v (der a w) := by
  simpa only [bracket_root a ha] using derivation (rootVec K a) v w (support_root _ ha) hv hw

set_option maxHeartbeats 1500000 in
theorem qbr (a : R) (ha : D a a = 1) (v w : Space K) (hv : Supported v) (hw : Supported w)
    (h3 : (3 : K) = 0) :
    quadratic a (bracket v w) =
      bracket (quadratic a v) w + bracket (der a v) (der a w) + bracket v (quadratic a w) := by
  have h := der_sq a ha (bracket v w)
  rw [dbr a ha v w hv hw,der_add,dbr a ha _ _ (der_support _ _) hw,
    dbr a ha _ _ hv (der_support _ _),der_sq a ha,der_sq a ha,br_smul_l,br_smul_r] at h
  have h2 : (2:K) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [show (2:K)+1 = 3 by ring,h3]
  have he : (2:K) • quadratic a (bracket v w) = (2:K) •
      (bracket (quadratic a v) w + bracket (der a v) (der a w) + bracket v (quadratic a w)) := by
    rw [← h,smul_add,smul_add,two_smul K (bracket (der a v) (der a w))]
    abel
  simpa only [h2,neg_smul,one_smul,neg_inj] using he
set_option maxHeartbeats 1500000 in
theorem cubic_cancel (a : R) (ha : D a a = 1) (v w : Space K) :
    bracket (quadratic a v) (der a w) + bracket (der a v) (quadratic a w) = 0 := by
  rw [quadratic,quadratic,br_smul_l,br_smul_r,br_skew (der a v) _ (der_support _ _) (support_root a ha),
    bracket_root a ha,bracket_root a ha,der_sq a ha,der_sq a ha,quadratic,quadratic,
    smul_neg,smul_smul,smul_smul,smul_smul,smul_smul]
  rw [show v.2 (-a)*2*w.2 (-a) = w.2 (-a)*2*v.2 (-a) by ring,add_neg_cancel]
set_option maxHeartbeats 1500000 in
theorem quartic_zero (a : R) (ha : D a a = 1) (v w : Space K) :
    bracket (quadratic a v) (quadratic a w) = 0 := by
  rw [quadratic,quadratic,br_smul_l,br_smul_r,br_rr_same a ha,smul_zero,smul_zero]
end LiuA45
end

/- Covariant -/
section
namespace LiuA45
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1400000 in
theorem step_br (a : R) (ha : D a a = 1) (v w : Space K)
    (hv : Supported v) (hw : Supported w) (z : K) (h3 : (3:K) = 0) :
    step (bracket v w) (a,z) = bracket (step v (a,z)) (step w (a,z)) := by
  rw [step_exp _ ha _ (support_br v w hw),step_exp _ ha _ hv,step_exp _ ha _ hw,dbr a ha v w hv hw,
    qbr a ha v w hv hw h3]
  have h : bracket (quadratic a v) (der a w) = -bracket (der a v) (quadratic a w) :=
    eq_neg_of_add_eq_zero_left (cubic_cancel a ha v w)
  simp only [br_add_l,br_add_r,br_smul_l,br_smul_r,quartic_zero a ha,h,smul_add,smul_neg,
    smul_zero,smul_smul,← pow_two,mul_comm (z^2) z]
  abel
set_option maxHeartbeats 1400000 in
theorem step_zero_vec (a : R) (z : K) : step 0 (a,z) = (0 : Space K) := by
  apply Prod.ext
  · funext i; simp [step]
  funext b; simp [step]
set_option maxHeartbeats 1400000 in
theorem step_ad (a : R) (ha : D a a = 1) (v w : Space K)
    (hv : Supported v) (hw : Supported w) (z : K) (h3 : (3:K) = 0) (n : ℕ) :
    step ((bracket v)^[n] w) (a,z) = (bracket (step v (a,z)))^[n] (step w (a,z)) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,
      ih _ (support_br v w hw),step_br a ha v w hv hw z h3]
set_option maxHeartbeats 1400000 in
def Nil27 (v : Space K) : Prop := ∀ w : Space K, Supported w → (bracket v)^[27] w = 0
set_option maxHeartbeats 1400000 in
theorem nil_step (a : R) (ha : D a a = 1) (v : Space K) (hv : Supported v)
    (hn : Nil27 v) (z : K) (h3 : (3:K) = 0) : Nil27 (step v (a,z)) := by
  intro w hw
  have he := step_ad a ha v (step w (a,-z)) hv (supported_step _ _) z h3 27
  rw [hn _ (supported_step _ _),step_zero_vec,step_add a ha,neg_add_cancel,step_zero w hw] at he
  exact he.symm
set_option maxHeartbeats 1400000 in
theorem nil_fold (v : Space K) (hv : Supported v) (hn : Nil27 v) (h3 : (3:K) = 0)
    (w : List (R × K)) (hw : ∀ p ∈ w, D p.1 p.1 = 1) : Nil27 (w.foldl step v) := by
  induction w generalizing v with
  | nil => exact hn
  | cons p ps ih =>
    exact ih _ (supported_step v p) (nil_step _ (hw p (by simp)) _ hv hn p.2 h3)
      (fun x hx => hw x (List.mem_cons_of_mem _ hx))
end LiuA45
end

/- Cube -/
section
namespace LiuA45
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def negs : List T := (List.finRange 8).map fun i => (-e i,0,1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def cube : List T := [
(![1,0,1,0,1,1,0,0],1,1),
(![1,0,1,1,1,0,0,0],1,1),
(![1,1,0,0,1,1,0,0],1,-1),
(![1,1,1,0,1,0,0,0],1,1),
(![1,1,1,1,0,0,0,0],1,-1),
(![2,1,1,1,2,1,0,0],2,-1),
(![2,1,2,1,1,1,0,0],2,-1)]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
def clean (v : List T) := v.filter (fun x => x.2.2 != 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cube_checks : checks negs cube = true ∧
    clean (cube.foldl act negs) = negs ++ [(θ,3,1)] := by decide +kernel
variable {K : Type} [CommRing K]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ev_clean (t : K) (v : List T) : ev t v = ev t (clean v) := by
  funext b
  induction v with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.2.2 = 0
    · simp [clean,h,ev,term,val,ih]
    · simp [clean,h,ev,ih]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ev_negs (t : K) : ev t negs = datum 0 := by
  funext b
  have hn : (List.finRange 8) = [0,1,2,3,4,5,6,7] := by decide
  have h := congrFun (ev_initial (K := K) 0) b
  simpa [initial,negs,hn,ev,term,val] using h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem ev_end (t : K) : ev t (negs ++ [(θ,3,1)]) = datum (t^3) := by
  funext b
  have hn : (List.finRange 8) = [0,1,2,3,4,5,6,7] := by decide
  have h := congrFun (ev_initial (t^3)) b
  simpa [initial,negs,hn,ev,term,val,add_assoc,add_left_comm,add_comm] using h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem cube_conjugate (t : K) (h3 : (3:K) = 0) :
    (∀ p ∈ cube.map (letter t), D p.1 p.1 = 1) ∧
    (cube.map (letter t)).foldl step (0,datum (0:K)) = (0,datum (t^3)) := by
  have hv : Valid negs := fun x hx => valid_initial x (List.mem_cons_of_mem _ hx)
  have h := fold_eq t h3 cube negs hv cube_checks.1
  rwa [ev_negs,ev_clean t (cube.foldl act negs),cube_checks.2,ev_end] at h
end LiuA45
end

/- Natural -/
section
namespace LiuA45
variable {K : Type} [CommRing K]
set_option maxHeartbeats 1500000 in
theorem supp_add {v w : Space K} (hv : Supported v) (hw : Supported w) : Supported (v+w) :=
  fun b hb => by simp [hv b hb,hw b hb]
set_option maxHeartbeats 1500000 in
theorem supp_smul (z : K) {v : Space K} (hv : Supported v) : Supported (z • v) :=
  fun b hb => by simp [hv b hb]
set_option maxHeartbeats 1500000 in
theorem supp_sub {v w : Space K} (hv : Supported v) (hw : Supported w) : Supported (v-w) :=
  fun b hb => by simp [hv b hb,hw b hb]
end LiuA45
end

section
namespace LiuA45.Orbit
variable {k : Type} [Field k]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem grade_four (b : R) (hb : D b b = 1) : b 2 ≤ 4 := by
  have h : ∀ a ∈ roots, a 2 ≤ 4 := by decide +kernel
  exact h b (mem_roots b hb)
end LiuA45.Orbit
end

/- Grade -/
section
namespace LiuA45.Orbit
variable {k : Type} [CommRing k]
set_option maxHeartbeats 1800000 in
def low (d : ℤ) (v : Space k) := (0 < d → v.1 = 0) ∧ ∀ a : R, D a a = 1 → a 2 < d → v.2 a = 0
set_option maxHeartbeats 1800000 in
theorem low_br (d e : ℤ) (v w : Space k) (hv : low d v) (hw : low e w) :
    low (d+e) (bracket v w) := by
  constructor
  · intro hd; funext i
    simp only [bracket,Prod.fst_add,Prod.fst_sum,Pi.add_apply,Pi.zero_apply,zero_add,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro a ha
    have hr := (root_iff _).mp ha
    by_cases h : a 2 < d
    · simp [hv.2 a hr h]
    · simp [der,hw.2 (-a) (by rw [Dneg,hr]) (by rw [Pi.neg_apply]; omega)]
  intro b hb hi
  simp only [bracket,Prod.snd_add,Prod.snd_sum,Pi.add_apply,Finset.sum_apply]
  have hz : tor b v * w.2 b = 0 := by
    by_cases h : 0 < d
    · simp [tor,hv.1 h]
    · simp [hw.2 b hb (by omega)]
  rw [hz,zero_add]
  apply Finset.sum_eq_zero
  intro a ha
  have hr := (root_iff _).mp ha
  by_cases h : a 2 < d
  · simp [hv.2 a hr h]
  have hz' : (if b = a then -tor a w else 0) = 0 := by
    split
    next he => subst b; simp [tor,hw.1 (by omega)]
    next => rfl
  simp only [der,hb,ite_true,hz',zero_add,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  split
  next h => rw [hw.2 _ h (by rw [Pi.sub_apply]; omega),mul_zero,mul_zero]
  next => ring
set_option maxHeartbeats 1800000 in
structure Above (d : ℤ) (v : Space k) : Prop where
  supp : Supported v
  lo : low d v
variable {d e : ℤ} {v w : Space k}
set_option maxHeartbeats 1800000 in
theorem Above.br (h : Above d v) (g : Above e w) : Above (d+e) (bracket v w) :=
  ⟨support_br _ _ g.supp,low_br _ _ _ _ h.lo g.lo⟩
set_option maxHeartbeats 1800000 in
theorem Above.weaken (h : Above d v) (he : e ≤ d) : Above e v :=
  ⟨h.supp,fun h0 => h.lo.1 (by omega),fun a ha hh => h.lo.2 a ha (by omega)⟩
set_option maxHeartbeats 1800000 in
theorem Above.add (h : Above d v) (g : Above d w) : Above d (v+w) :=
  ⟨supp_add h.supp g.supp,fun h0 => by simp [h.lo.1 h0,g.lo.1 h0],
   fun a ha hh => by simp [h.lo.2 a ha hh,g.lo.2 a ha hh]⟩
set_option maxHeartbeats 1800000 in
theorem Above.sub (h : Above d v) (g : Above d w) : Above d (v-w) :=
  ⟨supp_sub h.supp g.supp,fun h0 => by simp [h.lo.1 h0,g.lo.1 h0],
   fun a ha hh => by simp [h.lo.2 a ha hh,g.lo.2 a ha hh]⟩
set_option maxHeartbeats 1800000 in
theorem Above.smul (h : Above d v) (z : k) : Above d (z • v) :=
  ⟨supp_smul _ h.supp,fun h0 => by simp [h.lo.1 h0],fun a ha hh => by simp [h.lo.2 a ha hh]⟩
set_option maxHeartbeats 1800000 in
theorem Above.zero (h : Above d v) (hd : 4 < d) : v = 0 := by
  apply Prod.ext (h.lo.1 (by omega))
  funext a
  by_cases ha : D a a = 1
  · exact h.lo.2 a ha (lt_of_le_of_lt (grade_four a ha) hd)
  exact h.supp a ha
set_option maxHeartbeats 1800000 in
theorem above_root (a : R) (ha : D a a = 1) (hd : d ≤ a 2) : Above d (rootVec k a) := by
  refine ⟨support_root _ ha,fun _ => rfl,?_⟩
  intro b _ hb
  have h : b ≠ a := by rintro rfl; omega
  simp [rootVec,h]
set_option maxHeartbeats 1800000 in
theorem above_zero (d : ℤ) : Above d (0 : Space k) :=
  ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ _ => rfl⟩
end LiuA45.Orbit
end
