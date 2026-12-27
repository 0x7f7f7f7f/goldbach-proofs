import Mathlib
import Conjectures.CenterManuscripts.PlaneMazurBound.Level17
import Conjectures.CenterManuscripts.MazurElevenModel

section X017Trace

/-!
Two trace coordinates for a geometric orbit of order 17.

The rational polynomial engine and the trace formulae are from
CGandGameEngineLearner/goldbach-proofs, c5da554a9fe50e81035c99b22e0c75c63a87eb54,
PlaneMazurBound/Engine.lean and Trace17.lean. We reuse its expression trees and
its kernel certificate theorem. Transfer of polynomial identities to the
algebraic closure is by interpolation, before introducing any denominators.
The trace reduction below adapts the rational proof to geometric points and
retains both traces and the equations needed to recover j.
-/

noncomputable section
namespace X017
open Plane17 Plane17.Bi

abbrev L := AlgebraicClosure ℚ

/-- Evaluation of the signed bivariate expression in any commutative ring. -/
def bval {R : Type} [CommRing R] (x y : R) : Bi → R
  | .num n => n
  | .u => x
  | .v => y
  | .hor f g => bval x y f + x * bval x y g
  | .ver f g => bval x y f + y * bval x y g
  | .add f g => bval x y f + bval x y g
  | .mul f g => bval x y f * bval x y g
  | .neg f => -bval x y f

private lemma map_bval {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (x y : R) (f : Bi) : φ (bval x y f) = bval (φ x) (φ y) f := by
  induction f <;> simp [bval, *]

private lemma rat_bval (x y : ℚ) (f : Bi) : bval x y f = Bi.value x y f := by
  induction f <;> simp [bval, Bi.value, *]

open Polynomial in
private lemma extend_one (p : Polynomial L)
    (h : ∀ a : ℚ, p.eval (algebraMap ℚ L a) = 0) (x : L) : p.eval x = 0 := by
  have hp : p = 0 := by
    apply p.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (algebraMap ℚ L).injective).mono
    rintro _ ⟨a, rfl⟩
    exact h a
  rw [hp, eval_zero]

open Polynomial in
private lemma transfer (f : Bi) (h : ∀ a b : ℚ, Bi.value a b f = 0)
    (x y : L) : bval x y f = 0 := by
  have hq (a b : ℚ) : bval (algebraMap ℚ L a) (algebraMap ℚ L b) f = 0 := by
    rw [← map_bval, rat_bval, h, map_zero]
  have he (u v : Polynomial L) (w : L) :
      (bval u v f).eval w = bval (u.eval w) (v.eval w) f :=
    map_bval (evalRingHom w) u v f
  have h1 (a : ℚ) : bval (algebraMap ℚ L a) y f = 0 := by
    have e (b : ℚ) : (bval (C (algebraMap ℚ L a)) X f).eval (algebraMap ℚ L b) = 0 := by
      rw [he, eval_C, eval_X, hq]
    simpa only [he, eval_C, eval_X] using extend_one _ e y
  have h2 (a : ℚ) : (bval X (C y) f).eval (algebraMap ℚ L a) = 0 := by
    rw [he, eval_X, eval_C, h1]
  simpa only [he, eval_X, eval_C] using extend_one _ h2 x

theorem checkBi (f : Bi) (a b : ℕ)
    (ha : (Bi.split 1 1 f).1 + (Bi.split 1 1 f).2 < a)
    (hb : (Bi.split a 1 f).1 + (Bi.split a 1 f).2 < b)
    (he : (Bi.split a b f).1 = (Bi.split a b f).2) (x y : L) : bval x y f = 0 :=
  transfer f (Bi.certify f a b ha hb he) x y

structure Realizes (s t x : L) (a : Fr) : Prop where
  hn : bval s t a.den ≠ 0
  he : bval s t a.num = x * bval s t a.den

namespace Realizes
variable {s t x y : L} {a b : Fr}

theorem cast (h : Realizes s t x a) (e : x = y) : Realizes s t y a := e ▸ h
theorem literal (s t : L) (n : ℕ) : Realizes s t n (Fr.lit n) := by
  constructor <;> simp [Fr.lit, bval]

theorem plus (h : Realizes s t x a) (k : Realizes s t y b) : Realizes s t (x+y) (a.plus b) := by
  constructor
  · exact mul_ne_zero h.hn k.hn
  · simp only [Fr.plus, bval, h.he, k.he]
    ring

theorem minus (h : Realizes s t x a) (k : Realizes s t y b) : Realizes s t (x-y) (a.minus b) := by
  constructor
  · exact mul_ne_zero h.hn k.hn
  · simp only [Fr.minus, bval, h.he, k.he]
    ring

theorem times (h : Realizes s t x a) (k : Realizes s t y b) : Realizes s t (x*y) (a.times b) := by
  constructor
  · exact mul_ne_zero h.hn k.hn
  · simp only [Fr.times, bval, h.he, k.he]
    ring

theorem divideBy (h : Realizes s t x a) (k : Realizes s t y b) (hy : y ≠ 0) : Realizes s t (x/y) (a.over b) := by
  constructor
  · apply mul_ne_zero h.hn
    rw [k.he]
    exact mul_ne_zero hy k.hn
  · simp only [Fr.over, bval, h.he, k.he]
    rw [mul_left_comm (bval s t a.den) y, ← mul_assoc (x/y), div_mul_cancel₀ _ hy, mul_assoc]

theorem simplify (h : Realizes s t x a) (c : Bi)
    (hn : bval s t (add a.num (neg (mul b.num c))) = 0)
    (hd : bval s t (add a.den (neg (mul b.den c))) = 0) :
    Realizes s t x b := by
  simp only [bval, ← sub_eq_add_neg, sub_eq_zero] at hn hd
  have hnz := h.hn
  rw [hd] at hnz
  refine ⟨left_ne_zero_of_mul hnz, ?_⟩
  apply mul_right_cancel₀ (right_ne_zero_of_mul hnz)
  rw [← hn, h.he, hd, mul_assoc]
end Realizes

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private theorem identity (s t : L) :
    bval s t (add lhs (neg (mul Bi.cond quo))) = 0 := by
  apply checkBi _ (2^200) (2^13000)
  all_goals decide +kernel

open Plane17.Bi.Fr

private def z1 := lit 0
private def z2 := lit 1
private def z3 : Fr := ⟨u, Bi.num 1⟩
private def z4 : Fr := ⟨v, Bi.num 1⟩
private def tx : Fr := ⟨qx, dx⟩
private def ty : Fr := ⟨qy, dy⟩

private def z5 : Fr := ⟨body [
    [0, -1],
    [0, 1]], body [
    [],
    [-1, 1]]⟩
private def z6 : Fr := ⟨body [
    [],
    [0, -1],
    [1]], body [
    [1],
    [-2],
    [1]]⟩
private def z7 : Fr := ⟨body [
    [0, 1],
    [0, -3, 1],
    [0, 2, -1]], body [
    [0, 0, 1],
    [0, -2],
    [1]]⟩
private def z8 : Fr := ⟨body [
    [0, 0, 1],
    [0, -1, -1],
    [0, 0, 1],
    [1, -1]], body [
    [1],
    [-4, 2],
    [4, -4, 1]]⟩
private def z9 : Fr := ⟨body [
    [],
    [0, 1, 1],
    [0, -5, -1, 1],
    [0, 7, -3],
    [0, -2, 1]], body [
    [0, 0, 1],
    [0, 0, -2],
    [0, -2, 3],
    [0, 2, -2],
    [1, -2, 1]]⟩
private def cc : Fr := ⟨body [
    [],
    [0, 0, -1]], body [
    [-1, 1]]⟩

private def ccRaw : Fr := (((z3.times z3).times z4).over (z2.minus z3))
private def ccFactor : Bi := body [
    [-1]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem ccReduce {s t x : L} (h : Realizes s t x ccRaw) : Realizes s t x cc := by
  apply h.simplify ccFactor
  all_goals
    apply checkBi _ (2^50) (2^1300)
    all_goals decide +kernel

private def z5Raw : Fr := ((cc.times (z2.minus z4)).over (z3.times (z4.times z4)))
private def z5Factor : Bi := body [
    [],
    [0, 1]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem z5Reduce {s t x : L} (h : Realizes s t x z5Raw) : Realizes s t x z5 := by
  apply h.simplify z5Factor
  all_goals
    apply checkBi _ (2^50) (2^1300)
    all_goals decide +kernel

private def z6Raw : Fr := ((cc.times (z2.minus z5)).over (z4.times (z5.times z5)))
private def z6Factor : Bi := body [
    [],
    [],
    [0, 0, 1, -2, 1]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem z6Reduce {s t x : L} (h : Realizes s t x z6Raw) : Realizes s t x z6 := by
  apply h.simplify z6Factor
  all_goals
    apply checkBi _ (2^50) (2^1300)
    all_goals decide +kernel

private def z7Raw : Fr := ((cc.times (z2.minus z6)).over (z5.times (z6.times z6)))
private def z7Factor : Bi := body [
    [],
    [],
    [0, 1, -1],
    [0, -3, 3],
    [0, 3, -3],
    [0, -1, 1]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem z7Reduce {s t x : L} (h : Realizes s t x z7Raw) : Realizes s t x z7 := by
  apply h.simplify z7Factor
  all_goals
    apply checkBi _ (2^50) (2^1300)
    all_goals decide +kernel

private def z8Raw : Fr := ((cc.times (z2.minus z7)).over (z6.times (z7.times z7)))
private def z8Factor : Bi := body [
    [],
    [0, 0, 0, 0, 0, 1, -1],
    [0, 0, 0, 0, -3, 1, 2],
    [0, 0, 0, 3, 3, -5, -1],
    [0, 0, -1, -5, 3, 3],
    [0, 0, 2, 1, -3],
    [0, 0, -1, 1]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem z8Reduce {s t x : L} (h : Realizes s t x z8Raw) : Realizes s t x z8 := by
  apply h.simplify z8Factor
  all_goals
    apply checkBi _ (2^50) (2^1300)
    all_goals decide +kernel

private def z9Raw : Fr := ((cc.times (z2.minus z8)).over (z7.times (z8.times z8)))
private def z9Factor : Bi := body [
    [0, 0, 0, -1, 1],
    [0, 0, 2, 5, -10, 3],
    [0, -1, -13, 2, 27, -18, 3],
    [0, 7, 26, -43, -8, 27, -10, 1],
    [0, -18, -7, 62, -43, 2, 5, -1],
    [0, 20, -28, -7, 26, -13, 2],
    [0, -8, 20, -18, 7, -1]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem z9Reduce {s t x : L} (h : Realizes s t x z9Raw) : Realizes s t x z9 := by
  apply h.simplify z9Factor
  all_goals
    apply checkBi _ (2^50) (2^1300)
    all_goals decide +kernel

private def txRaw : Fr := ((((((((((z1.minus z5).over (z1.minus z2)).plus ((z2.minus z7).over (z2.minus z4))).plus ((z3.minus z2).over (z3.minus z6))).plus ((z4.minus z3).over (z4.minus z8))).plus ((z5.minus z8).over (z5.minus z7))).plus ((z6.minus z4).over (z6.minus z5))).plus ((z7.minus z1).over (z7.minus z3))).plus ((z8.minus z6).over (z8.minus z1))).minus (lit 8))
private def txFactor : Bi := body [
    [],
    [0, 0, 0, 0, 0, 0, 0, -1, 2, -1],
    [0, 0, 0, 0, 0, 1, 2, 3, -18, 14, -2],
    [0, 0, 0, 0, -3, -13, 1, 12, 56, -70, 18, -1],
    [0, 0, 0, 3, 36, 34, -82, -29, -84, 182, -66, 6],
    [0, 0, -1, -35, -156, 104, 261, -109, 126, -317, 144, -17],
    [0, 0, 10, 167, 290, -716, -86, 357, -276, 447, -224, 31],
    [0, 1, -39, -448, -90, 1603, -979, -132, 379, -523, 269, -41],
    [0, -12, 82, 823, -712, -1860, 2416, -856, -120, 448, -250, 41],
    [0, 61, -147, -1191, 1984, 818, -2928, 1915, -442, -210, 171, -31],
    [0, -172, 356, 1253, -3156, 1273, 1742, -2021, 830, -48, -74, 17],
    [0, 295, -765, -527, 3065, -2869, 341, 974, -666, 149, 9, -6],
    [0, -316, 1034, -642, -1340, 2346, -1318, 109, 204, -86, 8, 1],
    [0, 207, -812, 1082, -300, -642, 723, -301, 34, 12, -3],
    [0, -76, 342, -612, 530, -182, -50, 69, -24, 3],
    [0, 12, -60, 127, -148, 103, -43, 10, -1]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem txReduce {s t x : L} (h : Realizes s t x txRaw) : Realizes s t x tx := by
  apply h.simplify txFactor
  all_goals
    apply checkBi _ (2^96) (2^5000)
    all_goals decide +kernel

private def tyRaw : Fr := ((((((((((z1.minus z2).over (z1.minus z4)).plus ((z2.minus z4).over (z2.minus z8))).plus ((z3.minus z6).over (z3.minus z5))).plus ((z4.minus z8).over (z4.minus z1))).plus ((z5.minus z7).over (z5.minus z3))).plus ((z6.minus z5).over (z6.minus z7))).plus ((z7.minus z3).over (z7.minus z6))).plus ((z8.minus z1).over (z8.minus z2))).minus (lit 7))
private def tyFactor : Bi := body [
    [],
    [],
    [],
    [0, 0, 0, 0, -1, 2, 0, -2, 1],
    [0, 0, 0, 2, 16, -48, 22, 31, -27, 3, 1],
    [0, 0, -1, -38, -87, 473, -417, -128, 283, -79, -10, 4],
    [0, 0, 20, 318, 8, -2477, 3439, -595, -1413, 776, -40, -42, 6],
    [0, 0, -183, -1512, 2308, 6973, -15889, 8400, 2693, -3689, 850, 96, -51, 4],
    [0, 0, 1010, 4307, -13633, -6405, 43595, -39333, 5645, 8469, -4123, 367, 125, -25, 1],
    [0, 1, -3738, -6508, 41956, -24936, -65751, 100548, -43931, -4420, 8925, -2214, 23, 49, -4],
    [0, -15, 9785, -263, -78315, 109251, 23583, -146219, 108935, -23119, -7287, 4223, -543, -22, 6],
    [0, 99, -18712, 25004, 85405, -207944, 107133, 97560, -140931, 60096, -5307, -3236, 880, -43, -4],
    [0, -378, 26820, -61907, -33605, 226911, -232497, 34703, 90089, -66219, 16833, -249, -565, 63, 1],
    [0, 923, -29621, 87856, -47959, -133764, 232193, -127540, -4515, 35328, -15096, 2150, 78, -33],
    [0, -1503, 25993, -85571, 96067, 13363, -125313, 112553, -35917, -4523, 6265, -1507, 85, 8],
    [0, 1649, -18441, 61288, -88132, 45536, 26501, -49904, 26943, -5024, -838, 472, -49, -1],
    [0, -1200, 10300, -33030, 52618, -42544, 10990, 9279, -9155, 3101, -313, -58, 12],
    [0, 552, -4144, 12846, -21442, 20651, -10877, 1896, 1099, -729, 157, -8, -1],
    [0, -144, 1024, -3136, 5404, -5723, 3789, -1491, 275, 16, -16, 2],
    [0, 16, -112, 344, -608, 681, -501, 242, -74, 13, -1]]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
private theorem tyReduce {s t x : L} (h : Realizes s t x tyRaw) : Realizes s t x ty := by
  apply h.simplify tyFactor
  all_goals
    apply checkBi _ (2^96) (2^5000)
    all_goals decide +kernel

private theorem condition {s t : L} (h : Realizes s t 0 (z9.minus z8)) :
    bval s t Bi.cond = 0 := by
  have e : bval s t (add (z9.minus z8).num (neg Bi.cond)) = 0 := by
    apply checkBi _ (2^40) (2^500)
    all_goals decide +kernel
  change bval s t (z9.minus z8).num + -(bval s t Bi.cond) = 0 at e
  rw [h.he, zero_mul, zero_add, neg_eq_zero] at e
  exact e

private theorem ellipticAux (x y d e : L) (hd : d ≠ 0) (he : e ≠ 0)
    (h : ((d*d)*d * (((y*e)*(y*e) + (y*e)*e) + 14*(e*e)) +
       (x*d * (d*d)) * (((y*e) + e)*e)) +
       ((x*d)*(x*d))*((d + -(x*d))*(e*e)) = 0) :
    (4 * (2*y+x+1))^2 = (4*x-11)*((4*x-11)^2+30*(4*x-11)+289) := by
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hd) (pow_ne_zero 2 he))
  rw [← sub_eq_zero]
  calc
    _ = 64 * (((d*d)*d * (((y*e)*(y*e) + (y*e)*e) + 14*(e*e)) +
       (x*d * (d*d)) * (((y*e) + e)*e)) +
       ((x*d)*(x*d))*((d + -(x*d))*(e*e))) := by ring
    _ = 0 := by rw [h, mul_zero]

set_option maxHeartbeats 2000000 in
private theorem elliptic {s t x y : L} (hx : Realizes s t x tx) (hy : Realizes s t y ty)
    (hc : bval s t Bi.cond = 0) :
    (4 * (2*y+x+1))^2 = (4*x-11)*((4*x-11)^2+30*(4*x-11)+289) := by
  have h := identity s t
  change bval s t lhs + -(bval s t Bi.cond * bval s t quo) = 0 at h
  rw [hc, zero_mul, neg_zero, add_zero] at h
  have ex : bval s t qx = x * bval s t dx := hx.he
  have ey : bval s t qy = y * bval s t dy := hy.he
  have e14 : bval s t (Bi.num 14) = 14 := by simp [bval]
  let V := bval s t
  change ((V dx*V dx)*V dx * ((V qy*V qy + V qy*V dy) + V (Bi.num 14)*(V dy*V dy)) +
       (V qx * (V dx*V dx)) * ((V qy + V dy)*V dy)) +
       (V qx*V qx)*((V dx + -(V qx))*(V dy*V dy)) = 0 at h
  unfold V at h
  rw [ex, ey, e14] at h
  exact ellipticAux x y (bval s t dx) (bval s t dy) hx.hn hy.hn h

def traceX (z : ℕ → L) :=
    (z 1 - z 5) / (z 1 - z 2) + (z 2 - z 7) / (z 2 - z 4) +
    (z 3 - z 2) / (z 3 - z 6) + (z 4 - z 3) / (z 4 - z 8) +
    (z 5 - z 8) / (z 5 - z 7) + (z 6 - z 4) / (z 6 - z 5) +
    (z 7 - z 1) / (z 7 - z 3) + (z 8 - z 6) / (z 8 - z 1)

def traceY (z : ℕ → L) :=
    (z 1 - z 2) / (z 1 - z 4) + (z 2 - z 4) / (z 2 - z 8) +
    (z 3 - z 6) / (z 3 - z 5) + (z 4 - z 8) / (z 4 - z 1) +
    (z 5 - z 7) / (z 5 - z 3) + (z 6 - z 5) / (z 6 - z 7) +
    (z 7 - z 3) / (z 7 - z 6) + (z 8 - z 1) / (z 8 - z 2)

def Acoord (z : ℕ → L) := 4 * (traceX z - 8) - 11
def Bcoord (z : ℕ → L) := 4 * (2 * (traceY z - 7) + (traceX z - 8) + 1)

structure Model (z : ℕ → L) : Prop where
  condition : bval (z 3) (z 4) Bi.cond = 0
  trace : bval (z 3) (z 4) qx = (traceX z - 8) * bval (z 3) (z 4) dx
  curve : Bcoord z ^ 2 = Acoord z * (Acoord z ^ 2 + 30 * Acoord z + 289)

private theorem step {z : ℕ → L} {C : L} {i : ℕ} {a b : Fr}
    (h : z (i-1) * z i^2 * z (i+1) = C*(1-z i))
    (hp : z (i-1) ≠ 0) (hi : z i ≠ 0)
    (hc : Realizes (z 3) (z 4) C cc)
    (ha : Realizes (z 3) (z 4) (z (i-1)) a)
    (hb : Realizes (z 3) (z 4) (z i) b) :
    Realizes (z 3) (z 4) (z (i+1)) ((cc.times (z2.minus b)).over (a.times (b.times b))) := by
  have e : Realizes (z 3) (z 4) 1 z2 := by simpa [z2] using Realizes.literal (z 3) (z 4) 1
  have hne := mul_ne_zero hp (mul_ne_zero hi hi)
  apply ((hc.times (e.minus hb)).divideBy (ha.times (hb.times hb)) hne).cast
  rw [div_eq_iff hne, mul_comm (z (i+1)), ← pow_two, h]

set_option maxHeartbeats 5000000 in
theorem trace_model (z : ℕ → L) (C : L) (h1 : z 1 = 0) (h2 : z 2 = 1) (h9 : z 9 = z 8)
    (hd : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ 8 → z i ≠ z j)
    (hr : ∀ i : ℕ, 3 ≤ i → i ≤ 8 → z (i-1) * z i^2 * z (i+1) = C*(1-z i)) :
    Model z := by
  have nz (i : ℕ) (l : 1 < i) (u : i ≤ 8) : z i ≠ 0 := by
    rw [← h1]
    exact (hd 1 i le_rfl l u).symm
  have hz1 : Realizes (z 3) (z 4) (z 1) z1 := by
    rw [h1]
    simpa [z1] using Realizes.literal (z 3) (z 4) 0
  have hu : Realizes (z 3) (z 4) 1 z2 := by simpa [z2] using Realizes.literal (z 3) (z 4) 1
  have hz2 := hu.cast h2.symm
  have hz3 : Realizes (z 3) (z 4) (z 3) z3 := by constructor <;> simp [z3, bval]
  have hz4 : Realizes (z 3) (z 4) (z 4) z4 := by constructor <;> simp [z4, bval]
  have hn3 : 1 - z 3 ≠ 0 := by
    rw [← h2]
    exact sub_ne_zero.mpr (hd 2 3 (by decide) (by decide) (by decide))
  have ec : z 3 * z 3 * z 4 / (1 - z 3) = C := by
    rw [div_eq_iff hn3]
    have h := hr 3 (by decide) (by decide)
    change z 2 * z 3 ^ 2 * z 4 = _ at h
    rw [h2, one_mul, pow_two] at h
    exact h
  have hc := ccReduce ((((hz3.times hz3).times hz4).divideBy (hu.minus hz3) hn3).cast ec)
  have hz5 : Realizes (z 3) (z 4) (z 5) z5 := z5Reduce (step (hr 4 (by decide) (by decide))
    (nz 3 (by decide) (by decide)) (nz 4 (by decide) (by decide)) hc hz3 hz4)
  have hz6 : Realizes (z 3) (z 4) (z 6) z6 := z6Reduce (step (hr 5 (by decide) (by decide))
    (nz 4 (by decide) (by decide)) (nz 5 (by decide) (by decide)) hc hz4 hz5)
  have hz7 : Realizes (z 3) (z 4) (z 7) z7 := z7Reduce (step (hr 6 (by decide) (by decide))
    (nz 5 (by decide) (by decide)) (nz 6 (by decide) (by decide)) hc hz5 hz6)
  have hz8 : Realizes (z 3) (z 4) (z 8) z8 := z8Reduce (step (hr 7 (by decide) (by decide))
    (nz 6 (by decide) (by decide)) (nz 7 (by decide) (by decide)) hc hz6 hz7)
  have hz9 : Realizes (z 3) (z 4) (z 9) z9 := z9Reduce (step (hr 8 (by decide) (by decide))
    (nz 7 (by decide) (by decide)) (nz 8 (by decide) (by decide)) hc hz7 hz8)
  have hf := condition ((hz9.minus hz8).cast (sub_eq_zero.mpr h9))
  have x1 := (hz1.minus hz5).divideBy (hz1.minus hz2)
    (sub_ne_zero.mpr (hd 1 2 (by decide) (by decide) (by decide)))
  have x2 := (hz2.minus hz7).divideBy (hz2.minus hz4)
    (sub_ne_zero.mpr (hd 2 4 (by decide) (by decide) (by decide)))
  have x3 := (hz3.minus hz2).divideBy (hz3.minus hz6)
    (sub_ne_zero.mpr (hd 3 6 (by decide) (by decide) (by decide)))
  have x4 := (hz4.minus hz3).divideBy (hz4.minus hz8)
    (sub_ne_zero.mpr (hd 4 8 (by decide) (by decide) (by decide)))
  have x5 := (hz5.minus hz8).divideBy (hz5.minus hz7)
    (sub_ne_zero.mpr (hd 5 7 (by decide) (by decide) (by decide)))
  have x6 := (hz6.minus hz4).divideBy (hz6.minus hz5)
    (sub_ne_zero.mpr (hd 5 6 (by decide) (by decide) (by decide)).symm)
  have x7 := (hz7.minus hz1).divideBy (hz7.minus hz3)
    (sub_ne_zero.mpr (hd 3 7 (by decide) (by decide) (by decide)).symm)
  have x8 := (hz8.minus hz6).divideBy (hz8.minus hz1)
    (sub_ne_zero.mpr (hd 1 8 (by decide) (by decide) (by decide)).symm)
  have kx : Realizes (z 3) (z 4) 8 (lit 8) := by simpa using Realizes.literal (z 3) (z 4) 8
  have hx := txReduce ((((((((x1.plus x2).plus x3).plus x4).plus x5).plus x6).plus x7).plus x8).minus kx)
  have y1 := (hz1.minus hz2).divideBy (hz1.minus hz4)
    (sub_ne_zero.mpr (hd 1 4 (by decide) (by decide) (by decide)))
  have y2 := (hz2.minus hz4).divideBy (hz2.minus hz8)
    (sub_ne_zero.mpr (hd 2 8 (by decide) (by decide) (by decide)))
  have y3 := (hz3.minus hz6).divideBy (hz3.minus hz5)
    (sub_ne_zero.mpr (hd 3 5 (by decide) (by decide) (by decide)))
  have y4 := (hz4.minus hz8).divideBy (hz4.minus hz1)
    (sub_ne_zero.mpr (hd 1 4 (by decide) (by decide) (by decide)).symm)
  have y5 := (hz5.minus hz7).divideBy (hz5.minus hz3)
    (sub_ne_zero.mpr (hd 3 5 (by decide) (by decide) (by decide)).symm)
  have y6 := (hz6.minus hz5).divideBy (hz6.minus hz7)
    (sub_ne_zero.mpr (hd 6 7 (by decide) (by decide) (by decide)))
  have y7 := (hz7.minus hz3).divideBy (hz7.minus hz6)
    (sub_ne_zero.mpr (hd 6 7 (by decide) (by decide) (by decide)).symm)
  have y8 := (hz8.minus hz1).divideBy (hz8.minus hz2)
    (sub_ne_zero.mpr (hd 2 8 (by decide) (by decide) (by decide)).symm)
  have ky : Realizes (z 3) (z 4) 7 (lit 7) := by simpa using Realizes.literal (z 3) (z 4) 7
  have hy := tyReduce ((((((((y1.plus y2).plus y3).plus y4).plus y5).plus y6).plus y7).plus y8).minus ky)
  exact ⟨hf, hx.he, elliptic hx hy hf⟩

end X017
end

end X017Trace

section X017Descent

/-!
Descent of the two traces for a stable cyclic subgroup of order 17.
The normalized recurrence is OrbitStep from CGandGameEngineLearner/goldbach-proofs
c5da554a9fe50e81035c99b22e0c75c63a87eb54, MazurElevenModel. The fixed-field
argument follows the analogous order-eleven computation in this run.
-/

open scoped Classical
open WeierstrassCurve Affine Affine.Point OrbitStep
noncomputable section
namespace X017

abbrev Gal := L ≃ₐ[ℚ] L
abbrev Geom (E : WeierstrassCurve ℚ) := (E.toAffine.baseChange L).Point

section Orbit
variable {W : Affine L} {P : W.Point}

private lemma distinct (ho : addOrderOf P = 17) (i j : ℕ)
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 8) : orbit P i ≠ orbit P j := by
  have h1 : i • P ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  have h2 : j • P ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega) (by omega)
  intro e
  unfold orbit at e
  rw [div_left_inj₀ (away ho 2 le_rfl (by decide))] at e
  unfold gap at e
  rw [sub_left_inj] at e
  have same : (i • P).xRep = (j • P).xRep := by
    ext k
    fin_cases k
    · exact e
    exact (affine _ h1).trans (affine _ h2).symm
  rcases xRep_eq_xRep_iff.mp same with h|h
  · have bad : i = j := nsmul_injOn_Iio_addOrderOf (x := P)
      (show i < addOrderOf P by omega) (show j < addOrderOf P by omega) h
    omega
  apply nsmul_ne_zero_of_lt_addOrderOf (x := P) (n := i+j) (by omega) (by omega)
  rw [add_smul, h, neg_add_cancel]

theorem orbit_model (ho : addOrderOf P = 17) : Model (orbit P) := by
  have h := chain ho (by decide)
  refine trace_model (orbit P) (den (x P) W / gap P 2 ^ 3) ?_ h.start
    (h.flip 9 8 (by decide)) (distinct ho) ?_
  · simp [orbit, gap, ab]
  · intro i hi hj
    rw [mul_comm _ (orbit P (i+1)), ← mul_assoc, h.step i (by omega) (by omega)]

private lemma ratios (ho : addOrderOf P = 17) (i j k : ℕ) :
    (orbit P i - orbit P j) / (orbit P i - orbit P k) =
    (ab P i - ab P j) / (ab P i - ab P k) := by
  have hd := away ho 2 le_rfl (by decide)
  unfold orbit
  rw [← sub_div, ← sub_div, div_div_div_cancel_right₀ hd]
  simp only [gap, sub_sub_sub_cancel_right]

private lemma normalize (ho : addOrderOf P = 17) :
    traceX (orbit P) = traceX (ab P) ∧ traceY (orbit P) = traceY (ab P) := by
  constructor <;> simp only [traceX, traceY, ratios ho]

/-- Multiplication by 3 cycles the eight abscissas modulo sign. -/
private lemma triple (ho : addOrderOf P = 17) :
    traceX (ab (3 • P)) = traceX (ab P) ∧ traceY (ab (3 • P)) = traceY (ab P) := by
  have same (i j : ℕ) (h : i*3 % 17 = j ∨ i*3 % 17 + j = 17) :
      ab (3 • P) i = ab P j := by
    have hm : (i*3 % 17) • P = (i*3) • P := by rw [← ho, mod_addOrderOf_nsmul]
    unfold ab
    rw [← mul_nsmul, Nat.mul_comm 3 i, ← hm]
    rcases h with h|h
    · rw [h]
    · have e : (i*3 % 17) • P = -(j • P) := by
        rw [eq_neg_iff_add_eq_zero, ← add_smul, h, ← ho, addOrderOf_nsmul_eq_zero]
      rw [e]
      simp only [x, xRep_neg]
  simp only [traceX, traceY, same 1 3 (by decide), same 2 6 (by decide),
    same 3 8 (by decide), same 4 5 (by decide), same 5 2 (by decide),
    same 6 1 (by decide), same 7 4 (by decide), same 8 7 (by decide)]
  constructor <;> ac_rfl

private lemma powers (ho : addOrderOf P = 17) (i : ℕ) :
    addOrderOf ((3^i : ℕ) • P) = 17 ∧
    traceX (ab ((3^i : ℕ) • P)) = traceX (ab P) ∧
    traceY (ab ((3^i : ℕ) • P)) = traceY (ab P) := by
  induction i with
  | zero => simp [ho]
  | succ i ih =>
    rw [pow_succ', mul_smul]
    have h := triple ih.1
    refine ⟨?_, h.1.trans ih.2.1, h.2.trans ih.2.2⟩
    rw [addOrderOf_nsmul' ((3^i : ℕ) • P) (by norm_num), ih.1]
    norm_num

end Orbit

section Descent
variable {E : WeierstrassCurve ℚ}

private def act (E : WeierstrassCurve ℚ) (σ : Gal) : Geom E →+ Geom E :=
  Point.map (W' := E.toAffine) σ.toAlgHom

private lemma map_x (σ : Gal) (P : Geom E) : σ (x P) = x (act E σ P) := by
  cases P with
  | zero => exact map_one σ
  | some => rfl

private lemma map_ab (σ : Gal) (P : Geom E) (n : ℕ) : σ (ab P n) = ab (act E σ P) n := by
  simp only [ab, map_x, map_nsmul]

private lemma units_seventeen : ∀ k : Fin 17, k.val ≠ 0 →
    ∃ i : Fin 16, 3^i.val % 17 = k.val := by decide

private lemma fixed_traces {P : Geom E} (ho : addOrderOf P = 17)
    (σ : Gal) (hσ : ∃ n : ℕ, act E σ P = n • P) :
    σ (traceX (orbit P)) = traceX (orbit P) ∧ σ (traceY (orbit P)) = traceY (orbit P) := by
  obtain ⟨n, hn⟩ := hσ
  have hmod (j : ℕ) : (j % 17) • P = j • P := by
    rw [← ho, mod_addOrderOf_nsmul]
  let k : Fin 17 := ⟨n % 17, Nat.mod_lt _ (by decide)⟩
  have he : act E σ P = k.val • P := hn.trans (hmod n).symm
  have hk : k.val ≠ 0 := by
    intro h
    have hzero : act E σ P = 0 :=
      he.trans ((congrArg (fun j : ℕ => j • P) h).trans (zero_nsmul P))
    have h0 : P = 0 := Point.map_injective (W' := E.toAffine) σ.toAlgHom
      (hzero.trans (map_zero (act E σ)).symm)
    rw [h0, addOrderOf_zero] at ho
    norm_num at ho
  obtain ⟨i, hi⟩ := units_seventeen k hk
  rw [← hi, hmod] at he
  rw [(normalize ho).1, (normalize ho).2]
  have h := (powers ho i.val).2
  simpa only [traceX, traceY, map_add, map_div₀, map_sub, map_ab, he] using h

private lemma fixed_scalar {t : L} (h : ∀ σ : Gal, σ t = t) :
    ∃ a : ℚ, algebraMap ℚ L a = t := by
  apply IntermediateField.mem_bot.mp
  rw [← InfiniteGalois.fixedField_bot]
  exact fun σ => h σ

/-- The rational affine locus, including the ordinate. -/
theorem rational_locus (a b : ℚ) (h : b^2 = a * (a^2 + 30*a + 289)) :
    (a = 0 ∧ b = 0) ∨ (a = 17 ∧ (b = 136 ∨ b = -136)) := by
  rcases Level17.classify a b h with ha|ha
  · subst a
    left
    exact ⟨rfl, by simpa using h⟩
  · subst a
    have hb : b^2 = (136 : ℚ)^2 := by rw [h]; norm_num
    exact .inr ⟨rfl, sq_eq_sq_iff_eq_or_eq_neg.mp hb⟩

theorem rational_A (E : WeierstrassCurve ℚ) (P : Geom E) (ho : addOrderOf P = 17)
    (hs : ∀ σ : Gal, ∃ k : ℕ, Point.map (W' := E.toAffine) σ.toAlgHom P = k • P)
    (hm : Model (orbit P)) : Acoord (orbit P) = 0 ∨ Acoord (orbit P) = 17 := by
  have h (σ : Gal) := fixed_traces (E := E) (P := P) ho σ (hs σ)
  have hA (σ : Gal) : σ (Acoord (orbit P)) = Acoord (orbit P) := by
    simp only [Acoord, map_sub, map_mul, map_ofNat, (h σ).1]
  have hB (σ : Gal) : σ (Bcoord (orbit P)) = Bcoord (orbit P) := by
    simp only [Bcoord, map_add, map_sub, map_mul, map_ofNat, map_one, (h σ).1, (h σ).2]
  obtain ⟨a, ha⟩ := fixed_scalar hA
  obtain ⟨b, hb⟩ := fixed_scalar hB
  have he : b^2 = a * (a^2 + 30*a + 289) := by
    apply (algebraMap ℚ L).injective
    simp only [map_pow, map_mul, map_add, map_ofNat, ha, hb, hm.curve]
  rw [← ha]
  rcases rational_locus a b he with ⟨e, _⟩|⟨e, _⟩
  · left
    rw [e, (algebraMap ℚ L).map_zero]
  · right
    rw [e, map_ofNat]

end Descent
end X017
end

end X017Descent
