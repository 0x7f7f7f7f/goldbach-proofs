import Conjectures.Collatz.IntegerRotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.SplitIfs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.SimpRw
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum

/-!
# Failure of single-tag detection for primitive words

Use complementary two-bit blocks with an antiperiodic sign. The signed
polynomials S and B encode the initial numerator and the total, respectively.
A table with coprime row and column periods gives a pair of orthogonal
sequences at every cyclic shift. Completing its zero entries and adding
a rectangular sign of a third period makes the word primitive. A geometric
sum then kills the three remaining correlations modulo the required divisor.
The parameter d is specified by an exact identity, so no large word is built
during verification.

The rotation identities are imported from Conjectures.Collatz.IntegerRotation.
-/

/- Complementary blocks and the denominator criterion -/

namespace Mirror
open Finset Rot26

def C (n : ℕ) (s : Finset ℕ) (t : ℕ) :=
  ∑ i ∈ range n, if (i+t) % n ∈ s then F n s i else 0

end Mirror

namespace Anti
open Finset

/-- Homogeneous evaluation with the zeroth sign at the left end. -/
def poly (a b : ℤ) (z : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => a * poly a b z i + b^i * z i

theorem poly_succ (a b : ℤ) (z : ℕ → ℤ) (i : ℕ) :
    poly a b z (i+1) = a * poly a b z i + b^i * z i := by rw [poly]

theorem poly_step {u z : ℕ → ℤ} {a b c : ℤ}
    (e : ∀ i, b * u (i+1) = a*u i - c*z i) (i : ℕ) :
    b^i * u i = a^i * u 0 - c * poly a b z i := by
  induction i with
  | zero => simp [poly]
  | succ i ih =>
    rw [pow_succ b, mul_assoc, e, mul_sub, mul_left_comm _ a, ih, poly, pow_succ a]
    ring

theorem poly_block (a b : ℤ) (z : ℕ → ℤ) (j k : ℕ) :
    poly a b z (j+k) = a^k * poly a b z j + b^j * poly a b (fun i => z (j+i)) k := by
  induction k with
  | zero => simp [poly]
  | succ k ih =>
    rw [← Nat.add_assoc, poly, ih, poly_succ a b (fun i => z (j+i)) k, pow_succ, pow_add]
    ring

theorem poly_congr {a b : ℤ} {z w : ℕ → ℤ} {k : ℕ}
    (e : ∀ i < k, z i = w i) :
    poly a b z k = poly a b w k := by
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [poly,poly_succ a b w i, ih (fun j hj => e j (by omega)),e i (by omega)]

theorem poly_neg (a b : ℤ) (z : ℕ → ℤ) (k : ℕ) :
    poly a b (fun i => -z i) k = -poly a b z k := by
  induction k with
  | zero => simp [poly]
  | succ i ih =>
    rw [poly,poly_succ a b z i,ih]
    ring

theorem poly_scale {R : Type*} [CommRing R] (w : ℕ → R) (z : ℕ → ℤ)
    (e : ∀ j, 4 * w (j+1) = 3 * w j) (k : ℕ) :
    (4:R)^k * (∑ i ∈ range k, w i * (z i : R)) =
      4 * (poly 4 3 z k : R) * w 0 := by
  have ep (j : ℕ) : 4^j * w j = 3^j * w 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, mul_assoc, e, mul_left_comm _ (3:R),ih]
      ring
  induction k with
  | zero => simp [poly]
  | succ i ih =>
    rw [sum_range_succ, mul_add, pow_succ', mul_assoc, ih, mul_assoc (4:R) (4^i), ← mul_assoc (4^i), ep, poly]
    simp only [Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    ring

end Anti

/- Binary words built from the two blocks 10 and 01, with opposite blocks
   after a half-period.  This computation works in arbitrary commutative rings. -/
namespace Anti
open Finset

variable {R : Type*} [CommRing R] {h : ℕ}

theorem byPairs (f : ℕ → R) (k : ℕ) :
    ∑ j ∈ range (2*k), f j = ∑ i ∈ range k, (f (2*i) + f (2*i+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ f, sum_range_succ, ih, add_assoc]

theorem byQuads (f : ℕ → R) (k : ℕ) :
    ∑ j ∈ range (4*k), f j =
      ∑ i ∈ range k, ((f (2*i) + f (2*i+1)) + (f (2*(i+k)) + f (2*(i+k)+1))) := by
  rw [show 4*k=2*(k+k) by omega, byPairs, sum_range_add, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [Nat.add_comm k i]

def P (h : ℕ) (f s : ℕ → R) (t : ℕ) :=
  ∑ j ∈ range h, f (2*j) * (2*s (2*(j+t)) - 1)

structure Pair (h : ℕ) (f s : ℕ → R) : Prop where
  comp : ∀ i, s (2*i+1) = 1-s (2*i)
  flip : ∀ i, s (2*(i+h)) = 1-s (2*i)
  shift : ∀ i, f (2*(i+h)) = -f (2*i)
  odd : ∀ i, 2*f (2*i+1) = (1+2*s (2*i)) * f (2*i)
  next : ∀ i, 4*f (2*(i+1)) = 3*f (2*i)

namespace Pair
variable {f s : ℕ → R} (w : Pair h f s)
include w

theorem slide (t : ℕ) : 4 * P h f s t = 3 * P h f s (t+1) := by
  let g (j : ℕ) := f (2*j) * (2*s (2*(j+t)) - 1)
  have e : g h = g 0 := by
    dsimp only [g]
    rw [show 2*h = 2*(0+h) by omega, w.shift, Nat.add_comm h t, w.flip, Nat.zero_add]
    ring
  have e' : (∑ j ∈ range h, g j) = ∑ j ∈ range h, g (j+1) := by
    have r := (sum_range_succ g h).symm.trans (sum_range_succ' g h)
    rw [e] at r
    exact add_right_cancel r
  change 4 * (∑ j ∈ range h, g j) = _
  rw [e', P, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [g]
  rw [← mul_assoc, w.next, show i+1+t=i+(t+1) by omega, mul_assoc]

theorem total : 2 * (∑ i ∈ range (4*h), f i) = 2 * P h f s 0 := by
  rw [byQuads, P, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_add, mul_add, mul_add (2 : R) (f (2*(i+h))), w.odd, w.odd, w.flip, w.shift,
    Nat.add_zero]
  ring_nf

theorem evenRead (t : ℕ) :
    2 * (∑ i ∈ range (4*h), f i*s (i+2*t)) = P h f s 0 := by
  rw [byQuads, P, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show 2*i+2*t=2*(i+t) by omega, show 2*i+1+2*t=2*(i+t)+1 by omega,
    show 2*(i+h)+2*t=2*(i+t+h) by omega, show 2*(i+h)+1+2*t=2*(i+t+h)+1 by omega,
    w.comp, w.comp, w.flip, Nat.add_zero]
  simp only [mul_add (2 : R), ← mul_assoc (2 : R) (f _),w.odd,w.shift,w.flip]
  ring_nf

theorem oddRead (t : ℕ) :
    2 * (∑ i ∈ range (4*h), f i*s (i+(2*t+1))) =
      P h f s 0 + 2 * (P h f s (t+1) - P h f s t) := by
  simp only [P]
  rw [byQuads, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [show 2*i+(2*t+1)=2*(i+t)+1 by omega, show 2*i+1+(2*t+1)=2*(i+(t+1)) by omega,
    show 2*(i+h)+(2*t+1)=2*(i+t+h)+1 by omega,
    show 2*(i+h)+1+(2*t+1)=2*(i+(t+1)+h) by omega,
    w.comp, w.comp, w.flip, w.flip, Nat.add_zero]
  simp only [mul_add (2 : R), ← mul_assoc (2 : R) (f _),w.odd,w.shift,w.flip]
  ring_nf

theorem allRead (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (hz : P h f s 0 = 0)
    (u : ℕ) : (∑ i ∈ range (4*h), f i*s (i+u)) = 0 := by
  have z (t : ℕ) : P h f s t = 0 := by
    induction t with
    | zero => exact hz
    | succ t ih =>
      apply h3.mul_left_cancel
      rw [← w.slide, ih, mul_zero, mul_zero]
  apply h2.mul_left_cancel
  rcases Nat.mod_two_eq_zero_or_one u with e|e
  · rw [show u = 2*(u/2) by omega, w.evenRead, hz, mul_zero]
  · rw [show u = 2*(u/2)+1 by omega, w.oddRead, z, z, z]
    ring

end Pair
end Anti

namespace Anti
open Finset Rot26
variable {h : ℕ} (a : ℕ → Bool)

def flag (h : ℕ) (a : ℕ → Bool) (j : ℕ) : Bool :=
  let k := j % (2*h)
  if k < h then a k else !(a (k-h))

def bit (h : ℕ) (a : ℕ → Bool) (i : ℕ) : Bool :=
  if i % 2=0 then flag h a (i/2) else !(flag h a (i/2))

def word (h : ℕ) (a : ℕ → Bool) : Finset ℕ :=
  (range (4*h)).filter (fun i => bit h a i)

theorem sub : word h a ⊆ range (4*h) := filter_subset _ _

theorem first (i : ℕ) (hi : i < h) : flag h a i = a i := by
  simp [flag,Nat.mod_eq_of_lt (by omega : i<2*h),hi]

theorem flip (hh : 0<h) (i : ℕ) : flag h a (i+h) = !(flag h a i) := by
  have hi := Nat.mod_lt i (by omega : 0<2*h)
  have e : (i+h) % (2*h) = (i % (2*h)+h) % (2*h) := (Nat.mod_add_mod _ _ _).symm
  unfold flag
  rw [e]
  by_cases h' : i % (2*h)<h
  · rw [Nat.mod_eq_of_lt (by omega : i % (2*h)+h<2*h)]
    simp [h']
  · rw [Nat.mod_eq_sub_mod (by omega : 2*h ≤ i % (2*h)+h),
      Nat.mod_eq_of_lt (by omega : i % (2*h)+h-2*h<2*h)]
    simp [h',show i % (2*h)+h-2*h = i % (2*h)-h by omega,show i % (2*h)-h<h by omega]

theorem bitEven (i : ℕ) : bit h a (2*i) = flag h a i := by
  rw [bit,ite_eq_left (show 2*i % 2=0 by omega), show 2*i/2=i by omega]

theorem bitOdd (i : ℕ) : bit h a (2*i+1) = !(flag h a i) := by
  rw [bit,ite_eq_right (show (2*i+1) % 2 ≠ 0 by omega),show (2*i+1)/2=i by omega]

theorem period (i : ℕ) : bit h a (i+4*h) = bit h a i := by
  simp only [bit,show (i+4*h) % 2=i % 2 by omega,show (i+4*h)/2=i/2+2*h by omega]
  simp [flag]

theorem atMod (hh : 0<h) (i : ℕ) : i % (4*h) ∈ word h a ↔ bit h a i := by
  have p (x k : ℕ) : bit h a (x + 4*h*k) = bit h a x := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc,period,ih]
  have r := p (i % (4*h)) (i/(4*h))
  rw [Nat.mod_add_div] at r
  rw [word,mem_filter,and_iff_right (mem_range.mpr (Nat.mod_lt _ (by omega)))]
  rw [r]

theorem mass : (word h a).card = 2*h := by
  have cnt (k : ℕ) : ((range (2*k)).filter (fun i => bit h a i)).card = k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ : 2*k ∉ (range (2*k)).filter (fun i => bit h a i) := by simp
      have h₂ : 2*k+1 ∉ (range (2*k)).filter (fun i => bit h a i) := by simp
      rw [Nat.mul_succ,range_add_one,range_add_one,filter_insert,filter_insert,bitOdd,bitEven]
      cases e : flag h a k <;> simp [card_insert_of_notMem,h₁,h₂,ih]
  rw [word, show 4*h=2*(2*h) by omega]
  exact cnt _

def N (h : ℕ) := 4^h + 3^h
def T (h : ℕ) := 4^h - 3^h

theorem good (hh : 0<h) : 3^(word h a).card < 2^(4*h) := by
  rw [mass, show 4*h=2*(2*h) by omega,pow_mul 2]
  exact Nat.pow_lt_pow_left (by decide : 3<2^2) (by omega)

theorem delta : D (4*h) (word h a) = T h * N h := by
  unfold D T N
  rw [mass, show 4*h=2*(2*h) by omega, pow_mul, show (2:ℕ)^2=4 by rfl, Nat.sub_mul, Nat.mul_add,
      Nat.mul_add, Nat.mul_comm (3^h) (4^h), Nat.add_comm (4^h*3^h) (3^h*3^h),
      Nat.add_sub_add_right, ← pow_two, ← pow_two, ← pow_mul, ← pow_mul, Nat.mul_comm h 2]

variable {R : Type*} [CommRing R]

def valB (R : Type*) [CommRing R] (b : Bool) : R := if b then 1 else 0

theorem valNeg (b : Bool) : valB R (!b) = 1 - valB R b := by
  cases b <;> simp [valB]

abbrev num (h : ℕ) (a : ℕ → Bool) := F (4*h) (word h a)
abbrev offset (h : ℕ) (a : ℕ → Bool) := D (4*h) (word h a)

theorem stepInt (hh : 0<h) (j : ℕ) :
    2 * (num h a (j+1) : ℤ) = (1+2*valB ℤ (bit h a j)) * num h a j +
      (offset h a : ℤ) * valB ℤ (bit h a j) := by
  have w := congrArg (fun x : ℕ => (x : ℤ)) (shift (by omega : 0<4*h) (sub a) (good a hh) j)
  simp only [atMod a hh] at w
  unfold num offset
  by_cases e : bit h a j = true
  · rw [ite_eq_left e] at w
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add] at w
    rw [valB,ite_eq_left e,w]
    ring
  · rw [ite_eq_right e] at w
    simp only [Nat.cast_mul,Nat.cast_ofNat] at w
    rw [valB,ite_eq_right e,w]
    ring

end Anti

namespace Anti
open Rot26
variable {h : ℕ} (a : ℕ → Bool)

def signs (h : ℕ) (a : ℕ → Bool) (i : ℕ) : ℤ := 2 * valB ℤ (flag h a i) - 1
def S (h : ℕ) (a : ℕ → Bool) : ℤ := poly 3 4 (signs h a) h
def B (h : ℕ) (a : ℕ → Bool) : ℤ := poly 4 3 (signs h a) h
def centered (h : ℕ) (a : ℕ → Bool) (i : ℕ) : ℤ :=
  2 * (num h a (2*i) : ℤ) - 3 * (offset h a : ℤ)

theorem signs_flip (hh : 0<h) (i : ℕ) :
    signs h a (i+h) = -signs h a i := by
  rw [signs, signs, flip a hh, valNeg]
  ring

theorem stepPair (hh : 0 < h) (i : ℕ) :
    4 * centered h a (i+1) = 3 * centered h a i - (offset h a : ℤ) * signs h a i := by
  have ev := stepInt a hh (2*i)
  have od := stepInt a hh (2*i+1)
  rw [bitEven] at ev
  rw [bitOdd, valNeg, show 2*i+1+1=2*(i+1) by omega] at od
  unfold centered signs
  cases e : flag h a i <;> simp only [e,valB,Bool.false_eq_true,ite_false,ite_true] at ev od ⊢
  · linear_combination 6 * ev + 4 * od
  · linear_combination 2 * ev + 4 * od

theorem poly_full (hh : 0 < h) :
    poly 3 4 (signs h a) (h+h) = -(T h : ℤ) * S h a := by
  have e : (fun i => signs h a (h+i)) = fun i => -signs h a i := by
    funext i
    rw [Nat.add_comm,signs_flip a hh]
  rw [poly_block, e, poly_neg,T,Nat.cast_sub (Nat.pow_le_pow_left (by decide) _),S]
  simp only [Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem z0 (hh : 0 < h) :
    centered h a 0 = (T h : ℤ) * S h a := by
  have z := poly_step (stepPair a hh) (h+h)
  have he : centered h a (h+h) = centered h a 0 := by
    unfold centered num
    rw [show 2*(h+h) = 2*0 + 4*h by omega,perF]
  have hd : (offset h a : ℤ) = 4^(h+h) - 3^(h+h) := by
    unfold offset D
    rw [Nat.cast_sub (good a hh).le,mass,show 4*h=2*(h+h) by omega, pow_mul,
        show (2:ℕ)^2 = 4 by rfl,show 2*h=h+h by omega]
    simp
  have hpos : (0:ℤ) < (offset h a : ℤ) := by
    exact_mod_cast (show 0 < offset h a from Nat.sub_pos_of_lt (good a hh))
  rw [he, poly_full a hh] at z
  apply mul_left_cancel₀ (ne_of_gt hpos)
  rw [hd] at z ⊢
  linear_combination z

theorem base (hh : 0 < h) :
    2 * (num h a 0 : ℤ) = (T h : ℤ) * (3 * (N h : ℤ) + S h a) := by
  have e := z0 a hh
  unfold centered offset at e
  rw [delta, Nat.cast_mul, Nat.mul_zero] at e
  linear_combination e

end Anti

namespace Anti
open Finset
variable {h : ℕ} {R : Type*} [CommRing R] {a : ℕ → Bool}
    (hh : 0 < h) (hd : (offset h a : R) = 0) (h2 : IsUnit (2:R)) (b : R)

def sigR (h : ℕ) (a : ℕ → Bool) (i : ℕ) : R := valB R (bit h a i)
def vec (h : ℕ) (a : ℕ → Bool) (b : R) (i : ℕ) : R := b * num h a i

lemma sign_cast (b' : Bool) : (valB ℤ b' : R) = valB R b' := by
  cases b' <;> simp [valB]

lemma mul4 (h2' : IsUnit (2:R)) : IsUnit (4:R) := by
  rw [show (4:R)=2*2 by norm_num]
  exact h2'.mul h2'

include hh hd in
lemma vecStep (i : ℕ) :
    2 * vec h a b (i+1) = (1+2*sigR h a i)*vec h a b i := by
  have t := congrArg (Int.cast (R:=R)) (stepInt a hh i)
  simp only [Int.cast_mul,Int.cast_add,Int.cast_one,Int.cast_ofNat,Int.cast_natCast,
    sign_cast,hd,zero_mul,add_zero] at t
  rw [vec, vec, mul_left_comm, t, mul_left_comm b]
  rfl

include hh hd in
lemma doubleStep (i : ℕ) : 4 * vec h a b (2*(i+1)) = 3 * vec h a b (2*i) := by
  have e := vecStep hh hd b (2*i)
  have o := vecStep hh hd b (2*i+1)
  rw [sigR,bitEven] at e
  rw [sigR,bitOdd, valNeg, show 2*i+1+1=2*(i+1) by omega] at o
  cases t : flag h a i <;> simp only [t,valB,Bool.false_eq_true,ite_false,ite_true] at e o
  · linear_combination 3 * e + 2 * o
  · linear_combination e + 2 * o

include hh hd in
lemma across (i k : ℕ) :
    (4:R)^k * vec h a b (2*(i+k)) = 3^k * vec h a b (2*i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ, mul_assoc, doubleStep hh hd, mul_left_comm, ih, pow_succ']
    ring

include hh hd h2 in
lemma annihilate (i : ℕ) : (N h:R) * vec h a b (2*i) = 0 := by
  have eq := congrArg (Int.cast (R:=R)) (base a hh)
  simp only [Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_natCast] at eq
  have z : (T h:R)*(N h:R)=0 := by rw [← Nat.cast_mul, ← delta a]; exact hd
  induction i with
  | zero =>
    apply h2.mul_left_cancel
    rw [Nat.mul_zero,vec,mul_left_comm (2:R),mul_left_comm (2:R),eq,mul_zero]
    linear_combination (b * (3 * (N h:R) + (S h a : R))) * z
  | succ i ih =>
    apply (mul4 h2).mul_left_cancel
    rw [mul_left_comm,doubleStep hh hd,mul_left_comm,ih,mul_zero,mul_zero]

include hh hd h2 in
lemma buildPair : Pair h (vec h a b) (sigR h a) where
  comp i := by rw [sigR,sigR,bitOdd,bitEven,valNeg]
  flip i := by rw [sigR,sigR,bitEven,bitEven,flip a hh,valNeg]
  shift i := by
    apply ((mul4 h2).pow h).mul_left_cancel
    rw [across hh hd, mul_neg]
    have q := annihilate hh hd h2 b i
    simp only [N,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,add_mul] at q
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans q)
  odd i := vecStep hh hd b (2*i)
  next := doubleStep hh hd b

include hh hd h2 in
lemma pairSum :
    (∑ i ∈ range (4*h), vec h a b i) = P h (vec h a b) (sigR h a) 0 :=
  h2.mul_left_cancel (buildPair hh hd h2 b).total

include hh hd h2 in
lemma bSum :
    (∑ i ∈ range (4*h), vec h a b i) = 0 ↔
      (B h a:R) * (b * (num h a 0:R)) = 0 := by
  have q := poly_scale (fun i => vec h a b (2*i)) (signs h a) (doubleStep hh hd b) h
  have e : P h (vec h a b) (sigR h a) 0 =
      ∑ i ∈ range h, vec h a b (2*i) * (signs h a i : R) := by
    simp only [P,signs,Int.cast_sub,Int.cast_mul,Int.cast_one,Int.cast_ofNat,
      Nat.add_zero,sign_cast,sigR,bitEven]
  change 4^h * _ = 4 * (B h a:R) * (b * (num h a 0:R)) at q
  rw [pairSum hh hd h2,e]
  rw [mul_assoc] at q
  constructor
  · intro r
    apply (mul4 h2).mul_left_cancel
    rw [← q,r,mul_zero,mul_zero]
  · intro r
    apply ((mul4 h2).pow h).mul_left_cancel
    rw [q,r,mul_zero,mul_zero]

end Anti

namespace Anti
open Finset Rot26
variable {h : ℕ} (a : ℕ → Bool) (hh : 0 < h)
include hh

lemma two_unit : IsUnit (2 : ZMod (offset h a)) := by
  have c : (offset h a).Coprime 2 := Nat.coprime_two_right.mpr
    ⟨offset h a / 2, by
      have e : offset h a % 2 = 1 := oddD (by omega) (good a hh)
      omega⟩
  simpa using (ZMod.isUnit_iff_coprime 2 _).mpr c.symm

lemma three_unit : IsUnit (3 : ZMod (offset h a)) := by
  have c : (3^(word h a).card).Coprime (offset h a) :=
    (Nat.coprime_sub_self_right (good a hh).le).mpr
      (((by decide : Nat.Coprime 3 2).pow_right _).pow_left _)
  rw [Nat.coprime_pow_left_iff (by rw [mass]; omega)] at c
  simpa using (ZMod.isUnit_iff_coprime 3 _).mpr c

omit hh in
lemma total_vec (b : ℕ) :
    offset h a ∣ b * (∑ i ∈ range (4*h), num h a i) ↔
    (∑ i ∈ range (4*h), vec h a (b : ZMod (offset h a)) i) = 0 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sum,mul_sum]
  rfl

theorem all_of_total (b : ℕ)
    (d : offset h a ∣ b * (∑ i ∈ range (4*h), num h a i)) (t : ℕ) :
    offset h a ∣ b * Mirror.C (4*h) (word h a) t := by
  let R := ZMod (offset h a)
  have hz : (offset h a:R) = 0 := ZMod.natCast_self _
  have h2 := two_unit a hh
  have hg := (total_vec a b).mp d
  rw [pairSum hh hz h2] at hg
  have w := (buildPair hh hz h2 (b:R)).allRead h2 (three_unit a hh) hg t
  rw [Mirror.C, ← ZMod.natCast_eq_zero_iff, Nat.cast_mul, Nat.cast_sum, mul_sum]
  refine Eq.trans (sum_congr rfl ?_) w
  intro i _
  simp only [atMod a hh]
  by_cases e : bit h a (i+t) = true
  · simp only [e,vec,sigR,valB,ite_true,mul_one,num]
  · simp only [e,vec,sigR,valB,Bool.false_eq_true,ite_false,Nat.cast_zero,mul_zero]

theorem reduce_base (v : ℤ) :
    (v : ZMod (offset h a)) * (num h a 0 : ZMod (offset h a)) = 0 ↔
    (N h : ℤ) ∣ v * S h a := by
  have tp : 0 < T h := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by decide) hh.ne')
  have nzt : (T h : ℤ) ≠ 0 := by exact_mod_cast tp.ne'
  have e : (offset h a : ℤ) ∣ 2 * (v * (num h a 0 : ℤ)) ↔ (N h:ℤ) ∣ v * S h a := by
    rw [mul_left_comm,base a hh,offset,delta,Nat.cast_mul,mul_left_comm v,
        mul_dvd_mul_iff_left nzt,mul_add]
    exact dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  rw [← e,← CharP.intCast_eq_zero_iff (ZMod (offset h a)) (offset h a)]
  simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  constructor
  · intro q
    rw [q,mul_zero]
  · intro q
    apply (two_unit a hh).mul_left_cancel
    rw [mul_zero,q]

theorem denom (b : ℕ) :
    offset h a ∣ b * num h a 0 ↔ (N h : ℤ) ∣ b * S h a := by
  simpa only [← ZMod.natCast_eq_zero_iff, Nat.cast_mul,Int.cast_natCast]
    using reduce_base a hh b

theorem denom_total (b : ℕ) :
    offset h a ∣ b * (∑ i ∈ range (4*h), num h a i) ↔
      (N h : ℤ) ∣ B h a * b * S h a := by
  have hz : (offset h a : ZMod (offset h a)) = 0 := ZMod.natCast_self _
  rw [total_vec, bSum hh hz (two_unit a hh), ← mul_assoc, ← reduce_base a hh]
  simp only [Int.cast_mul,Int.cast_natCast]

end Anti

/- The nine seven-place patterns -/

namespace FC

def row (i : ℕ) : ℕ := if i % 6075 < 1325 then 0 else if i % 6075 < 3726 then 1 else 2
def col (i : ℕ) : ℕ := if i % 49 < 19 then 0 else if i % 49 < 26 then 1 else 2

def wt (r c t : ℕ) : ℤ :=
  (([[-1,1,-1,-1,-1,0,1],
      [-1,0,1,1,-1,0,0],
      [1,0,-1,1,1,1,-1],
      [-1,1,-1,-1,1,0,0],
      [-1,0,1,1,1,0,-1],
      [1,0,-1,1,-1,0,1],
      [1,1,1,-1,0,0,-1],
      [1,0,-1,0,-1,-1,1],
      [-1,-1,0,0,1,0,0]] : List (List ℤ)).getD (3*r+c) []).getD t 0

def gt (r c t : ℕ) : ℤ :=
  if wt r c t = 0 then
    if (t = 2 ∧ 3*r+c = 8) ∨ (t = 4 ∧ 3*r+c = 6) then 1 else -1
  else 0

def w (i t : ℕ) : ℤ := wt (row i) (col i) t
def g (i t : ℕ) : ℤ := gt (row i) (col i) t

def pack (v : ℕ → ℕ → ℤ) (a b : ℤ) (i : ℕ) : ℤ :=
  a^6*v i 0 + a^5*b*v i 1 + a^4*b^2*v i 2 + a^3*b^3*v i 3 +
    a^2*b^4*v i 4 + a*b^5*v i 5 + b^6*v i 6

def fw := pack w 3 4
def bw := pack w 4 3
def fg := pack g 3 4
def bg := pack g 4 3

def gate (d i : ℕ) : ℤ := if i % (11*d) < 6*d then 1 else -1
def stream (d k : ℕ) : ℤ :=
  (-1)^(k/7) * (g (k/7) (k % 7) + w (k/7) (k % 7) * gate d (k/7))

lemma row_lt (i : ℕ) : row i < 3 := by unfold row; split_ifs <;> decide
lemma col_lt (i : ℕ) : col i < 3 := by unfold col; split_ifs <;> decide

lemma row_mod (i : ℕ) : row (i % 297675) = row i := by
  simp only [row, Nat.mod_mod_of_dvd i (by decide : 6075 ∣ 297675)]
lemma col_mod (i : ℕ) : col (i % 297675) = col i := by
  simp only [col, Nat.mod_mod_of_dvd i (by decide : 49 ∣ 297675)]
lemma w_mod (i t : ℕ) : w (i % 297675) t = w i t := by rw [w, row_mod, col_mod, ← w]
lemma g_mod (i t : ℕ) : g (i % 297675) t = g i t := by rw [g, row_mod, col_mod, ← g]
lemma wg (i t : ℕ) (ht : t < 7) :
    (w i t = 0 ∧ (g i t = 1 ∨ g i t = -1)) ∨
    (g i t = 0 ∧ (w i t = 1 ∨ w i t = -1)) := by
  have hh : ∀ r < 3, ∀ c < 3, ∀ j < 7,
      (wt r c j = 0 ∧ (gt r c j = 1 ∨ gt r c j = -1)) ∨
      (gt r c j = 0 ∧ (wt r c j = 1 ∨ wt r c j = -1)) := by decide
  exact hh _ (row_lt i) _ (col_lt i) t ht

lemma w_zero (i : ℕ) : w i 0 ≠ 0 := by
  have hh : ∀ r < 3, ∀ c < 3, wt r c 0 ≠ 0 := by decide
  exact hh _ (row_lt i) _ (col_lt i)

end FC

/- Coprime grid and cyclic correlation -/

open Finset

namespace FC

theorem gridSum {m n : ℕ} (hc : m.Coprime n) (f : ℕ → ℕ → ℤ) :
    (∑ i ∈ range (m*n), f (i % m) (i % n)) = ∑ a ∈ range m, ∑ b ∈ range n, f a b := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  rw [← sum_product']
  refine sum_nbij (fun i => (i % m, i % n)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hm)),
      mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hn))⟩
  · intro i hi j hj hij
    have h : i ≡ j [MOD m*n] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨congrArg Prod.fst hij, congrArg Prod.snd hij⟩
    exact h.eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    let k := Nat.chineseRemainder hc a b
    refine ⟨k.val, mem_range.mpr (Nat.chineseRemainder_lt_mul hc a b hm hn), ?_⟩
    exact Prod.ext (Eq.trans k.property.1 (Nat.mod_eq_of_lt (mem_range.mp ha)))
      (Eq.trans k.property.2 (Nat.mod_eq_of_lt (mem_range.mp hb)))

theorem cycProd {R : Type*} [CommRing R] {n : ℕ} (hp : 0 < n) (f g : ℕ → ℤ)
    (hg : ∀ i, g (i % n) = g i) (x y : R) (hxy : x*y=1) (hy : y^n=1) :
    (∑ i ∈ range n, (f i : R) * x^i) * (∑ i ∈ range n, (g i : R) * y^i) =
      ∑ s ∈ range n, ((∑ i ∈ range n, f i * g (i+s) : ℤ) : R) * y^s := by
  have hpow (k : ℕ) : y ^ (k % n) = y ^ k := by
    calc
      _ = y ^ (k % n + n * (k / n)) := by rw [pow_add, pow_mul, hy, one_pow, mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  rw [sum_mul]
  simp only [Int.cast_sum, Int.cast_mul, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  symm
  refine sum_nbij (fun s => (i+s) % n) ?_ ?_ ?_ ?_
  · intro s _
    exact mem_range.mpr (Nat.mod_lt _ hp)
  · intro s hs t ht h
    exact (Nat.ModEq.add_left_cancel' i (show i+s ≡ i+t [MOD n] from h)).eq_of_lt_of_lt
      (mem_range.mp hs) (mem_range.mp ht)
  · intro j hj
    refine ⟨(n-i+j) % n, mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
    change (i + ((n-i+j) % n)) % n = j
    rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_sub_of_le (mem_range.mp hi).le,
      Nat.add_mod_left, Nat.mod_eq_of_lt (mem_range.mp hj)]
  · intro s _
    rw [hg, hpow, pow_add]
    calc
      _ = (f i : R) * g (i+s) * ((x*y)^i * y^s) := by rw [hxy, one_pow, one_mul]
      _ = _ := by rw [mul_pow]; ac_rfl

end FC

/- Periodic weights -/

open Finset

namespace FC

/-- The weight ensures periodicity even if the powers alone have longer period. -/
theorem cycProdWeighted {R : Type*} [CommRing R] {n : ℕ} (hp : 0 < n) (f g : ℕ → ℤ)
    (hg : ∀ i, g (i % n) = g i) (x y : R) (hxy : x*y=1) (H : R) (hy : H*y^n = H) :
    H * ((∑ i ∈ range n, (f i : R) * x^i) * (∑ i ∈ range n, (g i : R) * y^i)) =
      H * (∑ s ∈ range n, ((∑ i ∈ range n, f i * g (i+s) : ℤ) : R) * y^s) := by
  have hpowers (k : ℕ) : H * (y^n)^k = H := by
    induction k with
    | zero => rw [pow_zero, mul_one]
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, hy]
  have hpow (k : ℕ) : H * y ^ (k % n) = H * y ^ k := by
    calc
      _ = H * y ^ (k % n + n * (k / n)) := by
        rw [pow_add, pow_mul, mul_comm (y^(k % n)), ← mul_assoc, hpowers]
      _ = _ := by rw [Nat.mod_add_div]
  rw [sum_mul]
  simp only [Int.cast_sum, Int.cast_mul, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl ?_
  intro i hi
  symm
  refine sum_nbij (fun s => (i+s) % n) ?_ ?_ ?_ ?_
  · intro s _
    exact mem_range.mpr (Nat.mod_lt _ hp)
  · intro s hs t ht h
    exact (Nat.ModEq.add_left_cancel' i (show i+s ≡ i+t [MOD n] from h)).eq_of_lt_of_lt
      (mem_range.mp hs) (mem_range.mp ht)
  · intro j hj
    refine ⟨(n-i+j) % n, mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
    change (i + ((n-i+j) % n)) % n = j
    rw [Nat.add_mod_mod, ← Nat.add_assoc, Nat.add_sub_of_le (mem_range.mp hi).le,
      Nat.add_mod_left, Nat.mod_eq_of_lt (mem_range.mp hj)]
  · intro s _
    rw [hg]
    have hz : x^i * (H * y^((i+s) % n)) = H * y^s := by
      rw [hpow, pow_add, mul_left_comm, ← mul_assoc (x^i), ← mul_pow, hxy, one_pow, one_mul]
    calc
      _ = (f i : R) * g (i+s) * (H * y^s) := by ac_rfl
      _ = _ := by rw [← hz]; ac_rfl

/-- Collect consecutive periods of the coefficient sequence. -/
theorem cycBlocks {R : Type*} [CommRing R] (m t : ℕ) (f : ℕ → R)
    (hf : ∀ i, f (i+m) = f i) (y : R) :
    (∑ i ∈ range (m*t), f i * y^i) =
      (∑ k ∈ range t, (y^m)^k) * (∑ i ∈ range m, f i * y^i) := by
  have ht (k i : ℕ) : f (m*k+i) = f i := by
    induction k with
    | zero => rw [Nat.mul_zero, Nat.zero_add]
    | succ k ih => rw [Nat.mul_succ, Nat.add_right_comm, hf, ih]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, sum_range_add, sum_range_succ, add_mul, ih]
    congr 1
    rw [← pow_mul, mul_sum]
    exact sum_congr rfl fun i _ => by rw [ht, pow_add, mul_left_comm]

end FC

/- Orthogonality at every shift -/

open Finset
namespace FC

private def rows (f : ℕ → ℤ) := 1325 * f 0 + 2401 * f 1 + 2349 * f 2
private def cols (f : ℕ → ℤ) := 19 * f 0 + 7 * f 1 + 23 * f 2

private lemma tab3 (f : ℕ → ℤ) (a b c : ℕ) (k : ℕ → ℕ)
    (h : ∀ i < a+b+c, k i = if i < a then 0 else if i < a+b then 1 else 2) :
    (∑ i ∈ range (a+b+c), f (k i)) = a * f 0 + b * f 1 + c * f 2 := by
  rw [sum_range_add, sum_range_add]
  have z : (∑ i ∈ range a, f (k i)) = ∑ _i ∈ range a, f 0 := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [h i (by omega), ite_eq_left hi]
  have o : (∑ i ∈ range b, f (k (a+i))) = ∑ _i ∈ range b, f 1 := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [h _ (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  have t : (∑ i ∈ range c, f (k (a+b+i))) = ∑ _i ∈ range c, f 2 := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [h _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [z, o, t]
  simp only [sum_const, card_range, nsmul_eq_mul]

private lemma tabRows (f : ℕ → ℤ) : (∑ i ∈ range 6075, f (row i)) = rows f := by
  refine tab3 f 1325 2401 2349 row ?_
  intro i hi
  rw [row, Nat.mod_eq_of_lt (show i < 6075 from hi)]

private lemma tabCols (f : ℕ → ℤ) : (∑ i ∈ range 49, f (col i)) = cols f := by
  refine tab3 f 19 7 23 col ?_
  intro i hi
  rw [col, Nat.mod_eq_of_lt (show i < 49 from hi)]

private lemma tabGrid (f : ℕ → ℕ → ℤ) (s : ℕ) (b : ℕ → ℕ → ℤ) :
    (∑ i ∈ range 297675, f (row i) (col i) * b (row (i+s)) (col (i+s))) =
      ∑ a ∈ range 6075, ∑ c ∈ range 49, f (row a) (col c) * b (row (a+s)) (col (c+s)) := by
  have h := gridSum (m := 6075) (n := 49) (by decide)
    (fun a c => f (row a) (col c) * b (row (a+s)) (col (c+s)))
  simpa only [row, col, Nat.mod_mod, Nat.mod_add_mod] using h

private lemma tabTotal (f : ℕ → ℕ → ℤ) :
    (∑ i ∈ range 297675, f (row i) (col i)) = rows (fun a => cols (f a)) := by
  have h := tabGrid f 0 (fun _ _ => 1)
  simp only [mul_one] at h
  rw [h, ← tabRows]
  exact sum_congr rfl fun i _ => tabCols (f (row i))

private lemma tabShift (n s : ℕ) (f : ℕ → ℤ) (per : ∀ i, f (n+i) = f i) :
    (∑ i ∈ range n, f (i+s)) = ∑ i ∈ range n, f i := by
  have h := sum_range_add f n s
  rw [Nat.add_comm n s, sum_range_add] at h
  simp only [per] at h
  simp_rw [Nat.add_comm _ s]
  exact add_left_cancel (h.trans (add_comm _ _))

private def fwAt (r c : ℕ) := pack (fun _ => wt r c) 3 4 0
private def bwAt (r c : ℕ) := pack (fun _ => wt r c) 4 3 0
private def fgAt (r c : ℕ) := pack (fun _ => gt r c) 3 4 0
private def bgAt (r c : ℕ) := pack (fun _ => gt r c) 4 3 0

private lemma tabPlus (i j : ℕ) : fwAt (row i) (col j) =
    fwAt (row i) 0 + (fwAt 0 (col j) - fwAt 0 0) := by
  have h : ∀ r < 3, ∀ c < 3, fwAt r c = fwAt r 0 + (fwAt 0 c - fwAt 0 0) := by decide
  exact h _ (row_lt i) _ (col_lt j)

private lemma tabR0 (s b : ℕ) :
    (∑ a ∈ range 6075, bwAt (row (a+s)) (col b)) = 0 := by
  have h : ∀ c < 3, rows (fun r => bwAt r c) = 0 := by decide
  refine (tabShift 6075 s (fun i => bwAt (row i) (col b)) ?_).trans
    ((tabRows (fun r => bwAt r (col b))).trans (h _ (col_lt b)))
  intro i
  simp only [row, Nat.add_mod_left]

private lemma tabC0 (s a : ℕ) :
    (∑ b ∈ range 49, bwAt (row a) (col (b+s))) = 0 := by
  have h : ∀ r < 3, cols (bwAt r) = 0 := by decide
  refine (tabShift 49 s (fun i => bwAt (row a) (col i)) ?_).trans
    ((tabCols (bwAt (row a))).trans (h _ (row_lt a)))
  intro i
  simp only [col, Nat.add_mod_left]

theorem corrW (s : ℕ) :
    (∑ i ∈ range 297675, fw i * bw (i+s)) = 0 := by
  refine (tabGrid fwAt s bwAt).trans ?_
  simp_rw [tabPlus, add_mul, sum_add_distrib]
  apply add_eq_zero_iff_eq_neg.mpr
  rw [sum_comm (s := range 6075) (t := range 49) (f := fun a b =>
      (fwAt 0 (col b) - fwAt 0 0) * bwAt (row (a+s)) (col (b+s)))]
  simp_rw [← mul_sum, tabC0, tabR0, mul_zero, sum_const_zero, neg_zero]

theorem sumFW : (49 : ℤ) ∣ ∑ i ∈ range 297675, fw i := by
  change (49 : ℤ) ∣ ∑ i ∈ range 297675, fwAt (row i) (col i)
  rw [tabTotal]
  decide

theorem sumBW : (49 : ℤ) ∣ ∑ i ∈ range 297675, bw i := by
  change (49 : ℤ) ∣ ∑ i ∈ range 297675, bwAt (row i) (col i)
  rw [tabTotal]
  decide

theorem sumFG : (49 : ℤ) ∣ ∑ i ∈ range 297675, fg i := by
  change (49 : ℤ) ∣ ∑ i ∈ range 297675, fgAt (row i) (col i)
  rw [tabTotal]
  decide

theorem sumBG : (49 : ℤ) ∣ ∑ i ∈ range 297675, bg i := by
  change (49 : ℤ) ∣ ∑ i ∈ range 297675, bgAt (row i) (col i)
  rw [tabTotal]
  decide

end FC

/- Separating the gate from the table -/

open Finset

namespace FC

def fx (d i : ℕ) := fg i + fw i * gate d i
def bx (d i : ℕ) := bg i + bw i * gate d i

theorem bg_mod (i : ℕ) : bg (i % 297675) = bg i := by
  simp only [bg, pack, g_mod]

theorem bw_mod (i : ℕ) : bw (i % 297675) = bw i := by
  simp only [bw, pack, w_mod]

theorem fg_mod (i : ℕ) : fg (i % 297675) = fg i := by
  simp only [fg, pack, g_mod]

theorem fw_mod (i : ℕ) : fw (i % 297675) = fw i := by
  simp only [fw, pack, w_mod]

private theorem gate_mod (d i : ℕ) : gate d (i % (11*d)) = gate d i := by
  simp only [gate, Nat.mod_mod]

private theorem reducePeriod {m n : ℕ} {f : ℕ → ℤ}
    (hf : ∀ i, f (i % m) = f i) (h : m ∣ n) (i : ℕ) : f (i % n) = f i := by
  rw [← hf (i % n), Nat.mod_mod_of_dvd _ h, hf]

theorem bx_mod (d i : ℕ) : bx d (i % (297675*(11*d))) = bx d i := by
  unfold bx
  rw [reducePeriod bg_mod (dvd_mul_right 297675 (11*d)),
    reducePeriod bw_mod (dvd_mul_right 297675 (11*d)),
    reducePeriod (gate_mod d) (dvd_mul_left (11*d) 297675)]

private theorem modShift {m : ℕ} {f : ℕ → ℤ} (hf : ∀ i, f (i % m) = f i) (i s : ℕ) :
    f (i % m+s) = f (i+s) := by
  rw [← hf (i % m+s), Nat.mod_add_mod, hf]

private theorem gateTotal {d : ℕ} (hd : 0 < d) :
    (∑ i ∈ range (11*d), gate d i) = (d : ℤ) := by
  have h₁ : (∑ i ∈ range (6*d), gate d i) = ∑ _i ∈ range (6*d), (1 : ℤ) := by
    refine sum_congr rfl ?_
    intro i hi
    have h := mem_range.mp hi
    have hlt : 6*d < 11*d := by omega
    rw [gate, Nat.mod_eq_of_lt (h.trans hlt), ite_eq_left h]
  have h₂ : (∑ i ∈ range (5*d), gate d (6*d+i)) = ∑ _i ∈ range (5*d), (-1 : ℤ) := by
    refine sum_congr rfl ?_
    intro i hi
    have h := mem_range.mp hi
    rw [gate, Nat.mod_eq_of_lt (show 6*d+i < 11*d by omega), ite_eq_right (by omega)]
  rw [show 11*d = 6*d + 5*d by omega, sum_range_add, h₁, h₂]
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem gateShift {d : ℕ} (hd : 0 < d) (s : ℕ) :
    (∑ i ∈ range (11*d), gate d (i+s)) = (d : ℤ) := by
  have h := sum_range_add (gate d) (11*d) s
  rw [Nat.add_comm (11*d) s, sum_range_add] at h
  have hp (i : ℕ) : gate d (11*d+i) = gate d i := by
    simp only [gate, Nat.add_mod_left]
  simp only [hp, gateTotal hd] at h
  simp_rw [Nat.add_comm _ s]
  exact add_left_cancel (h.trans (add_comm _ _))

private theorem gridFactor (m n : ℕ) (a b : ℕ → ℤ) :
    (∑ i ∈ range m, ∑ j ∈ range n, a i * b j) =
      (∑ i ∈ range m, a i) * (∑ j ∈ range n, b j) := by
  rw [sum_mul]
  simp only [mul_sum]

private theorem mixCore (m n : ℕ) (a b c e p q : ℕ → ℤ) :
    (∑ i ∈ range m, ∑ j ∈ range n, (a i + b i * p j) * (c i + e i * q j)) =
      (∑ i ∈ range m, a i * c i) * n +
      (∑ i ∈ range m, a i * e i) * (∑ j ∈ range n, q j) +
      (∑ i ∈ range m, b i * c i) * (∑ j ∈ range n, p j) +
      (∑ i ∈ range m, b i * e i) * (∑ j ∈ range n, p j * q j) := by
  have ex (i j : ℕ) : (a i + b i * p j) * (c i + e i * q j) =
      a i * c i * 1 + a i * e i * q j + b i * c i * p j + b i * e i * (p j * q j) := by
    ring
  simp only [ex, sum_add_distrib, gridFactor]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]

theorem mixCorr {d : ℕ} (hd : 0 < d) (hc : Nat.Coprime 297675 (11*d))
    (hW : ∀ s, (∑ i ∈ range 297675, fw i * bw (i+s)) = 0) (s : ℕ) :
    (∑ i ∈ range (297675*(11*d)), fx d i * bx d (i+s)) =
      (d : ℤ) * (11 * (∑ i ∈ range 297675, fg i * bg (i+s)) +
        (∑ i ∈ range 297675, fg i * bw (i+s)) +
        (∑ i ∈ range 297675, fw i * bg (i+s))) := by
  have h := gridSum hc (fun i j =>
    (fg i + fw i * gate d j) * (bg (i+s) + bw (i+s) * gate d (j+s)))
  simp only [fg_mod, fw_mod, gate_mod, modShift bg_mod, modShift bw_mod,
    modShift (gate_mod d)] at h
  unfold fx bx
  rw [h, mixCore 297675 (11*d) fg fw (fun i => bg (i+s)) (fun i => bw (i+s))
    (gate d) (fun j => gate d (j+s)), hW, gateTotal hd, gateShift hd]
  rw [Nat.cast_mul, Nat.cast_ofNat]
  ring

end FC

/- The zero pattern detects every possible period -/

namespace FC

private def fixedSlot (i : ℕ) : Prop := w (i / 7) (i % 7) = 0

private theorem wShift (i j t : ℕ) : w (i + 297675 * j) t = w i t := by
  rw [← w_mod (i + 297675 * j), Nat.add_mul_mod_self_left, w_mod]

private theorem gShift (i j t : ℕ) : g (i + 297675 * j) t = g i t := by
  rw [← g_mod (i + 297675 * j), Nat.add_mul_mod_self_left, g_mod]

private theorem slotExpansion (d i j : ℕ) :
    stream d (i + 2083725*j) =
      (-1 : ℤ)^(i/7) * (-1 : ℤ)^(297675*j) *
        (g (i/7) (i % 7) + w (i/7) (i % 7) * gate d (i/7 + 297675*j)) := by
  unfold stream
  rw [show (i + 2083725*j)/7 = i/7 + 297675*j by omega,
    show (i + 2083725*j) % 7 = i % 7 by omega, pow_add, gShift, wShift]

private theorem coprimeStep {d : ℕ} (hc : Nat.Coprime 297675 (11*d)) (ho : Odd d) :
    Nat.Coprime 595350 (11*d) := by
  exact Nat.Coprime.mul_left (Nat.coprime_two_left.mpr ((by decide : Odd 11).mul ho)) hc

private theorem gateVariation {d : ℕ} (hd : 0 < d)
    (hc : Nat.Coprime 595350 (11*d)) (i : ℕ)
    (h : ∀ t, gate d (i + 595350*t) = gate d i) : False := by
  have ht (z : ℕ) : gate d (i + z) = gate d i := by
    obtain ⟨x, hx, hz⟩ := Nat.chineseRemainder hc 0 z
    obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero (show x % 595350 = 0 from hx)
    have he : (i + 595350*t) % (11*d) = (i + z) % (11*d) :=
      hz.add_left i
    simpa only [gate, he] using h t
  let a := 11*d - i % (11*d)
  have ha : (i+a) % (11*d) = 0 := by
    have hb := Nat.mod_lt i (show 0 < 11*d by omega)
    rw [← Nat.mod_add_mod, show i % (11*d)+a = 11*d by unfold a; omega, Nat.mod_self]
  have hb : (i+(a+6*d)) % (11*d) = 6*d := by
    rw [← Nat.add_assoc, ← Nat.mod_add_mod, ha, zero_add,
      Nat.mod_eq_of_lt (show 6*d < 11*d by omega)]
  have he := (ht a).trans (ht (a+6*d)).symm
  simp [gate, ha, hb, hd] at he

private theorem fixedSlot_iff {d : ℕ} (hd : 0 < d)
    (hc : Nat.Coprime 595350 (11*d)) (i : ℕ) :
    fixedSlot i ↔ ∀ t, stream d (i + 2083725*(2*t)) = stream d i := by
  have he (t : ℕ) : (-1 : ℤ)^(297675*(2*t)) = 1 := by
    rw [show 297675*(2*t) = 2*(297675*t) by omega, pow_mul]
    simp
  unfold fixedSlot
  constructor
  · intro h t
    rw [slotExpansion, he, mul_one, h, stream]
    simp [h]
  · intro h
    by_contra hw
    apply gateVariation hd hc (i/7)
    intro t
    have hh := h t
    rw [slotExpansion, he, mul_one, stream,
      show 297675*(2*t) = 595350*t by omega] at hh
    exact mul_left_cancel₀ hw (add_left_cancel
      (mul_left_cancel₀ (pow_ne_zero (i/7) (by decide : (-1 : ℤ) ≠ 0)) hh))

private theorem maskShift {d k : ℕ} (hd : 0 < d)
    (hc : Nat.Coprime 595350 (11*d)) (hk : ∀ i, stream d (i+k) = stream d i) :
    ∀ i, fixedSlot (i+k) = fixedSlot i := by
  intro i
  apply propext
  rw [fixedSlot_iff hd hc, fixedSlot_iff hd hc]
  apply forall_congr'
  intro t
  rw [Nat.add_right_comm, hk, hk]

private theorem prMult {f : ℕ → Prop} {a b : ℕ} (ha : ∀ i, f (i+a) = f i)
    (hb : a ∣ b) : ∀ i, f (i+b) = f i := by
  obtain ⟨b, rfl⟩ := hb
  intro i
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, ← Nat.add_assoc, ha, ih]

private theorem prGcd {f : ℕ → Prop} {a b : ℕ} (ha : ∀ i, f (i+a) = f i)
    (hb : ∀ i, f (i+b) = f i) : ∀ i, f (i+Nat.gcd a b) = f i := by
  induction a, b using Nat.gcd.induction with
  | H0 => simpa using hb
  | H1 a b _ ih =>
    rw [Nat.gcd_rec a b]
    apply ih _ ha
    intro i
    rw [← prMult ha (dvd_mul_right a (b/a)) (i + b % a),
        Nat.add_assoc, Nat.mod_add_div, hb]

private theorem maskBase (i : ℕ) : fixedSlot (i + 2083725) = fixedSlot i := by
  unfold fixedSlot
  rw [show (i + 2083725)/7 = i/7 + 297675*1 by omega,
    show (i + 2083725) % 7 = i % 7 by omega, wShift]

private theorem maskPrime {p : ℕ} (hp : Nat.Prime p) (ht : p ∣ 2083725) :
    ¬ ∀ i, fixedSlot (i + 2083725/p) = fixedSlot i := by
  have h : p = 3 ∨ p = 5 ∨ p = 7 := by
    rw [show 2083725 = 3^5 * (5^2 * 7^3) by decide] at ht
    rcases hp.dvd_mul.mp ht with h|h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp
        (hp.dvd_of_dvd_pow h))
    rcases hp.dvd_mul.mp h with h|h
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp
        (hp.dvd_of_dvd_pow h)))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp
        (hp.dvd_of_dvd_pow h)))
  intro he
  rcases h with rfl | rfl | rfl
  · have hh := iff_of_eq (he 6)
    unfold fixedSlot at hh
    exact (by decide : ¬ (w ((6+2083725/3)/7) ((6+2083725/3) % 7) = 0 ↔
      w (6/7) (6 % 7) = 0)) hh
  · have hh := iff_of_eq (he 4)
    unfold fixedSlot at hh
    exact (by decide : ¬ (w ((4+2083725/5)/7) ((4+2083725/5) % 7) = 0 ↔
      w (4/7) (4 % 7) = 0)) hh
  · have hh := iff_of_eq (he 1)
    unfold fixedSlot at hh
    exact (by decide : ¬ (w ((1+2083725/7)/7) ((1+2083725/7) % 7) = 0 ↔
      w (1/7) (1 % 7) = 0)) hh

private theorem maskDvd {k : ℕ} (hk : ∀ i, fixedSlot (i+k) = fixedSlot i) :
    2083725 ∣ k := by
  let a := Nat.gcd 2083725 k
  obtain ⟨b, hb⟩ := (show a ∣ 2083725 from Nat.gcd_dvd_left 2083725 k)
  by_cases ht : b = 1
  · rw [ht, Nat.mul_one] at hb
    exact hb.symm ▸ (show a ∣ k from Nat.gcd_dvd_right 2083725 k)
  obtain ⟨p, hp, hpb⟩ := Nat.exists_prime_and_dvd ht
  have h : a*p ∣ 2083725 := by rw [hb]; exact Nat.mul_dvd_mul_left a hpb
  have h' : p ∣ 2083725 := dvd_trans (dvd_mul_left p a) h
  exact (maskPrime hp h' (prMult (prGcd maskBase hk)
    ((Nat.dvd_div_iff_mul_dvd h').mpr (by rw [Nat.mul_comm]; exact h)))).elim

private theorem gateDvd {d r : ℕ} (hd : 0 < d) (h : ∀ i, gate d (i+r) = gate d i) :
    11*d ∣ r := by
  have he : r % (11*d) < 6*d := by
    have h0 := h 0
    by_contra hu
    simp [gate, hu, hd] at h0
  apply Nat.dvd_of_mod_eq_zero
  by_contra hn
  have hb := h (11*d-1)
  have hm : (11*d-1+r) % (11*d) = r % (11*d)-1 := by
    rw [← Nat.add_mod_mod, show 11*d-1+r % (11*d) = (r % (11*d)-1)+11*d by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  unfold gate at hb
  rw [hm, Nat.mod_eq_of_lt (show 11*d-1 < 11*d by omega),
      ite_eq_left (by omega), ite_eq_right (by omega)] at hb
  contradiction

private theorem phaseOne {d j : ℕ}
    (hk : ∀ i, stream d (i + 2083725*j) = stream d i) :
    (-1 : ℤ)^(297675*j) = 1 := by
  have h := hk 5
  rw [slotExpansion, stream] at h
  simpa only [show (5:ℕ)/7 = 0 by decide, show (5:ℕ) % 7 = 5 by decide,
    show w 0 5 = 0 by decide, show g 0 5 = -1 by decide,
    zero_mul, add_zero, pow_zero, one_mul, mul_neg, mul_one, neg_inj] using h

private theorem primGateShift {d j : ℕ}
    (hk : ∀ i, stream d (i + 2083725*j) = stream d i) :
    ∀ i, gate d (i + 297675*j) = gate d i := by
  intro i
  have h := hk (7*i)
  rw [slotExpansion, phaseOne hk, mul_one, stream,
    show 7*i/7 = i by omega, show 7*i % 7 = 0 by omega] at h
  exact mul_left_cancel₀ (w_zero i) (add_left_cancel
    (mul_left_cancel₀ (pow_ne_zero i (by decide : (-1 : ℤ) ≠ 0)) h))

theorem noShift {d : ℕ} (hd : 0 < d) (hc : Nat.Coprime 297675 (11*d)) (ho : Odd d)
    {k : ℕ} (hk : ∀ i, stream d (i+k) = stream d i) : 2*(7*(297675*(11*d))) ∣ k := by
  have co := coprimeStep hc ho
  obtain ⟨j, rfl⟩ := maskDvd (maskShift hd co hk)
  have h2 : 2 ∣ 297675*j := by
    rcases Nat.even_or_odd (297675*j) with h|h
    · exact even_iff_two_dvd.mp h
    · have he := phaseOne hk
      rw [h.neg_one_pow] at he
      contradiction
  have h3 : 595350 ∣ 297675*j :=
    (by decide : Nat.Coprime 2 297675).mul_dvd_of_dvd_of_dvd h2 (dvd_mul_right _ _)
  have h4 := co.mul_dvd_of_dvd_of_dvd h3 (gateDvd hd (primGateShift hk))
  rw [show 2*(7*(297675*(11*d))) = 7*(595350*(11*d)) by omega,
      show 2083725*j = 7*(297675*j) by omega]
  exact Nat.mul_dvd_mul_left _ h4

end FC

/- From signs to primitive binary words -/

namespace FC

def flagger (d i : ℕ) : Bool := decide (stream d i = 1)

private theorem streamUnit (d i : ℕ) : stream d i = 1 ∨ stream d i = -1 := by
  have hp : (-1 : ℤ)^(i/7) = 1 ∨ (-1 : ℤ)^(i/7) = -1 := by
    rcases Nat.even_or_odd (i/7) with h | h
    · exact Or.inl h.neg_one_pow
    · exact Or.inr h.neg_one_pow
  have hq : gate d (i/7) = 1 ∨ gate d (i/7) = -1 := by
    unfold gate
    split <;> simp
  have h : g (i/7) (i % 7) + w (i/7) (i % 7) * gate d (i/7) = 1 ∨
      g (i/7) (i % 7) + w (i/7) (i % 7) * gate d (i/7) = -1 := by
    rcases wg (i/7) (i % 7) (by omega) with ⟨hw,hg⟩ | ⟨hg,hw⟩
    · simpa [hw] using hg
    · rcases hw with hw | hw <;> rcases hq with hq | hq <;> simp [hw, hg, hq]
  rcases hp with hp | hp <;> rcases h with h | h <;> simp [stream, hp, h]

theorem flag_sign (d : ℕ) {i : ℕ} (hi : i < 7*(297675*(11*d))) :
    Anti.signs (7*(297675*(11*d))) (flagger d) i = stream d i := by
  rw [Anti.signs, Anti.first _ i hi]
  rcases streamUnit d i with h|h <;> simp [flagger, Anti.valB, h]

private theorem streamFlip {d : ℕ} (ho : Odd d) (i : ℕ) :
    stream d (i + 7*(297675*(11*d))) = -stream d i := by
  have hL : Odd (297675*(11*d)) :=
    (by decide : Odd 297675).mul ((by decide : Odd 11).mul ho)
  have hg (r t : ℕ) : g (r + 297675*(11*d)) t = g r t := by
    rw [← g_mod (r + 297675*(11*d)), Nat.add_mul_mod_self_left, g_mod]
  have hw (r t : ℕ) : w (r + 297675*(11*d)) t = w r t := by
    rw [← w_mod (r + 297675*(11*d)), Nat.add_mul_mod_self_left, w_mod]
  have ht (r : ℕ) : gate d (r + 297675*(11*d)) = gate d r := by
    unfold gate
    rw [Nat.add_mul_mod_self_right]
  unfold stream
  rw [Nat.add_mul_div_left _ _ (by decide : 0 < 7), Nat.add_mul_mod_self_left,
    pow_add, hL.neg_one_pow, hg, hw, ht, mul_neg_one, neg_mul]

private theorem allSigns {d : ℕ} (hd : 0 < d) (ho : Odd d) (i : ℕ) :
    Anti.signs (7*(297675*(11*d))) (flagger d) i = stream d i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i < 7*(297675*(11*d))
    · exact flag_sign d hi
    let j := i - 7*(297675*(11*d))
    have hj : j < i := by unfold j; omega
    have hj' : i = j + 7*(297675*(11*d)) := by unfold j; omega
    rw [hj', Anti.signs_flip _ (by omega), streamFlip ho, ih j hj]

private theorem allBits {h k : ℕ} (hh : 0 < h) (a : ℕ → Bool)
    (hb : ∀ i < 4*h, i ∈ Anti.word h a ↔ (i+k) % (4*h) ∈ Anti.word h a) :
    ∀ i, Anti.bit h a (i+k) = Anti.bit h a i := by
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [← Anti.atMod a hh, ← Anti.atMod a hh, ← Nat.mod_add_mod i (4*h) k]
  exact (hb _ (Nat.mod_lt i (by omega))).symm

theorem primitive {d : ℕ} (hd : 0 < d) (hc : Nat.Coprime 297675 (11*d)) (ho : Odd d) :
    let h := 7*(297675*(11*d))
    ∀ k : ℕ, 0 < k → k < 4*h → ∃ i : ℕ, i < 4*h ∧
      ¬ (i ∈ Anti.word h (flagger d) ↔ (i+k) % (4*h) ∈ Anti.word h (flagger d)) := by
  intro h k hk hu
  have hh : 0 < h := by unfold h; omega
  by_contra! hb
  have bits := allBits hh (flagger d) hb
  have pair (t : ℕ) (ht : ∀ i, Anti.bit h (flagger d) (i+2*t) =
      Anti.bit h (flagger d) i) : 2*h ∣ t := by
    apply noShift hd hc ho
    intro i
    have he := ht (2*i)
    rw [← Nat.mul_add, Anti.bitEven, Anti.bitEven] at he
    rw [← allSigns hd ho, ← allSigns hd ho]
    change Anti.signs h (flagger d) (i+t) = Anti.signs h (flagger d) i
    rw [Anti.signs, Anti.signs, he]
  have he : 2*h ∣ k := pair k (by
    intro i
    rw [two_mul, ← Nat.add_assoc, bits, bits])
  obtain ⟨t, ht⟩ := dvd_trans (dvd_mul_right 2 h) he
  rw [ht] at bits
  have hle := Nat.le_of_dvd (show 0 < t by omega) (pair t bits)
  omega

end FC

/- An exact choice of the gate length -/

namespace FC

private def dPow (e x y : ℕ) : Prop :=
  (4^7)^e ≡ x [MOD 1429435350] ∧ (3^7)^e ≡ y [MOD 1429435350]

private lemma dStep {e x y : ℕ} (k r s : ℕ) (h : dPow e x y)
    (t : x^k ≡ r [MOD 1429435350] ∧ y^k ≡ s [MOD 1429435350]) :
    dPow (e*k) r s := by
  unfold dPow
  rw [pow_mul, pow_mul]
  exact ⟨(h.1.pow k).trans t.1, (h.2.pow k).trans t.2⟩

private lemma dResidue : dPow 297675 852410224 868907493 := by
  have h : dPow 1 16384 2187 := by unfold dPow; decide
  have h := dStep 3 1103374504 454305753 h (by decide)
  have h := dStep 3 700966414 1129218327 h (by decide)
  have h := dStep 3 748144594 113051133 h (by decide)
  have h := dStep 3 743818384 858095937 h (by decide)
  have h := dStep 3 847528354 1213377003 h (by decide)
  have h := dStep 5 857173024 1278508293 h (by decide)
  have h := dStep 5 1080429274 699828093 h (by decide)
  have h := dStep 7 260632324 1084448007 h (by decide)
  have h := dStep 7 852410224 868907493 h (by decide)
  rw [show 1*3*3*3*3*3*5*5*7*7 = 297675 by decide] at h
  exact h

private lemma dFactor (n : ℕ) (h : n ≡ 291882367 [MOD 1429435350]) :
    ∃ d : ℕ, 0 < d ∧ Odd d ∧ Nat.Coprime 297675 (11*d) ∧ n = 2401*d := by
  let k := n / 1429435350
  have he : 291882367 + 1429435350 * k = n := by
    have hm : n % 1429435350 = 291882367 := h
    rw [← hm]
    exact Nat.mod_add_div _ _
  refine ⟨121567 + 297675*(2*k), by omega, ⟨60783+297675*k, by omega⟩, ?_, by omega⟩
  rw [Nat.coprime_mul_iff_right, Nat.coprime_add_mul_left_right]
  decide

theorem chooseD :
    ∃ d : ℕ, 0 < d ∧ Odd d ∧ Nat.Coprime 297675 (11*d) ∧
      (4^7)^297675 + (3^7)^297675 = 2401*d := by
  apply dFactor
  exact (dResidue.1.add dResidue.2).trans (by decide)

end FC

/- The initial ratio is nonintegral -/

namespace FC
open Anti

private theorem sign_cases {h : ℕ} (a : ℕ → Bool) (i : ℕ) :
    signs h a i = 1 ∨ signs h a i = -1 := by
  unfold signs
  cases flag h a i <;> decide

private theorem polyBounds {h : ℕ} (a : ℕ → Bool) (k : ℕ) :
    3^k - 4^k ≤ poly 3 4 (signs h a) k ∧
    poly 3 4 (signs h a) k ≤ 4^k - 3^k := by
  induction k with
  | zero => simp [poly]
  | succ k ih =>
    have h₄ : 0 < (4 : ℤ)^k := pow_pos (by decide) _
    rw [poly_succ, pow_succ, pow_succ]
    rcases sign_cases (h := h) a k with e | e <;> rw [e] <;>
      simp only [mul_one, mul_neg] <;> omega

private theorem polyNe {h : ℕ} (a : ℕ → Bool) (hh : 0 < h) : S h a ≠ 0 := by
  have p (k : ℕ) : (4 : ℤ)^k % 3 = 1 := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have h₄ := p k
  rw [S, poly_succ]
  rcases sign_cases (h := k+1) a k with e | e <;> rw [e] <;>
    simp only [mul_one, mul_neg] <;> omega

theorem nonint {h : ℕ} (a : ℕ → Bool) (hh : 0<h) :
    ¬ Anti.offset h a ∣ Anti.num h a 0 := by
  intro hd
  have hs : (N h : ℤ) ∣ S h a := by
    simpa only [Nat.cast_one, one_mul] using (denom a hh 1).mp (by rwa [one_mul])
  apply polyNe a hh
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hs
  have hb := polyBounds (h := h) a h
  have h₃ : 0 < (3 : ℤ)^h := pow_pos (by decide) _
  unfold S N
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]
  omega

end FC

/- Units and the two evaluation points -/

namespace FC

theorem baseUnits {h : ℕ} (hh : 0 < h) :
    IsUnit ((3 : ZMod (Anti.N h))^7) ∧ IsUnit ((4 : ZMod (Anti.N h))^7) := by
  have c : (3^h).Coprime (4^h) :=
    ((by decide : Nat.Coprime 3 4).pow_left h).pow_right h
  have c3 : (3^h).Coprime (Anti.N h) := Nat.coprime_add_self_right.mpr c
  have c4 : (4^h).Coprime (Anti.N h) := Nat.coprime_self_add_right.mpr c.symm
  rw [Nat.coprime_pow_left_iff hh] at c3 c4
  constructor
  · apply IsUnit.pow
    simpa using (ZMod.isUnit_iff_coprime 3 _).mpr c3
  · apply IsUnit.pow
    simpa using (ZMod.isUnit_iff_coprime 4 _).mpr c4

private lemma unitRatio {R : Type*} [CommRing R] {a b : R}
    (ha : IsUnit a) (hd : (49 : R) ∣ a+b) :
    ∃ x : R, a*x = -b ∧ (49 : R) ∣ x-1 := by
  obtain ⟨u, hu⟩ := ha.exists_right_inv
  have hx : a*(u*(-b)) = -b := by rw [← mul_assoc, hu, one_mul]
  refine ⟨_, hx, ?_⟩
  have ht : u*(-b)-1 = (a+b)*(-u) := by
    rw [← hu]
    ring
  rw [ht]
  exact dvd_mul_of_dvd_left hd _

theorem roots {R : Type*} [CommRing R] {a b : R} {n : ℕ}
    (ha : IsUnit a) (hb : IsUnit b) (ho : Odd n)
    (he : a^n + b^n = 0) (hab : (49 : R) ∣ a+b) :
    ∃ x y : R, a*x = -b ∧ b*y = -a ∧ x*y = 1 ∧ y^n = 1 ∧
      (49 : R) ∣ x-1 ∧ (49 : R) ∣ y-1 := by
  obtain ⟨x, hx, dx⟩ := unitRatio ha hab
  obtain ⟨y, hy, dy⟩ := unitRatio hb (show (49 : R) ∣ b+a by rw [add_comm]; exact hab)
  refine ⟨x, y, hx, hy, ?_, ?_, dx, dy⟩
  · apply ha.mul_left_cancel
    rw [← mul_assoc, hx, neg_mul, hy, neg_neg, mul_one]
  · apply (hb.pow n).mul_left_cancel
    rw [← mul_pow, hy, ho.neg_pow, mul_one]
    linear_combination -he

end FC

/- Seven-place evaluation in the residue ring -/

open Finset

namespace FC

private theorem fcEvalBlock (a b : ℤ) (d i : ℕ) :
    Anti.poly a b (fun j => stream d (7*i+j)) 7 =
      (-1)^i * (pack g a b i + pack w a b i * gate d i) := by
  have hh (j : ℕ) (hj : j < 7) :
      stream d (7*i+j) = (-1)^i * (g i j + w i j * gate d i) := by
    rw [stream, show (7*i+j)/7 = i by omega, show (7*i+j) % 7 = j by omega]
  rw [Anti.poly_congr (a := a) (b := b)
    (z := fun j => stream d (7*i+j))
    (w := fun j => (-1)^i * (g i j + w i j * gate d i)) hh]
  simp only [Anti.poly, pack]
  ring

private theorem fcEvalPartial {R : Type*} [CommRing R] (a b : ℤ) (d n : ℕ)
    (x : R) (hx : (a:R)^7*x = -(b:R)^7) :
    (a:R)^7 * (Anti.poly a b (stream d) (7*n) : R) =
      ((a:R)^7)^n * (∑ i ∈ range n,
        ((pack g a b i + pack w a b i * gate d i : ℤ) : R) * x^i) := by
  induction n with
  | zero => simp [Anti.poly]
  | succ n ih =>
    have he (f : R) :
        ((b:R)^7)^n * ((-1)^n * f) = ((a:R)^7)^n * x^n * f := by
      rw [← mul_pow, hx, neg_eq_neg_one_mul, mul_pow]
      ring
    rw [Nat.mul_succ, Anti.poly_block, fcEvalBlock, sum_range_succ]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at ih ⊢
    rw [mul_add, pow_mul, he, ih, pow_succ ((a:R)^7)]
    ring

theorem fc_eval {R : Type*} [CommRing R] (d : ℕ) (x y : R)
    (hx : (3:R)^7*x = -(4:R)^7) (hy : (4:R)^7*y = -(3:R)^7) :
    let n := 297675*(11*d)
    let h := 7*n
    (3:R)^7 * (Anti.S h (flagger d) : R) =
        ((3:R)^7)^n * (∑ i ∈ range n, (fx d i : R) * x^i) ∧
      (4:R)^7 * (Anti.B h (flagger d) : R) =
        ((4:R)^7)^n * (∑ i ∈ range n, (bx d i : R) * y^i) := by
  intro n h
  have he (a b : ℤ) :
      Anti.poly a b (Anti.signs h (flagger d)) h = Anti.poly a b (stream d) h :=
    Anti.poly_congr (fun _ hi => flag_sign d hi)
  rw [Anti.S, Anti.B, he, he]
  constructor
  · simpa only [Int.cast_ofNat, fx, fg, fw] using
      fcEvalPartial 3 4 d n x (by simpa only [Int.cast_ofNat] using hx)
  · simpa only [Int.cast_ofNat, bx, bg, bw] using
      fcEvalPartial 4 3 d n y (by simpa only [Int.cast_ofNat] using hy)

end FC

/- The geometric weight -/

open Finset
namespace FC

/-- After collecting all copies of a period, the weight kills the small modulus. -/
theorem weightBase {R : Type*} [CommRing R] {m t d : ℕ} (a b y : R)
    (ho : Odd m) (hs : b^m + a^m = 2401 * (d : R))
    (hby : b*y = -a) (hyn : y^(m*t) = 1) :
    let H := (d : R) * (∑ k ∈ range t, (y^m)^k)
    H*y^m = H ∧ H*2401 = 0 := by
  let G := ∑ k ∈ range t, (y^m)^k
  have hG : G*y^m = G := by
    apply sub_eq_zero.mp
    suffices hz : G * (y^m - 1) = 0 by simpa only [mul_sub, mul_one] using hz
    show (∑ k ∈ range t, (y^m)^k) * (y^m - 1) = 0
    rw [geom_sum_mul, ← pow_mul, hyn, sub_self]
  have hkill : G * (b^m + a^m) = 0 := by
    have h : G * b^m = G * -(a^m) := by
      calc
        _ = G * y^m * b^m := by rw [hG]
        _ = _ := by rw [mul_assoc, mul_comm (y^m), ← mul_pow, hby, ho.neg_pow]
    rw [mul_add, h, mul_neg, neg_add_cancel]
  dsimp only
  refine ⟨by rw [mul_assoc, hG], ?_⟩
  calc
    _ = G * (2401 * (d : R)) := by unfold G; ac_rfl
    _ = 0 := by rw [← hs, hkill]

end FC

/- Annihilating a short correlation -/

open Finset

namespace FC

private theorem eval49 {R : Type*} [CommRing R] {m : ℕ} {x : R}
    (hx : (49:R) ∣ x - 1) {f : ℕ → ℤ} (hf : (49:ℤ) ∣ ∑ i ∈ range m, f i) :
    (49:R) ∣ ∑ i ∈ range m, (f i : R) * x^i := by
  have hd : (49:R) ∣ ∑ i ∈ range m, (f i : R) := by
    obtain ⟨q,hq⟩ := hf
    rw [← Int.cast_sum, hq, Int.cast_mul, Int.cast_ofNat]
    exact dvd_mul_right _ _
  rw [← dvd_sub_left hd, ← sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  rw [← mul_sub_one]
  apply dvd_mul_of_dvd_right
  simpa only [one_pow] using hx.trans (sub_dvd_pow_sub_pow x 1 i)

theorem shortZero {R : Type*} [CommRing R] {m : ℕ} (hp : 0 < m) (f g : ℕ → ℤ)
    (hg : ∀ i, g (i % m) = g i) (hf49 : (49:ℤ) ∣ ∑ i ∈ range m, f i)
    (hg49 : (49:ℤ) ∣ ∑ i ∈ range m, g i)
    (x y : R) (hxy : x*y=1) (hx : (49:R) ∣ x-1) (hy : (49:R) ∣ y-1)
    (H : R) (hper : H*y^m=H) (hk : H*2401=0) :
    H*(∑ s ∈ range m, ((∑ i ∈ range m, f i * g (i+s) : ℤ) : R) * y^s) = 0 := by
  rw [← cycProdWeighted hp f g hg x y hxy H hper]
  obtain ⟨a,ha⟩ := eval49 hx hf49
  obtain ⟨b,hb⟩ := eval49 hy hg49
  rw [ha, hb, mul_mul_mul_comm, ← mul_assoc, show (49:R)*49 = 2401 by norm_num, hk, zero_mul]

end FC

/- Annihilating the full product -/

open Finset
namespace FC

private theorem longZero {R : Type*} [CommRing R] {m t d : ℕ} (hp : 0 < m)
    (x y : R) (hxy : x*y=1) (hx : (49:R) ∣ x-1) (hy : (49:R) ∣ y-1)
    (hw : let H := (d : R) * (∑ k ∈ range t, (y^m)^k)
          H*y^m = H ∧ H*2401 = 0)
    (f g : ℕ → ℤ) (hg : ∀ i, g (i % m) = g i)
    (hf49 : (49:ℤ) ∣ ∑ i ∈ range m, f i) (hg49 : (49:ℤ) ∣ ∑ i ∈ range m, g i) :
    (d:R)*(∑ s ∈ range (m*t), ((∑ i ∈ range m, f i * g (i+s) : ℤ) : R) * y^s) = 0 := by
  let C := fun s : ℕ => ((∑ i ∈ range m, f i * g (i+s) : ℤ) : R)
  have hgp (i : ℕ) : g (i+m) = g i := by
    rw [← hg (i+m), Nat.add_mod_right, hg]
  have hcp (s : ℕ) : C (s+m) = C s := by
    simp only [C, ← Nat.add_assoc, hgp]
  rw [cycBlocks m t C hcp, ← mul_assoc]
  exact shortZero hp f g hg hf49 hg49 x y hxy hx hy _ hw.1 hw.2

/-- The cross term vanishes identically, and the remaining three terms are
killed by the geometric weight after reduction to the short period. -/
theorem longProd {R : Type*} [CommRing R] {d : ℕ} (hd : 0 < d)
    (hc : Nat.Coprime 297675 (11*d))
    (a b x y : R) (hby : b*y = -a)
    (hs : b^297675 + a^297675 = 2401 * (d : R))
    (hxy : x*y=1) (hyn : y^(297675*(11*d))=1)
    (hx : (49:R) ∣ x-1) (hy : (49:R) ∣ y-1) :
    (∑ i ∈ range (297675*(11*d)), (fx d i : R) * x^i) *
      (∑ i ∈ range (297675*(11*d)), (bx d i : R) * y^i) = 0 := by
  have hw := weightBase a b y (show Odd 297675 from ⟨148837,rfl⟩) hs hby hyn
  have hz := longZero (m := 297675) (by decide) x y hxy hx hy hw
  have h1 := hz fg bg bg_mod sumFG sumBG
  have h2 := hz fg bw bw_mod sumFG sumBW
  have h3 := hz fw bg bg_mod sumFW sumBG
  rw [cycProd (by omega) (fx d) (bx d) (bx_mod d) x y hxy hyn]
  simp only [mixCorr hd hc corrW, Int.cast_mul, Int.cast_add, Int.cast_ofNat,
    Int.cast_natCast, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  rw [mul_add, mul_add, mul_left_comm (d:R) 11, h1, h2, h3, mul_zero, add_zero, add_zero]

end FC

/- Divisibility of the weighted product -/

namespace FC

private theorem smallCast {R : Type*} [CommRing R] {e d : ℕ}
    (he : (4^7)^e + (3^7)^e = 2401*d) :
    ((4:R)^7)^e + ((3:R)^7)^e = 2401 * (d:R) := by
  simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    using congrArg (fun t : ℕ => (t : R)) he

theorem denomCase {d : ℕ} (hd : 0 < d) (ho : Odd d) (hc : Nat.Coprime 297675 (11*d))
    (he : (4^7)^297675 + (3^7)^297675 = 2401*d) :
    let h := 7*(297675*(11*d))
    (Anti.N h : ℤ) ∣ Anti.B h (flagger d) * Anti.S h (flagger d) := by
  let n := 297675*(11*d)
  intro h
  let R := ZMod (Anti.N h)
  have hh : 0 < h := by unfold h; omega
  have hn : Odd n := (show Odd 297675 from ⟨148837,rfl⟩).mul
    ((show Odd 11 from ⟨5,rfl⟩).mul ho)
  have hN : ((3:R)^7)^n + ((4:R)^7)^n = 0 := by
    rw [← pow_mul, ← pow_mul, add_comm]
    have hz : ((4^h + 3^h : ℕ) : R) = 0 := ZMod.natCast_self (Anti.N h)
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at hz
    exact hz
  have hab : (49:R) ∣ (3:R)^7 + (4:R)^7 := ⟨379, by ring⟩
  obtain ⟨ha,hb⟩ := baseUnits hh
  obtain ⟨x,y,hax,hby,hxy,hyn,hx,hy⟩ := roots ha hb hn hN hab
  have hz := longProd hd hc ((3:R)^7) ((4:R)^7) x y hby (smallCast he) hxy hyn hx hy
  obtain ⟨hf,hg⟩ := fc_eval d x y hax hby
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (Anti.N h)).mp
  rw [Int.cast_mul, mul_comm]
  apply (ha.mul hb).mul_left_cancel
  rw [mul_zero, mul_mul_mul_comm, hf, hg, mul_mul_mul_comm, hz, mul_zero]

end FC

/- Refutation of the frozen statement -/

theorem Conjectures.Cuts.Refute54a7500adf96c4edeef54e32 : ¬ (by
  classical
  exact ( let U : ℕ → Finset ℕ → ℕ → Finset ℕ := fun n s i => (Finset.range n).filter (fun j => (i + j) % n ∈ s); let F : ℕ → Finset ℕ → ℕ → ℕ := fun n s i => (U n s i).sum (fun t => 2 ^ t * 3 ^ ((U n s i).filter (fun j => t < j)).card); let D : ℕ → Finset ℕ → ℕ := fun n s => 2 ^ n - 3 ^ s.card; 
    let Good : ℕ → Finset ℕ → Prop := fun n s =>
      0 < n ∧ s ⊆ Finset.range n ∧ 0 < s.card ∧ 3 ^ s.card < 2 ^ n ∧
      ∀ h : ℕ, 0 < h → h < n → ∃ i : ℕ, i < n ∧ ¬ (i ∈ s ↔ (i+h) % n ∈ s);
    
    let B : ℕ → Finset ℕ → Finset ℕ → ℕ := fun n s J =>
      ∑ i ∈ Finset.range n, if ∀ t ∈ J, (i+t) % n ∈ s then F n s i else 0;
    let Test : ℕ → Finset ℕ → ℕ → ℕ → Prop := fun n s k b =>
      ∀ J : Finset ℕ, J ⊆ Finset.range n → J.card ≤ k → D n s ∣ b * B n s J;
    
    ∀ (n : ℕ) (s : Finset ℕ), Good n s → ¬ D n s ∣ F n s 0 → ¬ Test n s 1 1)) := by
  intro hall
  obtain ⟨d,hd,ho,hc,he⟩ := FC.chooseD
  let h := 7*(297675*(11*d))
  let a := FC.flagger d
  have hh : 0 < h := by unfold h; omega
  have htot : Anti.offset h a ∣ 1 * (∑ i ∈ Finset.range (4*h), Anti.num h a i) := by
    apply (Anti.denom_total a hh 1).mpr
    rw [Nat.cast_one, mul_one]
    exact FC.denomCase hd ho hc he
  apply hall (4*h) (Anti.word h a)
    ⟨by omega, Anti.sub a, by rw [Anti.mass]; omega, Anti.good a hh, FC.primitive hd hc ho⟩
    (FC.nonint a hh)
  intro J _ hJ
  rcases Nat.eq_zero_or_pos J.card with hj|hj
  · have : J = ∅ := Finset.card_eq_zero.mp hj
    subst J
    simpa [Anti.offset, Anti.num, Rot26.D, Rot26.F, Rot26.U] using htot
  · obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp (show J.card = 1 by omega)
    simpa [Mirror.C, Anti.offset, Rot26.D, Rot26.F, Rot26.U] using
      Anti.all_of_total a hh 1 htot t
