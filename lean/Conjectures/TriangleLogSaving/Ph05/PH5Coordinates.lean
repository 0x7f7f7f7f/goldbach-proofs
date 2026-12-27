import Conjectures.TriangleLogSaving.Ph05.PH5Engine
import Conjectures.TriangleLogSaving.Ph05.PH5Foundations
import Conjectures.TriangleLogSaving.Ph05.PH5KeyCones
import Conjectures.TriangleLogSaving.Ph05.PH5Keys1
import Conjectures.TriangleLogSaving.Ph05.PH5Keys2
import Conjectures.TriangleLogSaving.Ph05.PH5Keys3
import Conjectures.TriangleLogSaving.Ph05.PH5Points
import Conjectures.TriangleLogSaving.Ph05.PH5Word01
import Conjectures.TriangleLogSaving.Ph05.PH5Word23

/- PH5Decode -/
section
/-!
A simultaneous check of 171 signed columns.  The summands are signed,
so we prove uniqueness by divisibility, starting at the low digit.
-/
namespace F.PH5Support.Coord
open Finset

def bitSign (m j : ℕ) : ℤ := if m.testBit j then -1 else 1

def lane (m : ℕ) : ℤ :=
  ((List.range 171).map fun j => (1099511627776 : ℤ)^j * bitSign m j).sum

def test (p : Fin 5) (x : ℕ) (a : ℕ → ℤ) (d : ℤ) : Prop :=
  d ≠ 0 ∧ |d| ≤ 33554432 ∧
    ((List.range 175).map fun i => a i * lane (mask p i)).sum = d * lane (em x)

instance (p : Fin 5) (x : ℕ) (a : ℕ → ℤ) (d : ℤ) : Decidable (test p x a d) := by
  unfold test
  infer_instance

theorem lane_eq (m : ℕ) :
    lane m = ∑ j ∈ D, (1099511627776 : ℤ)^j * bitSign m j := by
  rw [D, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
  rfl

theorem decode {n : ℕ} {f : ℕ → ℤ}
    (bd : ∀ j < n, |f j| < 1099511627776)
    (eq : ∑ j ∈ range n, (1099511627776 : ℤ)^j * f j = 0) :
    ∀ j < n, f j = 0 := by
  induction n generalizing f with
  | zero => intro j hj; omega
  | succ n ih =>
    let t := ∑ j ∈ range n, (1099511627776 : ℤ)^j * f (j+1)
    have e : 1099511627776 * t + f 0 = 0 := by
      rw [sum_range_succ'] at eq
      simp only [pow_zero, one_mul, pow_succ', mul_assoc, ← mul_sum] at eq
      exact eq
    have b := bd 0 (Nat.succ_pos n)
    rw [abs_lt] at b
    have z : f 0 = 0 :=
      Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
        (show (1099511627776 : ℤ) ∣ f 0 from ⟨-t,by omega⟩) (by omega)
    have tz : t = 0 := by omega
    rintro (_|j) hj
    · exact z
    exact ih (f := fun i => f (i+1)) (fun i hi => bd _ (Nat.succ_lt_succ hi))
      tz j (Nat.lt_of_succ_lt_succ hj)

theorem bit_bound (m j : ℕ) (a : ℤ) (ha : |a| ≤ 33554432) :
    |a * bitSign m j| ≤ 33554432 := by
  unfold bitSign
  split <;> simpa

theorem columns {p : Fin 5} {x : ℕ} {a : ℕ → ℤ} {d : ℤ}
    (ha : ∀ i, |a i| ≤ 33554432) (h : test p x a d) :
    ∀ j ∈ D, (∑ i ∈ range 175, a i * bitSign (mask p i) j) = d * bitSign (em x) j := by
  let f := fun j => (∑ i ∈ range 175, a i * bitSign (mask p i) j) - d * bitSign (em x) j
  have bd : ∀ j < 171, |f j| < 1099511627776 := by
    intro j _
    have t : |∑ i ∈ range 175, a i * bitSign (mask p i) j| ≤
        (range 175).card • (33554432 : ℤ) :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ (fun i _ =>
        bit_bound _ _ _ (ha i)))
    rw [card_range,nsmul_eq_mul] at t
    have r := bit_bound (em x) j d h.2.1
    rw [abs_le] at t r
    unfold f
    rw [abs_lt]
    omega
  have num : ∑ i ∈ range 175, a i * lane (mask p i) = d * lane (em x) := by
    rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range]
    exact h.2.2
  have eq : ∑ j ∈ range 171, (1099511627776 : ℤ)^j * f j = 0 := by
    simp only [lane_eq, mul_sum] at num
    rw [sum_comm] at num
    unfold f
    simp only [mul_sub, sum_sub_distrib, mul_sum]
    apply sub_eq_zero.mpr
    simpa only [D, mul_left_comm (1099511627776 ^ _ : ℤ)] using num
  exact fun j hj => sub_eq_zero.mp (decode bd eq j (mem_range.mp hj))

theorem linear (m : ℕ) (w : ℕ → ℝ) :
    lin (paint m) w = ∑ j ∈ D, (bitSign m j : ℝ) * w j := by
  apply sum_congr rfl
  intro j hj
  simp only [paint,mem_filter,hj,true_and,bitSign]
  split <;> simp

theorem verify {p : Fin 5} {x : ℕ} {a : ℕ → ℤ} {d : ℤ}
    (ha : ∀ i, |a i| ≤ 33554432) (h : test p x a d) (w : ℕ → ℝ) :
    ∑ i ∈ range 175, (a i : ℝ) * lin (row p i) w = (d : ℝ) * lin (paint (em x)) w := by
  simp only [row,linear,mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [← sum_mul]
  exact congrArg (fun t : ℝ => t * w j)
    (by exact_mod_cast columns ha h j hj)

end F.PH5Support.Coord
end

/- PH5Good -/
section
namespace F.PH5Support
open Finset
def keyWord (p : Fin 5) := ![keys0,keys1,keys2,keys3,keys4] p
def keyCount (p : Fin 5) : ℕ := ![6618,6570,7928,7826,633] p

def entry (p : Fin 5) (i : ℕ) : ℕ := (keyWord p >>> (52*i)) % 2^52
def field (a i : ℕ) : ℕ := (a >>> (13*i)) % 8192
def keySet (p : Fin 5) (i : ℕ) : Finset ℕ :=
  let a := entry p i
  {field a 0,field a 1,field a 2,field a 3}

def search (p : Fin 5) (a : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, l, _ => l
  | n+1,l,r =>
    if l < r then
      let m := (l+r)/2
      if entry p m < a then search p a n (m+1) r else search p a n l m
    else l

def keyNum (q : Finset ℕ) : ℕ :=
  (q.sort (· ≤ ·)).foldr (fun x z => (z <<< 13) + x) 0
def good (p : Fin 5) (q : Finset ℕ) : Bool :=
  let i := search p (keyNum q) 15 0 (keyCount p)
  decide (i < keyCount p) && decide (q = keySet p i)

theorem good_index {p : Fin 5} {q : Finset ℕ} (h : good p q = true) :
    ∃ i < keyCount p, q = keySet p i := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨_,h.1,h.2⟩

end F.PH5Support
end

/- PH5Words -/
section
namespace F.PH5Support
open Finset

def coordWord (p : Fin 5) (x : ℕ) : ℕ :=
  if p.val = 0 then coordWord0 x else
  if p.val = 1 then coordWord1 x else
  if p.val = 2 then coordWord2 x else
  if p.val = 3 then coordWord3 x else
  coordWord4 x

def denominator (p : Fin 5) (x : ℕ) : ℤ :=
  if p.val = 0 then denominator0 x else
  if p.val = 1 then denominator1 x else
  if p.val = 2 then denominator2 x else
  if p.val = 3 then denominator3 x else
  denominator4 x

def coef (p : Fin 5) (x i : ℕ) : ℤ :=
  (((coordWord p x >>> (26*i)) % 2^26 : ℕ) : ℤ) - 2^25

def extraRows : Finset ℕ :=
  {2,4,8,9,11,12,13,14,15,17,18,19,20,23,25,27,32,43,54,55,62,63,67,86,87,96,101,109,110,111,126,156,157,192,193,255,292,293,312,313,441,482,630,632,4692,4693}

def peerRows : Finset ℕ :=
  {2,4,8,9,13,14,15,17,18,19,20,23,25,27,32,54,55,62,63,67,86,87,96,101,109,110,111,126,156,157,192,193,255,292,293,312,313,482}

def peer (x : ℕ) : ℕ :=
  if x = 2 then 15 else
  if x = 4 then 63 else
  if x = 8 then 111 else
  if x = 9 then 32 else
  if x = 13 then 313 else
  if x = 14 then 96 else
  if x = 15 then 2 else
  if x = 17 then 62 else
  if x = 18 then 110 else
  if x = 19 then 109 else
  if x = 20 then 192 else
  if x = 23 then 25 else
  if x = 25 then 23 else
  if x = 27 then 101 else
  if x = 32 then 9 else
  if x = 54 then 255 else
  if x = 55 then 482 else
  if x = 62 then 17 else
  if x = 63 then 4 else
  if x = 67 then 126 else
  if x = 86 then 293 else
  if x = 87 then 156 else
  if x = 96 then 14 else
  if x = 101 then 27 else
  if x = 109 then 19 else
  if x = 110 then 18 else
  if x = 111 then 8 else
  if x = 126 then 67 else
  if x = 156 then 87 else
  if x = 157 then 312 else
  if x = 192 then 20 else
  if x = 193 then 292 else
  if x = 255 then 54 else
  if x = 292 then 193 else
  if x = 293 then 86 else
  if x = 312 then 157 else
  if x = 313 then 13 else
  if x = 482 then 55 else
  0

def peerPivot (x : ℕ) : ℕ :=
  if x = 2 then 128 else
  if x = 4 then 148 else
  if x = 8 then 160 else
  if x = 9 then 113 else
  if x = 13 then 137 else
  if x = 14 then 161 else
  if x = 15 then 128 else
  if x = 17 then 140 else
  if x = 18 then 160 else
  if x = 19 then 160 else
  if x = 20 then 139 else
  if x = 23 then 122 else
  if x = 25 then 122 else
  if x = 27 then 115 else
  if x = 32 then 113 else
  if x = 54 then 123 else
  if x = 55 then 154 else
  if x = 62 then 140 else
  if x = 63 then 148 else
  if x = 67 then 162 else
  if x = 86 then 119 else
  if x = 87 then 132 else
  if x = 96 then 161 else
  if x = 101 then 115 else
  if x = 109 then 160 else
  if x = 110 then 160 else
  if x = 111 then 160 else
  if x = 126 then 162 else
  if x = 156 then 132 else
  if x = 157 then 167 else
  if x = 192 then 139 else
  if x = 193 then 166 else
  if x = 255 then 123 else
  if x = 292 then 166 else
  if x = 293 then 119 else
  if x = 312 then 167 else
  if x = 313 then 137 else
  if x = 482 then 154 else
  0

end F.PH5Support
end

/- PH5Coord -/
section
/-! Five fixed matrices and the primitive coordinate representations of
all the extra rows. The digits have width 26 in the coefficient table
and width 40 in the signed matrix products. -/
namespace F.PH5Support
open Finset

theorem coef_bound (p : Fin 5) (x i : ℕ) : |coef p x i| ≤ 33554432 := by
  have h := Nat.mod_lt (coordWord p x >>> (26*i)) (by decide : 0 < 2^26)
  rw [abs_le, coef]
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
theorem coord_checked (p : Fin 5) : ∀ x ∈ extraRows,
    Coord.test p x (coef p x) (denominator p x) := by
  fin_cases p <;> decide +kernel

theorem coordinates (p : Fin 5) : Coordinates p extraRows (coef p) := by
  intro x hx
  have h := coord_checked p x hx
  exact ⟨denominator p x,h.1,Coord.verify (coef_bound p x) h⟩

theorem coordinates_of_subset (p : Fin 5) {q : Finset ℕ} (hq : q ⊆ extraRows) :
    Coordinates p q (coef p) := fun x hx => coordinates p x (hq hx)

theorem denominator_ne (p : Fin 5) {x : ℕ} (hx : x ∈ extraRows) :
    denominator p x ≠ 0 := (coord_checked p x hx).1

theorem peer_info : ∀ x ∈ peerRows, peer x ∈ peerRows ∧ peer (peer x) = x ∧
    peerPivot (peer x) = peerPivot x ∧ peerPivot x ∈ range 175 ∧
    x ∈ extraRows := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 80000000 in
theorem peer_coordinates (p : Fin 5) : ∀ x ∈ peerRows, ∀ i ∈ range 175,
    20 * (denominator p (peer x) * coef p x i +
      denominator p x * coef p (peer x) i) =
    denominator p x * denominator p (peer x) *
      ((if i < 26 then 1 else 0) + (if i = peerPivot x then 20 else 0)) := by
  fin_cases p <;> decide +kernel

theorem peer_transfer {p : Fin 5} {x : ℕ} {y : ℕ → ℝ}
    (hx : x ∈ peerRows) (ht : ∑ i ∈ range 26, y i = 0)
    (hz : ∑ i ∈ range 175, (coef p (peer x) i : ℝ) * y i = 0) :
    ∑ i ∈ range 175, (coef p x i : ℝ) * y i -
        (denominator p x : ℝ) * y (peerPivot x) = 0 := by
  have hp := (peer_info x hx).2.2.2.1
  have hn : (denominator p (peer x) : ℝ) ≠ 0 := by
    exact_mod_cast denominator_ne p (peer_info _ (peer_info x hx).1).2.2.2.2
  have big : ∑ i ∈ range 175, (if i < 26 then y i else 0) = 0 := by
    rw [← sum_filter, show (range 175).filter (fun i => i < 26) = range 26 by
      ext i; simp; omega]
    exact ht
  have piv : ∑ i ∈ range 175, (if i = peerPivot x then y i else 0) =
      y (peerPivot x) := by simp [hp]
  let d := (denominator p x : ℝ)
  let e := (denominator p (peer x) : ℝ)
  have q : ∑ i ∈ range 175,
      20 * (e * ((coef p x i : ℝ) * y i) + d * ((coef p (peer x) i : ℝ) * y i)) =
      ∑ i ∈ range 175, d * e * ((if i < 26 then y i else 0) +
        20 * (if i = peerPivot x then y i else 0)) := by
    apply sum_congr rfl
    intro i hi
    have h := congrArg (fun t : ℤ => (t : ℝ)) (peer_coordinates p x hx i hi)
    simp only [Int.cast_mul, Int.cast_add, apply_ite Int.cast, Int.cast_ofNat,
      Int.cast_zero, Int.cast_one] at h
    unfold d e
    rw [← mul_assoc e, ← mul_assoc (denominator p x : ℝ) (coef p (peer x) i : ℝ),
      ← add_mul, ← mul_assoc, h, mul_assoc]
    split_ifs <;> ring
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, hz,
    ← mul_sum, sum_add_distrib, ← mul_sum, big, piv] at q
  apply mul_left_cancel₀ (show 20 * e ≠ 0 from mul_ne_zero (by norm_num) hn)
  unfold d e at q
  unfold e
  linear_combination q

theorem peer_zero {p : Fin 5} {x : ℕ} {y : ℕ → ℝ}
    (hx : x ∈ peerRows) (ht : ∑ i ∈ range 26, y i = 0)
    (hz : ∑ i ∈ range 175, (coef p (peer x) i : ℝ) * y i = 0)
    (hp : y (peerPivot x) = 0) :
    ∑ i ∈ range 175, (coef p x i : ℝ) * y i = 0 := by
  simpa only [hp,mul_zero,sub_zero] using peer_transfer hx ht hz

end F.PH5Support
end

/- PH5Pivot -/
section
/-! Compressed field checks. The tags of paired rows are their pivots.
The five exceptional rows have distinct tags above the pivot range.
A zero tag means that the row is unavailable in this anchor system. -/
namespace F.PH5Support
open Finset

def avail (p : Fin 5) : List ℕ :=
  ([2,4,8,9,13,14,15,17,18,19,20,23,25,27,32,54,55,62,63,67,86,87,96,101,109,110,111,126,156,157,192,193,255,292,293,312,313,482] ++ [43,441,630,4692,4693]).filter
    fun x => decide (x ∉ (![[44,664], [631,442], [443,630], [665,43], [441,632]] p : List ℕ))

namespace Pivot

def table (p : Fin 5) : ℕ :=
  if p.val = 3 then 0x9a00000000000000000000000000000000000000000000000000000000000000000000000000000000ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089a700000000000000000000000000000000000077a60000000000000000000000000000000000000000000000000000000000000000000000007b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a68b00000000000000000000000000000000000000000000000000000000000000000000a7840000000000000000000000000000000000000000000000000000000000a20000000000000000000000000000a0a0a0000000000000007300000000a100000000000000008477000000000000000000000000000000000000a2000000948c0000000000009a7b000000000000000000000000000000000000000000710000000073007a007a00008ba0a08c0080a18900000071a00000009400800000 else
  if p.val = 4 then 0x9a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089a700000000000000000000000000000000000077a60000000000000000000000000000000000000000000000000000000000000000000000007b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a68b00000000000000000000000000000000000000000000000000000000000000000000a7840000000000000000000000000000000000000000000000000000000000a20000000000000000000000000000a0a0a0000000000000007300000000a100000000000000008477000000000000000000000000000000000000a2000000948c0000000000009a7b00000000000000000000ab00000000000000000000710000000073007a007a00008ba0a08c0080a18900000071a00000009400800000 else
  0x9a00000000000000000000000000000000000000000000000000000000000000000000000000000000ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089a700000000000000000000000000000000000077a60000000000000000000000000000000000000000000000000000000000000000000000007b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a68b00000000000000000000000000000000000000000000000000000000000000000000a7840000000000000000000000000000000000000000000000000000000000a20000000000000000000000000000a0a0a0000000000000007300000000a100000000000000008477000000000000000000000000000000000000a2000000948c0000000000009a7b00000000000000000000ab00000000000000000000710000000073007a007a00008ba0a08c0080a18900000071a00000009400800000

def tag (p : Fin 5) (x : ℕ) : ℕ :=
  if x < 512 then (table p >>> (8*x)) % 256 else
  if x = 630 then (if p.val = 2 then 0 else 173) else
  if x = 4692 then 174 else if x = 4693 then 175 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem tag_data : ∀ p : Fin 5,
    (∀ x ∈ List.range 512, tag p x ≠ 0 → x ∈ avail p) ∧
    (∀ x ∈ [630,4692,4693], tag p x ≠ 0 → x ∈ avail p) ∧
    (∀ x ∈ peerRows, tag p x = peerPivot x) ∧
    (∀ x ∈ avail p, x ∈ extraRows) := by
  decide +kernel

theorem available {p : Fin 5} {x : ℕ} (h : tag p x ≠ 0) : x ∈ avail p := by
  by_cases hs : x < 512
  · exact (tag_data p).1 x (List.mem_range.mpr hs) h
  refine (tag_data p).2.1 x ?_ h
  by_contra hx
  simp at hx
  exact h (by rw [tag,ite_eq_right hs,ite_eq_right hx.1,ite_eq_right hx.2.1,ite_eq_right hx.2.2])

def pass (a b c d : ℕ) : Bool :=
  a != 0 && b != 0 && c != 0 && d != 0 &&
    a != b && a != c && a != d && b != c && b != d && c != d

theorem valid {f : ℕ → ℕ} {a b c d : ℕ}
    (h : pass (f a) (f b) (f c) (f d) = true) :
    (∀ x ∈ ({a,b,c,d} : Finset ℕ), f x ≠ 0) ∧
    (∀ x ∈ ({a,b,c,d} : Finset ℕ), ∀ u ∈ ({a,b,c,d} : Finset ℕ), f x = f u → x = u) := by
  simp only [pass,Bool.and_eq_true,bne_iff_ne] at h
  simp only [mem_insert,mem_singleton]
  grind

def probe (p : Fin 5) (a : ℕ) : Bool :=
  pass (tag p (field a 0)) (tag p (field a 1))
    (tag p (field a 2)) (tag p (field a 3))

def batch (p : Fin 5) : Bool :=
  (List.range (keyCount p)).all fun i => probe p (entry p i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem batch0 : batch 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem batch1 : batch 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem batch2 : batch 2 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem batch3 : batch 3 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem batch4 : batch 4 = true := by decide +kernel

theorem checked (p : Fin 5) : batch p = true := by
  fin_cases p
  · exact batch0
  · exact batch1
  · exact batch2
  · exact batch3
  · exact batch4

theorem sound {p : Fin 5} {i : ℕ} (hi : i < keyCount p) :
    (∀ x ∈ keySet p i, tag p x ≠ 0) ∧
    (∀ x ∈ keySet p i, ∀ u ∈ keySet p i, tag p x = tag p u → x = u) := by
  have h := List.all_eq_true.mp (checked p) i (List.mem_range.mpr hi)
  exact valid (f := tag p) (a := field (entry p i) 0) (b := field (entry p i) 1)
    (c := field (entry p i) 2) (d := field (entry p i) 3) h

end Pivot

theorem extra_available {p : Fin 5} {i : ℕ} (hi : i < keyCount p) :
    ∀ x ∈ keySet p i, x ∈ avail p :=
  fun x hx => Pivot.available ((Pivot.sound hi).1 x hx)

theorem extra_subset {p : Fin 5} {i : ℕ} (hi : i < keyCount p) :
    keySet p i ⊆ extraRows :=
  fun x hx => (Pivot.tag_data p).2.2.2 x (extra_available hi x hx)

theorem unique_pivot {p : Fin 5} {i : ℕ} (hi : i < keyCount p) :
    ∀ x ∈ keySet p i, ∀ u ∈ keySet p i,
      x ∈ peerRows → u ∈ peerRows → peerPivot x = peerPivot u → x = u := by
  intro x hx u hu hxp hup e
  exact (Pivot.sound hi).2 x hx u hu
    (((Pivot.tag_data p).2.2.1 x hxp).trans (e.trans ((Pivot.tag_data p).2.2.1 u hup).symm))

end F.PH5Support
end

/- PH5Extend -/
section
/-! A pivot can be used by at most one selected row.  Append a copy of
each of the 17 possible columns, corrected for its reversed row. -/
namespace F.PH5Support
open Finset

def peerList : List ℕ :=
  [113,115,119,122,123,128,132,137,139,140,148,154,160,161,162,166,167]

def extBase (i : ℕ) : ℕ :=
  if i < 175 then i else (peerList[i-175]?).getD 0

def extCoef (p : Fin 5) (x i : ℕ) : ℤ :=
  coef p x (extBase i) -
    if 175 ≤ i ∧ x ∈ peerRows ∧ peerPivot x = extBase i then denominator p x else 0

def rep (x : ℕ) := if x ∈ peerRows then min x (peer x) else x

theorem ext_bound (p : Fin 5) (x i : ℕ) : |extCoef p x i| ≤ 2^26 := by
  have b := coef_bound p x (extBase i)
  unfold extCoef
  split
  · rename_i h
    have d := (coord_checked p x (peer_info x h.2.1).2.2.2.2).2.1
    rw [abs_le] at b d ⊢
    omega
  rw [sub_zero]
  exact b.trans (by decide)

theorem rep_extra {x : ℕ} (hx : x ∈ extraRows) : rep x ∈ extraRows := by
  unfold rep
  split
  · rename_i hm
    rcases le_total x (peer x) with h|h
    · rwa [min_eq_left h]
    rw [min_eq_right h]
    exact (peer_info _ (peer_info x hm).1).2.2.2.2
  exact hx

def UniquePivot (q : Finset ℕ) : Prop :=
  ∀ x ∈ q, ∀ u ∈ q, x ∈ peerRows → u ∈ peerRows → peerPivot x = peerPivot u → x = u

def reversedAt (q : Finset ℕ) (j : ℕ) : Prop :=
  ∃ u ∈ q, u ∈ peerRows ∧ peer u < u ∧ peerPivot u = j

instance (q : Finset ℕ) (j : ℕ) : Decidable (reversedAt q j) := by
  unfold reversedAt
  infer_instance

def liftCol (q : Finset ℕ) (j : ℕ) :=
  if reversedAt q j then 175 + peerList.idxOf j else j

theorem pivot_data : ∀ x ∈ peerRows, peerList.idxOf (peerPivot x) < 17 ∧
    extBase (175 + peerList.idxOf (peerPivot x)) = peerPivot x := by decide +kernel

theorem liftCol_lt (q : Finset ℕ) {j : ℕ} (hj : j < 175) : liftCol q j < 192 := by
  rw [liftCol]
  split
  · rename_i h
    obtain ⟨x,_,hx,_,rfl⟩ := h
    have := (pivot_data x hx).1
    omega
  omega

theorem base_lift (q : Finset ℕ) {j : ℕ} (hj : j < 175) : extBase (liftCol q j) = j := by
  rw [liftCol]
  split
  · rename_i h
    obtain ⟨x,_,hx,_,rfl⟩ := h
    exact (pivot_data x hx).2
  exact ite_eq_left hj

theorem lift_inj (q : Finset ℕ) {i j : ℕ} (hi : i < 175) (hj : j < 175)
    (h : liftCol q i = liftCol q j) : i = j :=
  (base_lift q hi).symm.trans ((congrArg extBase h).trans (base_lift q hj))

theorem high_iff (q : Finset ℕ) {j : ℕ} (hj : j < 175) :
    175 ≤ liftCol q j ↔ reversedAt q j := by
  rw [liftCol]
  split
  · rename_i h
    exact iff_of_true (by omega) h
  rename_i h
  exact iff_of_false (not_le.mpr hj) h

theorem ext_lift (p : Fin 5) (x : ℕ) (q : Finset ℕ) {j : ℕ} (hj : j < 175) :
    extCoef p x (liftCol q j) = coef p x j -
      if reversedAt q j ∧ x ∈ peerRows ∧ peerPivot x = j then denominator p x else 0 := by
  simp only [extCoef, base_lift q hj, high_iff q hj]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem extend_zero {p : Fin 5} {q : Finset ℕ} {x : ℕ} {y : ℕ → ℝ}
    (hu : UniquePivot q) (hx : x ∈ q) (ht : ∑ i ∈ range 26, y i = 0)
    (hz : ∑ i ∈ range 175, (coef p x i : ℝ) * y i = 0) :
    ∑ i ∈ range 175, (extCoef p (rep x) (liftCol q i) : ℝ) * y i = 0 := by
  by_cases h : x ∈ peerRows ∧ peer x < x
  · obtain ⟨hp,lt⟩ := h
    have hr : rep x = peer x := by simp only [rep,ite_eq_left hp,min_eq_right lt.le]
    obtain ⟨hu',hback,hpivot,_,_⟩ := peer_info x hp
    have hb := congrArg (fun u => ∑ i ∈ range 175, (coef p u i : ℝ) * y i) hback
    have hf := peer_transfer (p := p) (x := peer x) (y := y) hu' ht (hb.trans hz)
    have single : ∑ i ∈ range 175, (if i = peerPivot (peer x) then y i else 0) =
        y (peerPivot (peer x)) := by
      have hm := (peer_info _ hu').2.2.2.1
      simp [hm]
    rw [hr]
    rw [← single, mul_sum, ← sum_sub_distrib] at hf
    refine Eq.trans (sum_congr rfl ?_) hf
    intro i hi
    rw [ext_lift p _ _ (mem_range.mp hi)]
    by_cases e : i = peerPivot (peer x)
    · have hr' : reversedAt q i := ⟨x,hx,hp,lt,hpivot.symm.trans e.symm⟩
      have he : reversedAt q i ∧ peer x ∈ peerRows ∧ peerPivot (peer x) = i :=
        ⟨hr',hu',e.symm⟩
      rw [ite_eq_left he, ite_eq_left e, Int.cast_sub, sub_mul]
    have hn : ¬(reversedAt q i ∧ peer x ∈ peerRows ∧ peerPivot (peer x) = i) :=
      fun f => e f.2.2.symm
    rw [ite_eq_right hn, ite_eq_right e, sub_zero, mul_zero, sub_zero]
  have hr : rep x = x := by
    unfold rep
    split
    · rename_i hm
      exact min_eq_left (le_of_not_gt fun v => h ⟨hm,v⟩)
    rfl
  rw [hr]
  refine Eq.trans (sum_congr rfl ?_) hz
  intro i hi
  have no : ¬(reversedAt q i ∧ x ∈ peerRows ∧ peerPivot x = i) := by
    rintro ⟨⟨u,he,hm,lt,eq⟩,hp,e⟩
    have ux := hu u he x hx hm hp (eq.trans e.symm)
    exact h ⟨hp,ux ▸ lt⟩
  rw [ext_lift p _ _ (mem_range.mp hi), ite_eq_right no, sub_zero]

end F.PH5Support
end

/- PH5Card -/
section
namespace F.PH5Support
open Finset

theorem Pivot.pass_card {f : ℕ → ℕ} {a b c d : ℕ}
    (h : Pivot.pass (f a) (f b) (f c) (f d) = true) :
    ({a,b,c,d} : Finset ℕ).card = 4 := by
  simp only [Pivot.pass,Bool.and_eq_true,bne_iff_ne] at h
  have ha : a ∉ ({b,c,d} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton]
    grind
  have hb : b ∉ ({c,d} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton]
    grind
  have hc : c ≠ d := by grind
  rw [card_insert_of_notMem ha,card_insert_of_notMem hb,card_pair hc]

theorem key_card {p : Fin 5} {i : ℕ} (hi : i < keyCount p) :
    (keySet p i).card = 4 := by
  have h := List.all_eq_true.mp (Pivot.checked p) i (List.mem_range.mpr hi)
  exact Pivot.pass_card (f := Pivot.tag p) (a := field (entry p i) 0)
    (b := field (entry p i) 1) (c := field (entry p i) 2) (d := field (entry p i) 3) h

theorem not_both {p : Fin 5} {i : ℕ} (hi : i < keyCount p)
    (hx : 86 ∈ keySet p i) (hy : 293 ∈ keySet p i) : False :=
  (by decide : (86 : ℕ) ≠ 293)
    (unique_pivot hi 86 hx 293 hy (by decide +kernel) (by decide +kernel) (by decide +kernel))

end F.PH5Support
end

/- PH5OrientProof -/
section
/-! The direction word stores the chosen orientation of each duplicated
column. Bitwise union retains the intended meaning even for a set with
several rows sharing one pivot. -/
namespace F.PH5Support
open Finset

def rowFlag (x : ℕ) : ℕ :=
  if x ∈ peerRows ∧ peer x < x then 2^(peerList.idxOf (peerPivot x)) else 0

def orient (q : Finset ℕ) : ℕ := q.fold (· ||| ·) 0 rowFlag

theorem rowFlag_bit (x j : ℕ) : (rowFlag x).testBit j = true ↔
    x ∈ peerRows ∧ peer x < x ∧ peerList.idxOf (peerPivot x) = j := by
  by_cases h : x ∈ peerRows ∧ peer x < x
  · rw [rowFlag,ite_eq_left h,Nat.testBit_two_pow,decide_eq_true_eq]
    exact ⟨fun e => ⟨h.1,h.2,e⟩,fun e => e.2.2⟩
  rw [rowFlag,ite_eq_right h]
  constructor
  · simp
  exact fun e => (h ⟨e.1,e.2.1⟩).elim

theorem orient_bit (q : Finset ℕ) (j : ℕ) : (orient q).testBit j = true ↔
    ∃ x ∈ q, x ∈ peerRows ∧ peer x < x ∧ peerList.idxOf (peerPivot x) = j := by
  induction q using Finset.induction_on with
  | empty => simp [orient]
  | @insert x q hx ih =>
    rw [orient,fold_insert hx,← orient,Nat.testBit_or,Bool.or_eq_true,rowFlag_bit,ih]
    constructor
    · rintro (he|⟨u,hu,he⟩)
      · exact ⟨x,mem_insert_self _ _,he⟩
      exact ⟨u,mem_insert_of_mem hu,he⟩
    rintro ⟨u,hu,he⟩
    rcases mem_insert.mp hu with h|h
    · subst u
      exact .inl he
    exact .inr ⟨u,h,he⟩

theorem orient_at (q : Finset ℕ) (i : ℕ) :
    (orient q).testBit (peerList.idxOf i) = true ↔ reversedAt q i := by
  rw [orient_bit]
  constructor
  · rintro ⟨x,hx,hp,hl,hk⟩
    have h : peerPivot x ∈ peerList := List.idxOf_lt_length_iff.mp (pivot_data x hp).1
    exact ⟨x,hx,hp,hl,(List.idxOf_inj h).mp hk⟩
  rintro ⟨x,hx,hp,hl,hk⟩
  exact ⟨x,hx,hp,hl,congrArg (fun u => peerList.idxOf u) hk⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem axis_link : ∀ i ∈ range 175, Batch.twin i < 175 ∨
    Batch.twin i = 175 + peerList.idxOf i := by decide +kernel

theorem accept_lift (q : Finset ℕ) {i : ℕ} (hi : i < 175) :
    Batch.accept (orient q) (liftCol q i) = true := by
  by_cases h : reversedAt q i
  · have ht : ¬175 + peerList.idxOf i < 175 := by omega
    rw [liftCol,ite_eq_left h,Batch.accept,ite_eq_right ht,Nat.add_sub_cancel_left]
    exact (orient_at q i).mpr h
  rw [liftCol,ite_eq_right h,Batch.accept,ite_eq_left hi,Bool.or_eq_true]
  rcases axis_link i (mem_range.mpr hi) with ht|ht
  · exact .inl (decide_eq_true ht)
  right
  have hn : (orient q).testBit (peerList.idxOf i) ≠ true := mt (orient_at q i).mp h
  rw [ht,Nat.add_sub_cancel_left]
  simpa using hn

theorem rep_data : ∀ x ∈ peerRows, rep x ∈ peerRows ∧
    peerPivot (rep x) = peerPivot x ∧ rep (rep x) = rep x ∧ 26 ≤ peerPivot x := by
  decide +kernel

theorem rep_mem_iff (x : ℕ) : rep x ∈ peerRows ↔ x ∈ peerRows := by
  by_cases h : x ∈ peerRows
  · exact iff_of_true (rep_data _ h).1 h
  rw [rep,ite_eq_right h]

theorem rep_idem (x : ℕ) : rep (rep x) = rep x := by
  by_cases h : x ∈ peerRows
  · exact (rep_data _ h).2.2.1
  have e : rep x = x := ite_eq_right h
  rw [e]
  exact e

theorem rep_inj {q : Finset ℕ} (h : UniquePivot q) :
    Set.InjOn rep (↑q : Set ℕ) := by
  intro x hx u hu e
  have ht : x ∈ peerRows ↔ u ∈ peerRows :=
    (rep_mem_iff x).symm.trans (by rw [e,rep_mem_iff])
  by_cases hp : x ∈ peerRows
  · have hv := ht.mp hp
    exact h x hx u hu hp hv (((rep_data x hp).2.1.symm.trans
      (congrArg peerPivot e)).trans (rep_data u hv).2.1)
  have hn : u ∉ peerRows := mt ht.mpr hp
  exact (show rep x = x from ite_eq_right hp).symm.trans
    (e.trans (show rep u = u from ite_eq_right hn))

theorem lift_small (q : Finset ℕ) {i : ℕ} (hi : i < 26) : liftCol q i = i := by
  have no : ¬reversedAt q i := by
    rintro ⟨x,_,hp,_,rfl⟩
    exact (not_lt.mpr (rep_data x hp).2.2.2) hi
  exact ite_eq_right no

theorem lift_small_iff (q : Finset ℕ) (i : ℕ) : liftCol q i < 26 ↔ i < 26 := by
  constructor
  · intro h
    unfold liftCol at h
    split at h <;> omega
  intro h
  rwa [lift_small q h]

theorem extend_image_zero {p : Fin 5} {n x : ℕ} {y : ℕ → ℝ}
    (hi : n < keyCount p) (hx : x ∈ (keySet p n).image rep)
    (ht : ∑ i ∈ range 26, y i = 0)
    (h0 : ∀ x ∈ keySet p n, ∑ i ∈ range 175, (coef p x i : ℝ) * y i = 0) :
    ∑ i ∈ range 175, (extCoef p x (liftCol (keySet p n) i) : ℝ) * y i = 0 := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  exact extend_zero (p := p) (q := keySet p n) (x := u) (unique_pivot hi) hu ht (h0 u hu)

end F.PH5Support
end
