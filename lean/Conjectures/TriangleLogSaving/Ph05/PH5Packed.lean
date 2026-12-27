import Mathlib
import Conjectures.TriangleLogSaving.Ph05.PH5Engine

/- PH5Packed -/
section
/-!
Each column occupies w bits. The two biases differ by exactly one in
each column, so a change in the high bit detects a zero signed digit.
All arguments about carries are over the ordinary natural numbers.
-/
namespace F.PH5Support.Packed
open Finset

def pack (w n : ℕ) (x : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range n, (2 : ℤ)^(w*i) * x i

def rep (w n : ℕ) := (2^(w*n) - 1) / (2^w - 1)
def low (w n : ℕ) := rep w n * 2^(w-1)
def mid (w n : ℕ) := rep w n * (2^(w-1)-1)
def hi (w i : ℕ) := 2^(w*i+(w-1))
def diff (w n : ℕ) (v : ℤ) : ℕ :=
  ((v + low w n).toNat ^^^ (v + mid w n).toNat) &&& low w n

theorem pack_add (w n : ℕ) (x y : ℕ → ℤ) :
    pack w n (fun i => x i + y i) = pack w n x + pack w n y := by
  simp [pack,mul_add,sum_add_distrib]

theorem pack_sub (w n : ℕ) (x y : ℕ → ℤ) :
    pack w n (fun i => x i - y i) = pack w n x - pack w n y := by
  simp [pack,mul_sub,sum_sub_distrib]

theorem pack_mul (w n : ℕ) (a : ℤ) (x : ℕ → ℤ) :
    pack w n (fun i => a * x i) = a * pack w n x := by
  unfold pack
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem pack_congr {w n : ℕ} {x y : ℕ → ℤ} (h : ∀ i < n, x i = y i) :
    pack w n x = pack w n y := by
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

private def parts (w n : ℕ) (x : ℕ → ℕ) := ∑ i ∈ range n, 2^(w*i) * x i

private theorem parts_lt (w n : ℕ) (x : ℕ → ℕ) (h : ∀ j < n, x j < 2^w) :
    parts w n x < 2^(w*n) := by
  induction n with
  | zero => simp [parts]
  | succ n ih =>
    have h₁ := ih (fun j hj => h j (by omega))
    have h₂ := Nat.mul_le_mul_left (2^(w*n)) (Nat.succ_le_of_lt (h n (by omega)))
    rw [Nat.mul_succ] at h₂
    rw [parts,sum_range_succ,← parts,Nat.mul_succ w n,pow_add]
    omega

private theorem digit (w n : ℕ) (x : ℕ → ℕ) (h : ∀ j < n, x j < 2^w)
    (i : ℕ) (hi : i < n) :
    ((parts w n x >>> (w*i)) % 2^w) = x i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h₁ := fun j (hj : j < n) => h j (by omega)
    rw [parts,sum_range_succ,← parts]
    by_cases q : i < n
    · have dvd : 2^(w*i)*2^w ∣ (2:ℕ)^(w*n) := by
        rw [← pow_add, ← Nat.mul_succ]
        exact pow_dvd_pow _ (Nat.mul_le_mul_left w q)
      rw [Nat.shiftRight_eq_div_pow,← Nat.mod_mul_right_div_self,
        Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dvd _),add_zero,Nat.mod_mod,
        Nat.mod_mul_right_div_self,← Nat.shiftRight_eq_div_pow]
      exact ih h₁ q
    · have he : i = n := by omega
      subst i
      rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt (parts_lt w n x h₁),zero_add,Nat.mod_eq_of_lt (h n (by omega))]

theorem rep_eq {w : ℕ} (hw : 0 < w) (n : ℕ) :
    rep w n = ∑ i ∈ range n, 2^(w*i) := by
  have ht : (2:ℕ) ≤ 2^w := Nat.one_lt_two_pow (by omega)
  simp only [pow_mul, Nat.geomSum_eq ht,rep]

private theorem shifted {w n : ℕ} (hw : 0 < w) (x : ℕ → ℤ) (b : ℕ)
    (h : ∀ i < n, 0 ≤ x i + (b:ℤ)) :
    (pack w n x + (rep w n * b : ℕ)).toNat =
      parts w n (fun i => (x i + (b:ℤ)).toNat) := by
  have he : pack w n x + (rep w n * b : ℕ) =
      (parts w n (fun i => (x i + (b:ℤ)).toNat) : ℤ) := by
    rw [pack,rep_eq hw,Finset.sum_mul,parts,Nat.cast_sum,Nat.cast_sum,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      Int.toNat_of_nonneg (h i (mem_range.mp hi)),mul_add]
  rw [he,Int.toNat_natCast]

private theorem flag {w n i : ℕ} (hw : 0 < w) (hi : i < n)
    (x : ℕ → ℤ) (b : ℕ)
    (h : ∀ j < n, 0 ≤ x j + (b:ℤ) ∧ x j + (b:ℤ) < (2:ℤ)^w) :
    (pack w n x + (rep w n * b : ℕ)).toNat.testBit (w*i+(w-1)) =
      (x i + (b:ℤ)).toNat.testBit (w-1) := by
  have hh (j : ℕ) (hj : j < n) : (x j + (b:ℤ)).toNat < 2^w := by
    have hx := (h j hj).2
    have hb : ((x j + (b:ℤ)).toNat : ℤ) < (2:ℤ)^w := by
      rw [Int.toNat_of_nonneg (h j hj).1]
      exact hx
    exact_mod_cast hb
  rw [shifted hw _ _ (fun j hj => (h j hj).1)]
  have hd := congrArg (fun t : ℕ => t.testBit (w-1)) (digit w n _ hh i hi)
  simpa only [Nat.testBit_mod_two_pow, decide_eq_true (show w-1 < w by omega),
    Bool.true_and,Nat.testBit_shiftRight] using hd

theorem low_bit {w n i : ℕ} (hw : 0 < w) (hidx : i < n) :
    (low w n).testBit (w*i+(w-1)) = true := by
  have he : (2:ℕ)^(w-1) < 2^w := Nat.pow_lt_pow_right (by decide) (by omega)
  have h := flag hw hidx (fun _ => 0) (2^(w-1)) (by
    intro j hj
    rw [zero_add]
    exact ⟨by positivity,by exact_mod_cast he⟩)
  simpa only [low,pack,mul_zero,sum_const_zero,zero_add,Int.toNat_natCast,
    Nat.testBit_two_pow_self] using h

theorem zero_bit {w n i : ℕ} {x : ℕ → ℤ} (hw : 0 < w)
    (hb : ∀ j < n, |x j| < (2:ℤ)^(w-1)) (hidx : i < n) (hz : x i = 0) :
    (diff w n (pack w n x)).testBit (w*i+(w-1)) = true := by
  have hpow : (2:ℤ)^w = (2:ℤ)^(w-1)*2 := by
    rw [← pow_succ, Nat.sub_add_cancel hw]
  have hl := flag hw hidx x (2^(w-1)) (by
    intro j hj
    have h := abs_lt.mp (hb j hj)
    push_cast
    rw [hpow]
    omega)
  have hm := flag hw hidx x (2^(w-1)-1) (by
    intro j hj
    have h := abs_lt.mp (hb j hj)
    rw [Nat.cast_sub (show 1 ≤ (2:ℕ)^(w-1) by exact Nat.two_pow_pos _),
      Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,hpow]
    omega)
  rw [diff,Nat.testBit_and,Nat.testBit_xor,low_bit hw hidx,low,mid,hl,hm,hz]
  simp only [zero_add,Int.toNat_natCast]
  simp

theorem nonzero {w n i : ℕ} {x : ℕ → ℤ} (hw : 0 < w)
    (hb : ∀ j < n, |x j| < (2:ℤ)^(w-1)) (hidx : i < n)
    (h : (diff w n (pack w n x)).testBit (w*i+(w-1)) = false) : x i ≠ 0 := by
  intro hz
  rw [zero_bit hw hb hidx hz] at h
  contradiction

theorem nonzero_except {w n i : ℕ} {x : ℕ → ℤ} {skip : ℕ} (hw : 0 < w)
    (hb : ∀ j < n, |x j| < (2:ℤ)^(w-1)) (hidx : i < n)
    (h : diff w n (pack w n x) = skip)
    (hok : skip.testBit (w*i+(w-1)) = false) : x i ≠ 0 := by
  exact nonzero hw hb hidx (h.symm ▸ hok)

theorem hi_off {w i j : ℕ} (hw : 0 < w) (hne : j ≠ i) :
    (hi w j).testBit (w*i+(w-1)) = false := by
  apply Nat.testBit_two_pow_of_ne
  intro h
  exact hne (Nat.eq_of_mul_eq_mul_left hw (Nat.add_right_cancel h))

end F.PH5Support.Packed
end

/- PH5Det -/
section
/-! Integer minors in column order, bounds and real elimination. -/
namespace F.PH5Support.Packed

def det2 (a b c d : ℤ) := a*d-b*c
def det3 (a b c d e f g h i : ℤ) :=
  (b*f-c*e)*g + (c*d-a*f)*h + (a*e-b*d)*i
def det4 (a b c d e f g h i j k l m n o p : ℤ) :=
  (-det3 b c d f g h j k l)*m + det3 a c d e g h i k l*n +
  (-det3 a b d e f h i j l)*o + det3 a b c e f g i j k*p

private theorem mul_bound {a b B C : ℤ} (ha : |a| ≤ B) (hb : |b| ≤ C) :
    |a*b| ≤ B*C := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem sum_bound {a b B C : ℤ} (ha : |a| ≤ B) (hb : |b| ≤ C) :
    |a+b| ≤ B+C := (abs_add_le _ _).trans (add_le_add ha hb)

private theorem sub_bound {a b B C : ℤ} (ha : |a| ≤ B) (hb : |b| ≤ C) :
    |a-b| ≤ B+C := by
  rw [sub_eq_add_neg]
  exact sum_bound ha (by simpa using hb)

private theorem neg_bound {a B : ℤ} (ha : |a| ≤ B) : |-a| ≤ B := by simpa using ha

theorem bound2 {a b c d B : ℤ}
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) (hd : |d| ≤ B) :
    |det2 a b c d| ≤ 2*B^2 := by
  have ht := sub_bound (mul_bound ha hd) (mul_bound hb hc)
  exact ht.trans (le_of_eq (by ring))

theorem pack_det2 (W N : ℕ) (a b : ℤ) (c d : ℕ → ℤ) :
    pack W N (fun u => det2 a b (c u) (d u)) =
      det2 a b (pack W N c) (pack W N d) := by
  simp only [det2,pack_sub,pack_mul]

set_option maxHeartbeats 3500000 in
theorem solve2 {a b c d : ℤ} {x y : ℝ}
    (ha : (a:ℝ)*x + (c:ℝ)*y = 0)
    (hb : (b:ℝ)*x + (d:ℝ)*y = 0)
    (hdet : det2 a b c d ≠ 0) : x = 0 ∧ y = 0 := by
  have hd0 : (det2 a b c d : ℝ) ≠ 0 := by exact_mod_cast hdet
  refine ⟨?_,?_⟩
  · apply mul_left_cancel₀ hd0
    rw [mul_zero]
    unfold det2
    push_cast
    linear_combination
      (d:ℝ) * ha
      - (c:ℝ) * hb
  · apply mul_left_cancel₀ hd0
    rw [mul_zero]
    unfold det2
    push_cast
    linear_combination
      - (b:ℝ) * ha
      + (a:ℝ) * hb

theorem bound3 {a b c d e f g h i B : ℤ}
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) (hd : |d| ≤ B) (he : |e| ≤ B) (hf : |f| ≤ B) (hg : |g| ≤ B) (hh : |h| ≤ B) (hi : |i| ≤ B) :
    |det3 a b c d e f g h i| ≤ 6*B^3 := by
  have ht := sum_bound
    (sum_bound (mul_bound (bound2 hb hc he hf) hg) (mul_bound (bound2 hc ha hf hd) hh))
    (mul_bound (bound2 ha hb hd he) hi)
  exact ht.trans (le_of_eq (by ring))

theorem pack_det3 (W N : ℕ) (a b c d e f : ℤ) (g h i : ℕ → ℤ) :
    pack W N (fun u => det3 a b c d e f (g u) (h u) (i u)) =
      det3 a b c d e f (pack W N g) (pack W N h) (pack W N i) := by
  simp only [det3,pack_add,pack_mul]

set_option maxHeartbeats 3500000 in
theorem solve3 {a b c d e f g h i : ℤ} {x y z : ℝ}
    (ha : (a:ℝ)*x + (d:ℝ)*y + (g:ℝ)*z = 0)
    (hb : (b:ℝ)*x + (e:ℝ)*y + (h:ℝ)*z = 0)
    (hc : (c:ℝ)*x + (f:ℝ)*y + (i:ℝ)*z = 0)
    (hdet : det3 a b c d e f g h i ≠ 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hd0 : (det3 a b c d e f g h i : ℝ) ≠ 0 := by exact_mod_cast hdet
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ hd0
    rw [mul_zero]
    unfold det3
    push_cast
    linear_combination
      ((e:ℝ)*(i:ℝ) - (f:ℝ)*(h:ℝ)) * ha
      - ((d:ℝ)*(i:ℝ) - (f:ℝ)*(g:ℝ)) * hb
      + ((d:ℝ)*(h:ℝ) - (e:ℝ)*(g:ℝ)) * hc
  · apply mul_left_cancel₀ hd0
    rw [mul_zero]
    unfold det3
    push_cast
    linear_combination
      - ((b:ℝ)*(i:ℝ) - (c:ℝ)*(h:ℝ)) * ha
      + ((a:ℝ)*(i:ℝ) - (c:ℝ)*(g:ℝ)) * hb
      - ((a:ℝ)*(h:ℝ) - (b:ℝ)*(g:ℝ)) * hc
  · apply mul_left_cancel₀ hd0
    rw [mul_zero]
    unfold det3
    push_cast
    linear_combination
      ((b:ℝ)*(f:ℝ) - (c:ℝ)*(e:ℝ)) * ha
      - ((a:ℝ)*(f:ℝ) - (c:ℝ)*(d:ℝ)) * hb
      + ((a:ℝ)*(e:ℝ) - (b:ℝ)*(d:ℝ)) * hc

theorem bound4 {a b c d e f g h i j k l m n o p B : ℤ}
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) (hd : |d| ≤ B) (he : |e| ≤ B) (hf : |f| ≤ B) (hg : |g| ≤ B) (hh : |h| ≤ B) (hi : |i| ≤ B) (hj : |j| ≤ B) (hk : |k| ≤ B) (hl : |l| ≤ B) (hm : |m| ≤ B) (hn : |n| ≤ B) (ho : |o| ≤ B) (hp : |p| ≤ B) :
    |det4 a b c d e f g h i j k l m n o p| ≤ 24*B^4 := by
  have ht := sum_bound
    (sum_bound
      (sum_bound
        (mul_bound (neg_bound (bound3 hb hc hd hf hg hh hj hk hl)) hm)
        (mul_bound (bound3 ha hc hd he hg hh hi hk hl) hn))
      (mul_bound (neg_bound (bound3 ha hb hd he hf hh hi hj hl)) ho))
    (mul_bound (bound3 ha hb hc he hf hg hi hj hk) hp)
  exact ht.trans (le_of_eq (by ring))

theorem pack_det4 (W N : ℕ) (a b c d e f g h i j k l : ℤ) (m n o p : ℕ → ℤ) :
    pack W N (fun u => det4 a b c d e f g h i j k l (m u) (n u) (o u) (p u)) =
      det4 a b c d e f g h i j k l (pack W N m) (pack W N n) (pack W N o) (pack W N p) := by
  simp only [det4,pack_add,pack_mul]

set_option maxHeartbeats 3500000 in
theorem solve4 {a b c d e f g h i j k l m n o p : ℤ} {x y z t : ℝ}
    (ha : (a:ℝ)*x + (e:ℝ)*y + (i:ℝ)*z + (m:ℝ)*t = 0)
    (hb : (b:ℝ)*x + (f:ℝ)*y + (j:ℝ)*z + (n:ℝ)*t = 0)
    (hc : (c:ℝ)*x + (g:ℝ)*y + (k:ℝ)*z + (o:ℝ)*t = 0)
    (hd : (d:ℝ)*x + (h:ℝ)*y + (l:ℝ)*z + (p:ℝ)*t = 0)
    (hdet : det4 a b c d e f g h i j k l m n o p ≠ 0) : x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0 := by
  have hd0 : (det4 a b c d e f g h i j k l m n o p : ℝ) ≠ 0 := by exact_mod_cast hdet
  refine ⟨?_,?_,?_,?_⟩
  · apply mul_left_cancel₀ hd0
    rw [mul_zero]
    unfold det4 det3
    push_cast
    linear_combination
      ((f:ℝ)*((k:ℝ)*(p:ℝ) - (l:ℝ)*(o:ℝ)) - (g:ℝ)*((j:ℝ)*(p:ℝ) - (l:ℝ)*(n:ℝ)) + (h:ℝ)*((j:ℝ)*(o:ℝ) - (k:ℝ)*(n:ℝ))) * ha
      - ((e:ℝ)*((k:ℝ)*(p:ℝ) - (l:ℝ)*(o:ℝ)) - (g:ℝ)*((i:ℝ)*(p:ℝ) - (l:ℝ)*(m:ℝ)) + (h:ℝ)*((i:ℝ)*(o:ℝ) - (k:ℝ)*(m:ℝ))) * hb
      + ((e:ℝ)*((j:ℝ)*(p:ℝ) - (l:ℝ)*(n:ℝ)) - (f:ℝ)*((i:ℝ)*(p:ℝ) - (l:ℝ)*(m:ℝ)) + (h:ℝ)*((i:ℝ)*(n:ℝ) - (j:ℝ)*(m:ℝ))) * hc
      - ((e:ℝ)*((j:ℝ)*(o:ℝ) - (k:ℝ)*(n:ℝ)) - (f:ℝ)*((i:ℝ)*(o:ℝ) - (k:ℝ)*(m:ℝ)) + (g:ℝ)*((i:ℝ)*(n:ℝ) - (j:ℝ)*(m:ℝ))) * hd
  · apply mul_left_cancel₀ hd0
    rw [mul_zero]
    unfold det4 det3
    push_cast
    linear_combination
      - ((b:ℝ)*((k:ℝ)*(p:ℝ) - (l:ℝ)*(o:ℝ)) - (c:ℝ)*((j:ℝ)*(p:ℝ) - (l:ℝ)*(n:ℝ)) + (d:ℝ)*((j:ℝ)*(o:ℝ) - (k:ℝ)*(n:ℝ))) * ha
      + ((a:ℝ)*((k:ℝ)*(p:ℝ) - (l:ℝ)*(o:ℝ)) - (c:ℝ)*((i:ℝ)*(p:ℝ) - (l:ℝ)*(m:ℝ)) + (d:ℝ)*((i:ℝ)*(o:ℝ) - (k:ℝ)*(m:ℝ))) * hb
      - ((a:ℝ)*((j:ℝ)*(p:ℝ) - (l:ℝ)*(n:ℝ)) - (b:ℝ)*((i:ℝ)*(p:ℝ) - (l:ℝ)*(m:ℝ)) + (d:ℝ)*((i:ℝ)*(n:ℝ) - (j:ℝ)*(m:ℝ))) * hc
      + ((a:ℝ)*((j:ℝ)*(o:ℝ) - (k:ℝ)*(n:ℝ)) - (b:ℝ)*((i:ℝ)*(o:ℝ) - (k:ℝ)*(m:ℝ)) + (c:ℝ)*((i:ℝ)*(n:ℝ) - (j:ℝ)*(m:ℝ))) * hd
  · apply mul_left_cancel₀ hd0
    rw [mul_zero]
    unfold det4 det3
    push_cast
    linear_combination
      ((b:ℝ)*((g:ℝ)*(p:ℝ) - (h:ℝ)*(o:ℝ)) - (c:ℝ)*((f:ℝ)*(p:ℝ) - (h:ℝ)*(n:ℝ)) + (d:ℝ)*((f:ℝ)*(o:ℝ) - (g:ℝ)*(n:ℝ))) * ha
      - ((a:ℝ)*((g:ℝ)*(p:ℝ) - (h:ℝ)*(o:ℝ)) - (c:ℝ)*((e:ℝ)*(p:ℝ) - (h:ℝ)*(m:ℝ)) + (d:ℝ)*((e:ℝ)*(o:ℝ) - (g:ℝ)*(m:ℝ))) * hb
      + ((a:ℝ)*((f:ℝ)*(p:ℝ) - (h:ℝ)*(n:ℝ)) - (b:ℝ)*((e:ℝ)*(p:ℝ) - (h:ℝ)*(m:ℝ)) + (d:ℝ)*((e:ℝ)*(n:ℝ) - (f:ℝ)*(m:ℝ))) * hc
      - ((a:ℝ)*((f:ℝ)*(o:ℝ) - (g:ℝ)*(n:ℝ)) - (b:ℝ)*((e:ℝ)*(o:ℝ) - (g:ℝ)*(m:ℝ)) + (c:ℝ)*((e:ℝ)*(n:ℝ) - (f:ℝ)*(m:ℝ))) * hd
  · apply mul_left_cancel₀ hd0
    rw [mul_zero]
    unfold det4 det3
    push_cast
    linear_combination
      - ((b:ℝ)*((g:ℝ)*(l:ℝ) - (h:ℝ)*(k:ℝ)) - (c:ℝ)*((f:ℝ)*(l:ℝ) - (h:ℝ)*(j:ℝ)) + (d:ℝ)*((f:ℝ)*(k:ℝ) - (g:ℝ)*(j:ℝ))) * ha
      + ((a:ℝ)*((g:ℝ)*(l:ℝ) - (h:ℝ)*(k:ℝ)) - (c:ℝ)*((e:ℝ)*(l:ℝ) - (h:ℝ)*(i:ℝ)) + (d:ℝ)*((e:ℝ)*(k:ℝ) - (g:ℝ)*(i:ℝ))) * hb
      - ((a:ℝ)*((f:ℝ)*(l:ℝ) - (h:ℝ)*(j:ℝ)) - (b:ℝ)*((e:ℝ)*(l:ℝ) - (h:ℝ)*(i:ℝ)) + (d:ℝ)*((e:ℝ)*(j:ℝ) - (f:ℝ)*(i:ℝ))) * hc
      + ((a:ℝ)*((f:ℝ)*(k:ℝ) - (g:ℝ)*(j:ℝ)) - (b:ℝ)*((e:ℝ)*(k:ℝ) - (g:ℝ)*(i:ℝ)) + (c:ℝ)*((e:ℝ)*(j:ℝ) - (f:ℝ)*(i:ℝ))) * hd

theorem check2 {W N I skip : ℕ} {B a b : ℤ} {c d : ℕ → ℤ}
    (hw : 0 < W) (hI : I < N) (hB : 2 * B^2 < (2:ℤ)^(W-1))
    (ha : |a| ≤ B) (hb : |b| ≤ B)
    (hc : ∀ t < N, |c t| ≤ B)
    (hd : ∀ t < N, |d t| ≤ B)
    (hed : diff W N (det2 a b (pack W N c) (pack W N d)) = skip)
    (hskip : skip.testBit (W*I+(W-1)) = false) :
    det2 a b (c I) (d I) ≠ 0 := by
  refine nonzero_except (x := fun u => det2 a b (c u) (d u)) hw ?_ hI ?_ hskip
  · intro r hr
    exact lt_of_le_of_lt (bound2 ha hb
      (hc r hr) (hd r hr)) hB
  · rw [pack_det2]
    exact hed

theorem check3 {W N I skip : ℕ} {B a b c d e f : ℤ} {g h i : ℕ → ℤ}
    (hw : 0 < W) (hI : I < N) (hB : 6 * B^3 < (2:ℤ)^(W-1))
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) (hd : |d| ≤ B) (he : |e| ≤ B) (hf : |f| ≤ B)
    (hg : ∀ t < N, |g t| ≤ B)
    (hh : ∀ t < N, |h t| ≤ B)
    (hi : ∀ t < N, |i t| ≤ B)
    (hed : diff W N (det3 a b c d e f (pack W N g) (pack W N h) (pack W N i)) = skip)
    (hskip : skip.testBit (W*I+(W-1)) = false) :
    det3 a b c d e f (g I) (h I) (i I) ≠ 0 := by
  refine nonzero_except (x := fun u => det3 a b c d e f (g u) (h u) (i u)) hw ?_ hI ?_ hskip
  · intro r hr
    exact lt_of_le_of_lt (bound3 ha hb hc hd he hf
      (hg r hr) (hh r hr) (hi r hr)) hB
  · rw [pack_det3]
    exact hed

theorem check4 {W N I skip : ℕ} {B a b c d e f g h i j k l : ℤ} {m n o p : ℕ → ℤ}
    (hw : 0 < W) (hI : I < N) (hB : 24 * B^4 < (2:ℤ)^(W-1))
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) (hd : |d| ≤ B) (he : |e| ≤ B) (hf : |f| ≤ B) (hg : |g| ≤ B) (hh : |h| ≤ B) (hi : |i| ≤ B) (hj : |j| ≤ B) (hk : |k| ≤ B) (hl : |l| ≤ B)
    (hm : ∀ t < N, |m t| ≤ B)
    (hn : ∀ t < N, |n t| ≤ B)
    (ho : ∀ t < N, |o t| ≤ B)
    (hp : ∀ t < N, |p t| ≤ B)
    (hed : diff W N (det4 a b c d e f g h i j k l (pack W N m) (pack W N n) (pack W N o) (pack W N p)) = skip)
    (hskip : skip.testBit (W*I+(W-1)) = false) :
    det4 a b c d e f g h i j k l (m I) (n I) (o I) (p I) ≠ 0 := by
  refine nonzero_except (x := fun u => det4 a b c d e f g h i j k l (m u) (n u) (o u) (p u)) hw ?_ hI ?_ hskip
  · intro r hr
    exact lt_of_le_of_lt (bound4 ha hb hc hd he hf hg hh hi hj hk hl
      (hm r hr) (hn r hr) (ho r hr) (hp r hr)) hB
  · rw [pack_det4]
    exact hed

open Finset

theorem pack_early {W N m : ℕ} (hw : 0 < W) (hm : m ≤ N) :
    pack W N (fun i => if i < m then (1:ℤ) else 0) = (rep W m : ℤ) := by
  have he : (range N).filter (fun i => i < m) = range m := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  simp only [pack,mul_ite,mul_one,mul_zero,← sum_filter]
  rw [he,rep_eq hw]
  simp

theorem pack_shifted {W N m : ℕ} (hw : 0 < W) (hm : m ≤ N) (x : ℕ → ℤ) (k : ℕ) :
    pack W N (fun i => if i < m then x i - x k else x i) =
      pack W N x - x k * (rep W m : ℤ) := by
  rw [← pack_early hw hm,← pack_mul,← pack_sub]
  apply pack_congr
  intro i _
  split <;> simp

theorem shift_det2 (a b c d x y t : ℤ) :
    det2 a b (c-x*t) (d-y*t) =
      det2 a b c d - det2 a b x y * t := by
  unfold det2
  ring

theorem shift_det3 (a b c d e f g h i x y z t : ℤ) :
    det3 a b c d e f (g-x*t) (h-y*t) (i-z*t) =
      det3 a b c d e f g h i - det3 a b c d e f x y z * t := by
  unfold det3
  ring

theorem shift_det4 (a b c d e f g h i j k l m n o p x y z u t : ℤ) :
    det4 a b c d e f g h i j k l (m-x*t) (n-y*t) (o-z*t) (p-u*t) =
      det4 a b c d e f g h i j k l m n o p - det4 a b c d e f g h i j k l x y z u * t := by
  unfold det4
  ring

end F.PH5Support.Packed
end

/- PH5FastProof -/
section
/-! Soundness of the 192-column kernel checks for the two pivot schemes. -/
namespace F.PH5Support.Packed

theorem rep_fast (W N : ℕ) : rep W N = Fast.rep W N := rfl

theorem Fast.clean_bit {W mask I : ℕ} {v : ℤ} (hmask : mask.testBit I = true)
    (h : Fast.clean W v mask = true) : (diff W 192 v).testBit I = false := by
  change ((diff W 192 v &&& mask) == 0) = true at h
  have hh : (diff W 192 v &&& mask) = 0 := beq_iff_eq.mp h
  have ht : (diff W 192 v &&& mask).testBit I = (0 : ℕ).testBit I :=
    congrArg (fun a : ℕ => a.testBit I) hh
  rw [Nat.testBit_and,hmask,Bool.and_true] at ht
  simpa using ht

theorem shift_bound {x : ℕ → ℤ} {k : ℕ}
    (hx : ∀ a < 192, |x a| ≤ 2^26) (hk : k < 192) :
    ∀ a < 192, |shift x k a| ≤ 2^27 := by
  intro a ha
  have h₁ := abs_le.mp (hx a ha)
  have h₂ := abs_le.mp (hx k hk)
  rw [abs_le,shift]
  split <;> omega

theorem pack_shift (x : ℕ → ℤ) (k : ℕ) :
    pack 96 192 (shift x k) = pack 96 192 x - x k * (rep 96 26 : ℤ) :=
  pack_shifted (W := 96) (N := 192) (m := 26) (by decide) (by decide) x k

theorem verify3_sound {x y z : ℕ → ℤ} {u v w : ℤ} {k i j ℓ mask : ℕ}
    (hx : ∀ a < 192, |x a| ≤ 2^26)
    (hy : ∀ a < 192, |y a| ≤ 2^26)
    (hz : ∀ a < 192, |z a| ≤ 2^26)
    (hu : u = pack 96 192 x) (hv : v = pack 96 192 y) (hw : w = pack 96 192 z)
    (hk : k < 192) (hi : i < 192) (hj : j < 192) (hℓ : ℓ < 192)
    (hmask : mask.testBit (96*ℓ+95) = true)
    (hverify : verify3 x y z u v w k i j mask = true) :
    det3 (shift x k i) (shift y k i) (shift z k i)
      (shift x k j) (shift y k j) (shift z k j)
      (shift x k ℓ) (shift y k ℓ) (shift z k ℓ) ≠ 0 := by
  have hsx := shift_bound hx hk
  have hsy := shift_bound hy hk
  have hsz := shift_bound hz hk
  refine check3 (W := 96) (B := 2^27) (by decide) hℓ (by decide)
    (hsx i hi) (hsy i hi) (hsz i hi) (hsx j hj) (hsy j hj) (hsz j hj)
    hsx hsy hsz rfl ?_
  rw [pack_shift,pack_shift,pack_shift,shift_det3,← hu,← hv,← hw,rep_fast 96 26]
  apply Fast.clean_bit hmask
  exact hverify

theorem verify4_sound {x y z t : ℕ → ℤ} {u v w r : ℤ} {i j k ℓ mask : ℕ}
    (hx : ∀ a < 192, |x a| ≤ 2^26)
    (hy : ∀ a < 192, |y a| ≤ 2^26)
    (hz : ∀ a < 192, |z a| ≤ 2^26)
    (ht : ∀ a < 192, |t a| ≤ 2^26)
    (hu : u = pack 128 192 x) (hv : v = pack 128 192 y)
    (hw : w = pack 128 192 z) (hr : r = pack 128 192 t)
    (hi : i < 192) (hj : j < 192) (hk : k < 192) (hℓ : ℓ < 192)
    (hmask : mask.testBit (128*ℓ+127) = true)
    (hverify : verify4 x y z t u v w r i j k mask = true) :
    det4 (x i) (y i) (z i) (t i) (x j) (y j) (z j) (t j)
      (x k) (y k) (z k) (t k) (x ℓ) (y ℓ) (z ℓ) (t ℓ) ≠ 0 := by
  refine check4 (W := 128) (B := 2^26) (by decide) hℓ (by decide)
    (hx i hi) (hy i hi) (hz i hi) (ht i hi)
    (hx j hj) (hy j hj) (hz j hj) (ht j hj)
    (hx k hk) (hy k hk) (hz k hk) (ht k hk)
    hx hy hz ht rfl ?_
  rw [← hu,← hv,← hw,← hr]
  apply Fast.clean_bit hmask
  exact hverify

end F.PH5Support.Packed
end

/- PH5LeafProof -/
section
namespace F.PH5Support.Packed

theorem pack_leaf (x : ℕ → ℤ) (k : ℕ) :
    pack 96 192 (fun i => x k - x i) = x k * (rep 96 192 : ℤ) - pack 96 192 x := by
  rw [pack_sub,← pack_early (W := 96) (N := 192) (m := 192) (by decide) le_rfl,
    ← pack_mul]
  congr 1
  apply pack_congr
  intro i hi
  simp [hi]

theorem leaf_det3 (a b c d e f g h i x y z t : ℤ) :
    det3 a b c d e f (x*t-g) (y*t-h) (z*t-i) =
      det3 a b c d e f x y z * t - det3 a b c d e f g h i := by
  unfold det3
  ring

private theorem coeff27 {a : ℤ} (ha : |a| ≤ 2^26) : |a| ≤ 2^27 :=
  ha.trans (by decide)

private theorem leaf_bound {x : ℕ → ℤ} {k : ℕ}
    (hx : ∀ a < 192, |x a| ≤ 2^26) (hk : k < 192) :
    ∀ a < 192, |x k - x a| ≤ 2^27 := by
  intro a ha
  have h₁ := abs_le.mp (hx a ha)
  have h₂ := abs_le.mp (hx k hk)
  rw [abs_le]
  omega

theorem verifyLeaf_sound {x y z : ℕ → ℤ} {u v w : ℤ} {i j k ℓ mask : ℕ}
    (hx : ∀ a < 192, |x a| ≤ 2^26)
    (hy : ∀ a < 192, |y a| ≤ 2^26)
    (hz : ∀ a < 192, |z a| ≤ 2^26)
    (hu : u = pack 96 192 x) (hv : v = pack 96 192 y) (hw : w = pack 96 192 z)
    (hi : i < 192) (hj : j < 192) (hk : k < 192) (hℓ : ℓ < 192)
    (hmask : mask.testBit (96*ℓ+95) = true)
    (hverify : verifyLeaf x y z u v w i j k mask = true) :
    det3 (x i) (y i) (z i) (x j) (y j) (z j)
      (x k - x ℓ) (y k - y ℓ) (z k - z ℓ) ≠ 0 := by
  refine check3 (W := 96) (B := 2^27)
    (g := fun a => x k - x a) (h := fun a => y k - y a) (i := fun a => z k - z a)
    (by decide) hℓ (by decide)
    (coeff27 (hx i hi)) (coeff27 (hy i hi)) (coeff27 (hz i hi))
    (coeff27 (hx j hj)) (coeff27 (hy j hj)) (coeff27 (hz j hj))
    (leaf_bound hx hk) (leaf_bound hy hk) (leaf_bound hz hk) rfl ?_
  rw [pack_leaf,pack_leaf,pack_leaf,leaf_det3,← hu,← hv,← hw,rep_fast 96 192]
  apply Fast.clean_bit hmask
  exact hverify

end F.PH5Support.Packed
end

/- PH5EngineProof -/
section
/-! Extract an individual nonzero minor from a checked family. -/
namespace F.PH5Support.Batch
open F.PH5Support.Packed

def freeNZ (x y z r : Raw) (t j : ℕ) : Prop :=
  let a := byte t 0
  let b := byte t 1
  let c := byte t 2
  det4 (x.read a) (y.read a) (z.read a) (r.read a)
    (x.read b) (y.read b) (z.read b) (r.read b)
    (x.read c) (y.read c) (z.read c) (r.read c)
    (x.read j) (y.read j) (z.read j) (r.read j) ≠ 0

def bigNZ (x y z : Raw) (t j : ℕ) : Prop :=
  let k := byte t 0
  let a := byte t 1
  let b := byte t 2
  det3 (shift x.read k a) (shift y.read k a) (shift z.read k a)
    (shift x.read k b) (shift y.read k b) (shift z.read k b)
    (shift x.read k j) (shift y.read k j) (shift z.read k j) ≠ 0

def leafNZ (x y z : Raw) (t j : ℕ) : Prop :=
  let a := byte t 0
  let b := byte t 1
  let k := byte t 2
  det3 (x.read a) (y.read a) (z.read a) (x.read b) (y.read b) (z.read b)
    (x.read k - x.read j) (y.read k - y.read j) (z.read k - z.read j) ≠ 0

private theorem marked_at {holes : Holes} {n : ℕ} (h : (markers holes).testBit n = true) :
    ∃ s, (n, s) ∈ holes := by
  induction holes with
  | nil => simp [markers] at h
  | cons a hs ih =>
    rcases a with ⟨i,s⟩
    change ((1 <<< i) ||| markers hs).testBit n = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · by_cases e : i = n
      · subst i
        exact ⟨s,by simp⟩
      rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_of_ne e] at h
      contradiction
    · obtain ⟨s,hs⟩ := ih h
      exact ⟨s,List.mem_cons_of_mem _ hs⟩

private theorem unmarked {w j : ℕ} {s : List ℕ} (hw : 0 < w) (hj : j ∉ s) :
    (marks w s).testBit (w*j+(w-1)) = false := by
  induction s with
  | nil => simp [marks]
  | cons i s ih =>
    have hn : i ≠ j := fun e => hj (List.mem_cons.mpr (Or.inl e.symm))
    have ht := ih fun h => hj (List.mem_cons_of_mem i h)
    change (Packed.hi w i ||| marks w s).testBit (w*j+(w-1)) = false
    rw [Nat.testBit_or,hi_off hw hn,ht,Bool.false_or]

private theorem run_or_fill {N tape n w m j : ℕ} {holes : Holes}
    {run : ℕ → List ℕ → Bool} {f : ℕ → ℕ → Bool}
    (hw : 0 < w) (ht : testAll N holes run = true) (hf : fill holes tape f = true)
    (hn : n < N) (hm : m.testBit (w*j+(w-1)) = true) :
    (∃ s, run n s = true ∧ (select w m s).testBit (w*j+(w-1)) = true) ∨
      f (triple tape n) j = true := by
  simp only [testAll,Bool.and_eq_true,List.all_eq_true] at ht
  have hu : ∃ s, run n s = true ∧ (s = [] ∨ (n,s) ∈ holes) := by
    rcases Bool.or_eq_true_iff.mp (ht.1 n (List.mem_range.mpr hn)) with h|h
    · obtain ⟨s,hs⟩ := marked_at h
      exact ⟨s,ht.2 (n,s) hs,Or.inr hs⟩
    · exact ⟨[],h,Or.inl rfl⟩
  obtain ⟨s,hs,hs'⟩ := hu
  by_cases he : j ∈ s
  · right
    rcases hs' with rfl|hs'
    · simp at he
    · simp only [fill,List.all_eq_true] at hf
      exact hf (n,s) hs' j he
  left
  refine ⟨s,hs,?_⟩
  rw [select,Nat.testBit_xor,Nat.testBit_and,hm,unmarked hw he,Bool.true_and,Bool.xor_false]

private theorem cannot_avoid {b : Branch} {t j : ℕ}
    (hperm : ∃ u ∈ b.choices, permits u t j = true) : avoid b t j ≠ true := by
  intro h
  obtain ⟨u,hu,hp⟩ := hperm
  simp only [avoid,List.all_eq_true] at h
  have e := h u hu
  simp [hp] at e

private theorem repaired {b : Branch} {t j : ℕ} {x y z r : Raw}
    {check : Raw → Raw → Raw → ℕ → ℕ → Bool}
    (hperm : ∃ u ∈ b.choices, permits u t j = true)
    (h : repair check x y z r b t j = true) :
    check x y r t j = true ∨ check x r z t j = true ∨ check r y z t j = true := by
  simp only [repair,Bool.or_eq_true,or_assoc] at h
  rcases h with h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact False.elim (cannot_avoid hperm h)

private theorem digit_bound (x : Raw) (i : ℕ) : |x.read i| ≤ 2^26 := by
  have h := Nat.mod_lt (x.num >>> (27*i)) (by decide : 0 < 2^27)
  have offset (u : ℕ) (hu : u < 2^27) : |(u : ℤ) - 2^26| ≤ 2^26 := by
    rw [abs_le]
    omega
  exact offset _ h

private theorem expanded (w u : ℕ) : rawExpand w u = pack w 192 (rawDigit u) := by
  rw [pack,← List.toFinset_range,List.sum_toFinset _ List.nodup_range]
  rfl

private theorem small_eq (p a : ℕ) : (raw p a).small = pack 96 192 (raw p a).read :=
  expanded 96 (rawNum p a)

private theorem wide_eq (p a : ℕ) : (raw p a).wide = pack 128 192 (raw p a).read :=
  expanded 128 (rawNum p a)

private theorem shift_digit (x : Raw) (k a : ℕ) : |shift x.read k a| ≤ 2^27 := by
  have h₁ := abs_le.mp (digit_bound x a)
  have h₂ := abs_le.mp (digit_bound x k)
  rw [abs_le,shift]
  split <;> omega

private theorem leaf_digit (x : Raw) (k a : ℕ) : |x.read k - x.read a| ≤ 2^27 := by
  have h₁ := abs_le.mp (digit_bound x a)
  have h₂ := abs_le.mp (digit_bound x k)
  rw [abs_le]
  omega

private theorem coarse_digit (x : Raw) (a : ℕ) : |x.read a| ≤ 2^27 :=
  (digit_bound x a).trans (by decide)

private theorem direct_big {x y z : Raw} {t j : ℕ}
    (h : checkBig x y z t j = true) : bigNZ x y z t j := by
  simp only [checkBig] at h
  exact bne_iff_ne.mp h

private theorem direct_leaf {x y z : Raw} {t j : ℕ}
    (h : checkLeaf x y z t j = true) : leafNZ x y z t j := by
  simp only [checkLeaf] at h
  exact bne_iff_ne.mp h

private theorem wide_nonzero {x y z r : Raw} {a b c j m : ℕ}
    (hx : x.wide = pack 128 192 x.read) (hy : y.wide = pack 128 192 y.read)
    (hz : z.wide = pack 128 192 z.read) (hr : r.wide = pack 128 192 r.read)
    (hj : j < 192) (hm : m.testBit (128*j+127) = true)
    (hv : verify4 x.read y.read z.read r.read x.wide y.wide z.wide r.wide a b c m = true) :
    det4 (x.read a) (y.read a) (z.read a) (r.read a)
      (x.read b) (y.read b) (z.read b) (r.read b)
      (x.read c) (y.read c) (z.read c) (r.read c)
      (x.read j) (y.read j) (z.read j) (r.read j) ≠ 0 := by
  refine check4 (W := 128) (B := 2^26) (by decide) hj (by decide)
    (digit_bound x a) (digit_bound y a) (digit_bound z a) (digit_bound r a)
    (digit_bound x b) (digit_bound y b) (digit_bound z b) (digit_bound r b)
    (digit_bound x c) (digit_bound y c) (digit_bound z c) (digit_bound r c)
    (m := x.read) (n := y.read) (o := z.read) (p := r.read)
    (fun i _ => digit_bound x i) (fun i _ => digit_bound y i)
    (fun i _ => digit_bound z i) (fun i _ => digit_bound r i) rfl ?_
  rw [← hx,← hy,← hz,← hr]
  apply Fast.clean_bit hm
  exact hv

private theorem big_nonzero {x y z : Raw} {k a b j m : ℕ}
    (hx : x.small = pack 96 192 x.read) (hy : y.small = pack 96 192 y.read)
    (hz : z.small = pack 96 192 z.read) (hj : j < 192)
    (hm : m.testBit (96*j+95) = true)
    (hv : verify3 x.read y.read z.read x.small y.small z.small k a b m = true) :
    det3 (shift x.read k a) (shift y.read k a) (shift z.read k a)
      (shift x.read k b) (shift y.read k b) (shift z.read k b)
      (shift x.read k j) (shift y.read k j) (shift z.read k j) ≠ 0 := by
  refine check3 (W := 96) (B := 2^27)
    (g := shift x.read k) (h := shift y.read k) (i := shift z.read k)
    (by decide) hj (by decide)
    (shift_digit x k a) (shift_digit y k a) (shift_digit z k a)
    (shift_digit x k b) (shift_digit y k b) (shift_digit z k b)
    (fun i _ => shift_digit x k i) (fun i _ => shift_digit y k i)
    (fun i _ => shift_digit z k i) rfl ?_
  rw [pack_shift,pack_shift,pack_shift,shift_det3,← hx,← hy,← hz,rep_fast 96 26]
  apply Fast.clean_bit hm
  exact hv

private theorem leaf_nonzero {x y z : Raw} {a b k j m : ℕ}
    (hx : x.small = pack 96 192 x.read) (hy : y.small = pack 96 192 y.read)
    (hz : z.small = pack 96 192 z.read) (hj : j < 192)
    (hm : m.testBit (96*j+95) = true)
    (hv : verifyLeaf x.read y.read z.read x.small y.small z.small a b k m = true) :
    det3 (x.read a) (y.read a) (z.read a) (x.read b) (y.read b) (z.read b)
      (x.read k - x.read j) (y.read k - y.read j) (z.read k - z.read j) ≠ 0 := by
  refine check3 (W := 96) (B := 2^27)
    (g := fun i => x.read k - x.read i) (h := fun i => y.read k - y.read i)
    (i := fun i => z.read k - z.read i) (by decide) hj (by decide)
    (coarse_digit x a) (coarse_digit y a) (coarse_digit z a)
    (coarse_digit x b) (coarse_digit y b) (coarse_digit z b)
    (fun i _ => leaf_digit x k i) (fun i _ => leaf_digit y k i)
    (fun i _ => leaf_digit z k i) rfl ?_
  rw [pack_leaf,pack_leaf,pack_leaf,leaf_det3,← hx,← hy,← hz,rep_fast 96 192]
  apply Fast.clean_bit hm
  exact hv

set_option maxHeartbeats 1200000 in
theorem Family.certFree {p n j : ℕ} {g : Family} {b : Branch}
    (h : familyOk p g = true) (hb : b ∈ g.kids) (hn : n < freeN) (hj : j < 192)
    (hmask : (freeMask (byte (triple freeT n) 0) (byte (triple freeT n) 1) (byte (triple freeT n) 2)).testBit
      (128*j+127) = true)
    (hperm : ∃ u ∈ b.choices, permits u (triple freeT n) j = true) :
    freeNZ (raw p g.a) (raw p g.b) (raw p g.c) (raw p b.fourth) (triple freeT n) j := by
  simp only [familyOk,Bool.and_eq_true,and_assoc,List.all_eq_true] at h
  have hk := h.2.2 b hb
  simp only [branchOk,Bool.and_eq_true,and_assoc] at hk
  rcases run_or_fill (w := 128) (j := j) (by decide) hk.1 hk.2.1 hn hmask with ⟨s,hs,hm⟩|hf
  · exact wide_nonzero
      (x := raw p g.a) (y := raw p g.b) (z := raw p g.c) (r := raw p b.fourth)
      (a := (byte (triple freeT n) 0)) (b := (byte (triple freeT n) 1)) (c := (byte (triple freeT n) 2))
      (wide_eq p g.a) (wide_eq p g.b) (wide_eq p g.c) (wide_eq p b.fourth)
      hj hm hs
  · exact False.elim (cannot_avoid hperm hf)

set_option maxHeartbeats 1200000 in
theorem Family.certBig {p n j : ℕ} {g : Family} {b : Branch}
    (h : familyOk p g = true) (hb : b ∈ g.kids) (hn : n < allBigN) (hj : j < 192)
    (hmask : (bigMask (byte (triple allBigT n) 0) (byte (triple allBigT n) 1) (byte (triple allBigT n) 2)).testBit
      (96*j+95) = true)
    (hperm : ∃ u ∈ b.choices, permits u (triple allBigT n) j = true) :
    bigNZ (raw p g.a) (raw p g.b) (raw p g.c) (triple allBigT n) j ∨
    bigNZ (raw p g.a) (raw p g.b) (raw p b.fourth) (triple allBigT n) j ∨
    bigNZ (raw p g.a) (raw p b.fourth) (raw p g.c) (triple allBigT n) j ∨
    bigNZ (raw p b.fourth) (raw p g.b) (raw p g.c) (triple allBigT n) j := by
  simp only [familyOk,Bool.and_eq_true,and_assoc,List.all_eq_true] at h
  have hk := h.2.2 b hb
  simp only [branchOk,Bool.and_eq_true,and_assoc] at hk
  rcases run_or_fill (w := 96) (j := j) (by decide) h.1 hk.2.2.1 hn hmask with ⟨s,hs,hm⟩|hf
  · left
    exact big_nonzero
      (x := raw p g.a) (y := raw p g.b) (z := raw p g.c)
      (k := (byte (triple allBigT n) 0)) (a := (byte (triple allBigT n) 1)) (b := (byte (triple allBigT n) 2))
      (small_eq p g.a) (small_eq p g.b) (small_eq p g.c)
      hj hm hs
  · right
    rcases repaired hperm hf with hr|hr|hr
    · exact Or.inl (direct_big hr)
    · exact Or.inr (Or.inl (direct_big hr))
    · exact Or.inr (Or.inr (direct_big hr))

set_option maxHeartbeats 1200000 in
theorem Family.certLeaf {p n j : ℕ} {g : Family} {b : Branch}
    (h : familyOk p g = true) (hb : b ∈ g.kids) (hn : n < leafN) (hj : j < 192)
    (hmask : (leafMask (byte (triple leafT n) 2)).testBit
      (96*j+95) = true)
    (hperm : ∃ u ∈ b.choices, permits u (triple leafT n) j = true) :
    leafNZ (raw p g.a) (raw p g.b) (raw p g.c) (triple leafT n) j ∨
    leafNZ (raw p g.a) (raw p g.b) (raw p b.fourth) (triple leafT n) j ∨
    leafNZ (raw p g.a) (raw p b.fourth) (raw p g.c) (triple leafT n) j ∨
    leafNZ (raw p b.fourth) (raw p g.b) (raw p g.c) (triple leafT n) j := by
  simp only [familyOk,Bool.and_eq_true,and_assoc,List.all_eq_true] at h
  have hk := h.2.2 b hb
  simp only [branchOk,Bool.and_eq_true,and_assoc] at hk
  rcases run_or_fill (w := 96) (j := j) (by decide) h.2.1 hk.2.2.2 hn hmask with ⟨s,hs,hm⟩|hf
  · left
    exact leaf_nonzero
      (x := raw p g.a) (y := raw p g.b) (z := raw p g.c)
      (a := (byte (triple leafT n) 0)) (b := (byte (triple leafT n) 1)) (k := (byte (triple leafT n) 2))
      (small_eq p g.a) (small_eq p g.b) (small_eq p g.c)
      hj hm hs
  · right
    rcases repaired hperm hf with hr|hr|hr
    · exact Or.inl (direct_leaf hr)
    · exact Or.inr (Or.inl (direct_leaf hr))
    · exact Or.inr (Or.inr (direct_leaf hr))

end F.PH5Support.Batch
end
