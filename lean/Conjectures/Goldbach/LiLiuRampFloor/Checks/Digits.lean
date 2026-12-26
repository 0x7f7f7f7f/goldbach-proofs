import Mathlib

/-!
Natural-number initial segment tables for a range in which gcd with R! tests primality.
Reducing a table modulo B^d - 1 folds all exponents into residue classes.
The strict mass check prevents both carries and the all-(B-1) boundary.
-/

open Finset

namespace CentralRamp.Kernel

noncomputable section

def primesIn (a b : ℕ) : Finset ℕ :=
  (Ico a b).filter Nat.Prime

theorem prime_iff_gcd {R p : ℕ} (hp : 2 ≤ p) (hl : R < p) (hu : p < (R+1)^2) :
    p.Prime ↔ Nat.gcd p R.factorial = 1 := by
  constructor
  · intro h
    exact (h.coprime_factorial_of_lt hl).gcd_eq_one
  · intro h
    have hc : p.Coprime R.factorial := h
    have hmin : R < p.minFac := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp hc
    by_contra hn
    exact hu.not_ge ((Nat.pow_le_pow_left hmin 2).trans
      (Nat.minFac_sq_le_self (by omega) hn))

def entry (R B : ℕ) (w : ℕ → ℕ) (p : ℕ) : ℕ :=
  if Nat.gcd p R.factorial = 1 then w p * B^p else 0

/-- The inner recursion uses small exponents, even for very high endpoints. -/
def localTable (R B : ℕ) (w : ℕ → ℕ) (a n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i acc =>
    acc + if Nat.gcd (a+i) R.factorial = 1 then w (a+i) * B^i else 0) n

def pageSize : ℕ := 128

/-- Share complete prefixes across blocks, with one large addition per page. -/
def fullPages (R B : ℕ) (w : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun j acc =>
    let a := pageSize * j
    acc + B^a * localTable R B w a pageSize) n

def table (R B : ℕ) (w : ℕ → ℕ) (n : ℕ) : ℕ :=
  let q := n / pageSize
  let a := pageSize * q
  fullPages R B w q + B^a * localTable R B w a (n % pageSize)

def segment (R B : ℕ) (w : ℕ → ℕ) (a b : ℕ) : ℕ :=
  table R B w b - table R B w a

theorem localTable_eq (R B : ℕ) (w : ℕ → ℕ) (a n : ℕ) :
    B^a * localTable R B w a n = ∑ i ∈ range n, entry R B w (a+i) := by
  induction n with
  | zero => simp [localTable]
  | succ n ih =>
    change B^a * (localTable R B w a n +
      (if Nat.gcd (a+n) R.factorial = 1 then w (a+n) * B^n else 0)) = _
    rw [mul_add, ih, sum_range_succ]
    congr 1
    unfold entry
    by_cases h : Nat.gcd (a+n) R.factorial = 1
    · rw [ite_eq_left h, ite_eq_left h, pow_add, mul_left_comm]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]

theorem fullPages_eq (R B : ℕ) (w : ℕ → ℕ) (n : ℕ) :
    fullPages R B w n = ∑ p ∈ range (pageSize * n), entry R B w p := by
  induction n with
  | zero => simp [fullPages]
  | succ n ih =>
    change fullPages R B w n +
      B^(pageSize * n) * localTable R B w (pageSize * n) pageSize = _
    rw [ih, localTable_eq, Nat.mul_succ, sum_range_add]

theorem table_eq (R B : ℕ) (w : ℕ → ℕ) (n : ℕ) :
    table R B w n = ∑ p ∈ range n, entry R B w p := by
  change fullPages R B w (n / pageSize) +
    B^(pageSize * (n / pageSize)) *
      localTable R B w (pageSize * (n / pageSize)) (n % pageSize) = _
  rw [fullPages_eq, localTable_eq, ← sum_range_add, Nat.div_add_mod]

theorem segment_eq (R B : ℕ) (w : ℕ → ℕ) {a b : ℕ} (ha : 2 ≤ a)
    (hl : R < a) (hu : b ≤ (R+1)^2) (hab : a ≤ b) :
    segment R B w a b = ∑ p ∈ primesIn a b, w p * B^p := by
  rw [segment, table_eq, table_eq, ← sum_range_add_sum_Ico (entry R B w) hab,
    Nat.add_sub_cancel_left, primesIn, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hpa, hpb⟩ := mem_Ico.mp hp
  have hs := prime_iff_gcd (ha.trans hpa) (hl.trans_le hpa) (hpb.trans_le hu)
  by_cases h : p.Prime
  · rw [entry, ite_eq_left (hs.mp h), ite_eq_left h]
  · rw [entry, ite_eq_right (mt hs.mpr h), ite_eq_right h]

theorem segment_one (R : ℕ) (w : ℕ → ℕ) {a b : ℕ} (ha : 2 ≤ a)
    (hl : R < a) (hu : b ≤ (R+1)^2) (hab : a ≤ b) :
    segment R 1 w a b = ∑ p ∈ primesIn a b, w p := by
  simpa only [one_pow, mul_one] using segment_eq R 1 w ha hl hu hab

def digit (B z r : ℕ) : ℕ :=
  z % B^(r+1) / B^r

def peak (B z n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun r acc => max acc (digit B z r)) n

def bucketMax (B z d : ℕ) : ℕ :=
  peak B (z % (B^d - 1)) d

theorem digit_le_peak (B z : ℕ) {r n : ℕ} (hr : r < n) :
    digit B z r ≤ peak B z n := by
  induction n with
  | zero => omega
  | succ n ih =>
    change digit B z r ≤ max (peak B z n) (digit B z n)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with h | h
    · subst r
      exact le_max_right _ _
    · exact (ih h).trans (le_max_left _ _)

theorem packed_lt {B k : ℕ} {s : Finset ℕ} {w e : ℕ → ℕ}
    (hm : (∑ p ∈ s, w p) + 1 < B) (he : ∀ p ∈ s, e p ≤ k) :
    (∑ p ∈ s, w p * B^(e p)) < B^(k+1) - 1 := by
  have hB : 0 < B := by omega
  have hp : 0 < B^k := pow_pos hB k
  have hsum : (∑ p ∈ s, w p * B^(e p)) ≤ (∑ p ∈ s, w p) * B^k := by
    rw [sum_mul]
    exact sum_le_sum fun p h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (he p h))
  have hlt := Nat.mul_lt_mul_of_pos_right hm hp
  rw [add_mul, one_mul, mul_comm B (B^k)] at hlt
  rw [pow_succ]
  omega

theorem fold_powers (B d p : ℕ) (hB : 0 < B) :
    B^p ≡ B^(p % d) [MOD B^d - 1] := by
  have h : B^d ≡ 1 [MOD B^d - 1] := Nat.modEq_sub (Nat.one_le_pow d B hB)
  have hpow := (h.pow (p / d)).mul_right (B^(p % d))
  rwa [← pow_mul, ← pow_add, Nat.div_add_mod, one_pow, one_mul] at hpow

theorem fold_eq {B d : ℕ} {s : Finset ℕ} {w : ℕ → ℕ}
    (hm : (∑ p ∈ s, w p) + 1 < B) (hd : 0 < d) :
    (∑ p ∈ s, w p * B^p) % (B^d - 1) = ∑ p ∈ s, w p * B^(p % d) := by
  have hmod : (∑ p ∈ s, w p * B^p) ≡ (∑ p ∈ s, w p * B^(p % d)) [MOD B^d - 1] :=
    Nat.ModEq.sum fun p _ => (fold_powers B d p (by omega)).mul_left (w p)
  have hlt := packed_lt (k := d-1) (e := fun p => p % d) hm
    (fun p _ => Nat.le_sub_one_of_lt (Nat.mod_lt p hd))
  rw [Nat.sub_add_cancel hd] at hlt
  exact Nat.mod_eq_of_modEq hmod hlt

theorem bucket_le_digit {B d r : ℕ} {s : Finset ℕ} {w : ℕ → ℕ}
    (hm : (∑ p ∈ s, w p) + 1 < B) :
    (∑ p ∈ s.filter (fun p => p % d = r), w p) ≤
      digit B (∑ p ∈ s, w p * B^(p % d)) r := by
  let t := s.filter (fun p => p % d ≤ r)
  have hB : 0 < B := by omega
  have ht : (∑ p ∈ t, w p) + 1 < B :=
    lt_of_le_of_lt (Nat.add_le_add_right (sum_le_sum_of_subset (filter_subset _ s)) 1) hm
  have hlt : (∑ p ∈ t, w p * B^(p % d)) < B^(r+1) :=
    lt_of_lt_of_le (packed_lt (k := r) (e := fun p => p % d) ht
      (fun _ h => (mem_filter.mp h).2)) (Nat.sub_le _ _)
  have hmod : (∑ p ∈ s, w p * B^(p % d)) ≡
      (∑ p ∈ t, w p * B^(p % d)) [MOD B^(r+1)] := by
    rw [show t = s.filter (fun p => p % d ≤ r) from rfl, sum_filter]
    refine Nat.ModEq.sum fun p _ => ?_
    by_cases h : p % d ≤ r
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      exact Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_right (Nat.pow_dvd_pow B (by omega : r+1 ≤ p % d)) (w p))
  rw [digit, Nat.mod_eq_of_modEq hmod hlt, Nat.le_div_iff_mul_le (pow_pos hB r), sum_mul]
  calc
    _ = ∑ p ∈ s.filter (fun p => p % d = r), w p * B^(p % d) := by
      refine sum_congr rfl fun p hp => ?_
      rw [(mem_filter.mp hp).2]
    _ ≤ _ := by
      apply sum_le_sum_of_subset
      intro p hp
      exact mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.le⟩

/-- Each residue class is bounded without enumerating p again for each d. -/
theorem bucket_bound {B d : ℕ} {s : Finset ℕ} {w : ℕ → ℕ}
    (hm : (∑ p ∈ s, w p) + 1 < B) (hd : 0 < d) (X : ℕ) :
    (∑ p ∈ s.filter (fun p => Nat.ModEq d p X), w p) ≤
      bucketMax B (∑ p ∈ s, w p * B^p) d := by
  rw [bucketMax, fold_eq hm hd]
  exact (bucket_le_digit (d := d) (r := X % d) hm).trans
    (digit_le_peak _ _ (Nat.mod_lt X hd))

end
end CentralRamp.Kernel
