import Conjectures.TriangleLogSaving.Hd04.WTBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset ArithmeticFunction
open scoped Classical

noncomputable section
namespace EU6.SignCut

open HD04.SW

/- The divisor convention and f are those of chan1h, Hd04 (38724b37b7).
We adapt the split in HD04.Cell.wt_prime to a second truncated sum. -/
private lemma peel {c p : ℕ} (hc : 0 < c) (hp : p.Prime) (hpc : p.Coprime c) (n t : ℕ) :
    f n (p*c) t = f n c t - f n c (p*t) := by
  let A := (p*c).divisors.filter fun i => (i*t)^16 ≤ n
  have no : (A.filter fun i => ¬p ∣ i) = c.divisors.filter fun i => (i*t)^16 ≤ n := by
    ext i
    constructor
    · intro h
      obtain ⟨hA,hi⟩ := mem_filter.mp h
      obtain ⟨hm,he⟩ := mem_filter.mp hA
      have hd := (hp.coprime_iff_not_dvd.mpr hi).symm.dvd_of_dvd_mul_left
        (Nat.dvd_of_mem_divisors hm)
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hc.ne'⟩,he⟩
    · intro h
      obtain ⟨hm,he⟩ := mem_filter.mp h
      have hi := Nat.dvd_of_mem_divisors hm
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨dvd_mul_of_dvd_right hi p,(Nat.mul_pos hp.pos hc).ne'⟩,he⟩,
        fun hd => hp.coprime_iff_not_dvd.mp hpc (dvd_trans hd hi)⟩
  have yes : (A.filter fun i => p ∣ i) =
      (c.divisors.filter fun i => (i*(p*t))^16 ≤ n).image (fun i => p*i) := by
    unfold A
    rw [filter_comm,HD04.Cube.divisible_part hc hp.pos,filter_image]
    exact congrArg (image (fun i => p*i)) (filter_congr fun i _ => by
      rw [show p*i*t = i*(p*t) by ring])
  have es : (∑ i ∈ A.filter (fun i => p ∣ i), (moebius i : ℝ)) = -f n c (p*t) := by
    rw [yes,sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he),
      f,←sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hco := hpc.of_dvd_right (Nat.dvd_of_mem_divisors (mem_filter.mp hi).1)
    rw [isMultiplicative_moebius.map_mul_of_coprime hco,moebius_apply_prime hp]
    simp
  have he := sum_filter_add_sum_filter_not A (fun i => p ∣ i) (fun i => (moebius i : ℝ))
  rw [es,no] at he
  exact he.symm.trans (by rw [add_comm,←sub_eq_add_neg]; rfl)

lemma strip {a h n t : ℕ} (ha : 0 < a) (hh : 0 < h)
    (hcop : ∀ i : ℕ, 0 < i → (i*t)^16 ≤ n → i.Coprime h) :
    f n (a*h) t = f n a t := by
  unfold f
  congr 1
  ext i
  constructor
  · intro hi
    obtain ⟨hm,hb⟩ := mem_filter.mp hi
    have hd := (hcop i (Nat.pos_of_mem_divisors hm) hb).dvd_of_dvd_mul_right
      (Nat.dvd_of_mem_divisors hm)
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,ha.ne'⟩,hb⟩
  · intro hi
    obtain ⟨hm,hb⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left
      (Nat.dvd_of_mem_divisors hm) h,(Nat.mul_pos ha hh).ne'⟩,hb⟩

def packet (P : Finset ℕ) := (∏ p ∈ P, p) * 15

lemma packet_ok (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 15 < p) :
    Odd (packet P) ∧ 1 < packet P := by
  induction P using Finset.induction_on with
  | empty =>
    simp only [packet,prod_empty,one_mul]
    exact ⟨by decide,by decide⟩
  | @insert p P hn ih =>
    have ⟨hpr,hgt⟩ := hp p (mem_insert_self ..)
    have ⟨ho,hl⟩ := ih (fun x hx => hp x (mem_insert_of_mem hx))
    rw [show packet (insert p P) = p * packet P by rw [packet,prod_insert hn,mul_assoc]; rfl]
    exact ⟨(hpr.odd_of_ne_two (by omega)).mul ho,hl.trans_le (Nat.le_mul_of_pos_left _ hpr.pos)⟩

def Scale (n t z : ℕ) : Prop :=
  (∀ k : ℕ, k ≤ 50*z → (k*t)^16 ≤ n) ∧ (∀ k : ℕ, 125*z ≤ k → n < (k*t)^16)

lemma Scale.lt {n t z k : ℕ} (s : Scale n t z) (h : (k*t)^16 ≤ n) : k < 125*z :=
  lt_of_not_ge fun he => (s.2 _ he).not_ge h

private lemma total {n t z A : ℕ} (s : Scale n t z) (ha : 15 ≤ A) (hz : 125*z ≤ A*A)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ A < p) :
    f n (packet P) t = f n 15 t - ∑ p ∈ P, f n 15 (p*t) := by
  induction P using Finset.induction_on with
  | empty => simp [packet]
  | @insert p P hn ih =>
    obtain ⟨hpr,hgt⟩ := hp p (mem_insert_self ..)
    have hs : ∀ q ∈ P, q.Prime ∧ A < q := fun q hq => hp q (mem_insert_of_mem hq)
    have hc := (packet_ok P (fun q hq => ⟨(hs q hq).1,ha.trans_lt (hs q hq).2⟩)).2
    have hcop : p.Coprime (packet P) := by
      apply Nat.Coprime.mul_right _ (hpr.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by decide) (ha.trans_lt hgt)))
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact hpr.coprime_iff_not_dvd.mpr fun hdiv =>
        hn (((Nat.prime_dvd_prime_iff_eq hpr (hs q hq).1).mp hdiv).symm ▸ hq)
    have he : f n (packet P) (p*t) = f n 15 (p*t) := by
      rw [packet,mul_comm]
      apply strip (by decide) (prod_pos (fun q hq => (hs q hq).1.pos))
      intro i hi h
      rw [←mul_assoc] at h
      have hsmall : i < A := by
        by_contra! hle
        exact (s.lt h).not_ge (hz.trans (Nat.mul_le_mul hle hgt.le))
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact ((hs q hq).1.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt hi (hsmall.trans (hs q hq).2))).symm
    rw [show packet (insert p P) = p * packet P by rw [packet,prod_insert hn,mul_assoc]; rfl,
      peel (by omega) hpr hcop,he,ih hs,sum_insert hn]
    ring

private def lit (n t k : ℕ) : ℝ := if (k*t)^16 ≤ n then 1 else 0

private lemma fifteen (n t p : ℕ) :
    f n 15 (p*t) = lit n t p - lit n t (5*p) - (lit n t (3*p) - lit n t (15*p)) := by
  have e (a : ℕ) : f n 1 (a*t) = lit n t a := by
    simp [f,lit,sum_filter]
  have g (a : ℕ) : f n 5 (a*t) = lit n t a - lit n t (5*a) := by
    have hh := peel (c := 1) (by decide) Nat.prime_five (by decide) n (a*t)
    rw [mul_one,←mul_assoc 5 a t,e,e] at hh
    exact hh
  have hh := peel (c := 5) (by decide) Nat.prime_three (by decide) n (p*t)
  rw [←mul_assoc 3 p t,g,g,←mul_assoc 5 3 p] at hh
  exact hh

def band (w : Bool) (z p : ℕ) : Prop :=
  if w then 9*z < p ∧ p ≤ 10*z else 45*z < p ∧ p ≤ 50*z

lemma band.range {w : Bool} {z p : ℕ} (h : band w z p) : 9*z < p ∧ p ≤ 50*z := by
  unfold band at h
  split at h <;> omega

private lemma mark {n t z p : ℕ} (s : Scale n t z) (h : 15*p ≤ 50*z ∨ 125*z ≤ p) :
    f n 15 (p*t) = 0 := by
  rw [fifteen]
  rcases h with h | h
  · have e (k : ℕ) (hk : k ≤ 50*z) : lit n t k = 1 := ite_eq_left (s.1 _ hk)
    rw [e p (by omega),e (3*p) (by omega),e (5*p) (by omega),e (15*p) h]
    ring
  · have e (k : ℕ) (hk : 125*z ≤ k) : lit n t k = 0 := ite_eq_right (s.2 _ hk).not_ge
    rw [e p h,e (3*p) (by omega),e (5*p) (by omega),e (15*p) (by omega)]
    ring

private lemma target {n t z p : ℕ} {w : Bool} (s : Scale n t z) (h : band w z p) :
    -f n 15 (p*t) = if w then 1 else -1 := by
  have yes (k : ℕ) (hk : k ≤ 50*z) : lit n t k = 1 := ite_eq_left (s.1 _ hk)
  have no (k : ℕ) (hk : 125*z ≤ k) : lit n t k = 0 := ite_eq_right (s.2 _ hk).not_ge
  rw [fifteen]
  cases w
  · change 45*z < p ∧ p ≤ 50*z at h
    rw [yes p (by omega),no (3*p) (by omega),no (5*p) (by omega),no (15*p) (by omega)]
    norm_num
  · change 9*z < p ∧ p ≤ 10*z at h
    rw [yes p (by omega),yes (3*p) (by omega),yes (5*p) (by omega),no (15*p) (by omega)]
    norm_num

lemma evaluate {n t z A p : ℕ} {w : Bool} (s : Scale n t z) (ha : 15 ≤ A)
    (hz : 125*z ≤ A*A) (zpos : 0 < z) (P : Finset ℕ)
    (hp : ∀ q ∈ P, q.Prime ∧ A < q) (hm : p ∈ P) (hw : band w z p)
    (hother : ∀ q ∈ P, q ≠ p → 15*q ≤ 50*z ∨ 125*z ≤ q) :
    f n (packet P) t = if w then 1 else -1 := by
  have e : f n 15 t = 0 := by
    simpa only [one_mul] using (mark (p := 1) s (Or.inl (by omega)))
  rw [total s ha hz P hp,e,sum_eq_single_of_mem p hm
    (fun q hq hne => mark s (hother q hq hne)),zero_sub]
  exact target s hw

end EU6.SignCut
