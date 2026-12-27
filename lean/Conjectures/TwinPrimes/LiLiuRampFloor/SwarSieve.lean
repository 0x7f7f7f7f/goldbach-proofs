import Mathlib
import Conjectures.Goldbach.LiLiuRampFloor.Sieve.MassGrid

/-!
Verified odd-index segmented bitmask sieve and SWAR popcount for the
finite check of `TwinPrimes.LiLiuRampFloor`.
-/

open Finset ArithmeticFunction
open CentralRamp.Explicit.MassCheck

namespace TwinRamp.Sieve

-- Self-contained Nat bit lemmas (avoiding non-standard Mathlib names)
private theorem testBit_add_mul_pow_lt {a b k j : Nat} (_ha : a < 2 ^ k) (hj : j < k) :
    (a + b * 2 ^ k).testBit j = a.testBit j := by
  have h1 : (a + b * 2 ^ k) / 2 ^ j = a / 2 ^ j + b * 2 ^ (k - j) := by
    rw [show 2 ^ k = 2 ^ (k - j) * 2 ^ j by rw [← Nat.pow_add, Nat.sub_add_cancel hj.le]]
    rw [← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
  have hev : 2 ∣ b * 2 ^ (k - j) :=
    dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) b
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, h1]
  obtain ⟨t, ht⟩ := hev
  rw [ht, Nat.add_mul_mod_self_left]

private theorem testBit_add_lt_two_pow_left {a k j : Nat} (ha : a < 2 ^ k) (hj : j < k) :
    (a + 2 ^ k).testBit j = a.testBit j := by
  simpa using testBit_add_mul_pow_lt (b := 1) ha hj

private theorem testBit_add_mul_pow_ge {a b k j : Nat} (ha : a < 2 ^ k) (hj : k ≤ j) :
    (a + b * 2 ^ k).testBit j = b.testBit (j - k) := by
  have h1 : (a + b * 2 ^ k) / 2 ^ k = b := by
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt ha, Nat.zero_add]
  have h2 : (a + b * 2 ^ k) / 2 ^ j = b / 2 ^ (j - k) := by
    rw [show 2 ^ j = 2 ^ k * 2 ^ (j - k) by rw [← Nat.pow_add, Nat.add_sub_cancel' hj]]
    rw [← Nat.div_div_eq_div_mul, h1]
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, h2]

private theorem testBit_two_pow_add_gt {a k : Nat} (ha : a < 2 ^ k) :
    (2 ^ k + a).testBit k = true := by
  rw [Nat.add_comm]
  have h := testBit_add_mul_pow_ge (b := 1) ha le_rfl
  simpa using h

private theorem lt_two_pow_of_testBit_eq_false {a w : Nat}
    (h : ∀ k, w ≤ k → a.testBit k = false) : a < 2 ^ w := by
  by_contra hge
  push Not at hge
  let k := Nat.log2 a
  have hkw : w ≤ k := (Nat.le_log2 (by have := Nat.two_pow_pos w; omega)).mpr hge
  have hk_le : 2 ^ k ≤ a := Nat.log2_self_le (by have := Nat.two_pow_pos w; omega)
  have hk_lt : a < 2 ^ (k + 1) := (Nat.log2_lt (by have := Nat.two_pow_pos w; omega)).mp (Nat.lt_succ_self k)
  have hdiv : a / 2 ^ k = 1 :=
    Nat.div_eq_of_lt_le (by simpa using hk_le) (by rw [Nat.pow_succ] at hk_lt; omega)
  have htb : a.testBit k = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
    decide
  rw [h k hkw] at htb
  exact Bool.false_ne_true htb

private theorem testBit_sub_from_all_ones {s w j : Nat} (hs : s ≤ 2 ^ w - 1) (hj : j < w) :
    (2 ^ w - 1 - s).testBit j = !s.testBit j := by
  have hsum : (2 ^ w - 1 - s) + s = 2 ^ w - 1 := Nat.sub_add_cancel hs
  have aux : ∀ k a b, a + b = 2 ^ k - 1 → ∀ i < k, a.testBit i = !b.testBit i := by
    intro k
    induction k with
    | zero => intro _ _ _ i hi; omega
    | succ k ih =>
      intro a b hab i hi
      have hpos := Nat.two_pow_pos k
      have hpow : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [Nat.pow_succ]; omega
      rw [hpow] at hab
      have hpar : a % 2 + b % 2 = 1 := by
        have := congrArg (· % 2) hab
        omega
      have hdiv : a / 2 + b / 2 = 2 ^ k - 1 := by omega
      cases i with
      | zero =>
        simp only [Nat.testBit_zero]
        by_cases h0 : a % 2 = 0
        · have hb1 : b % 2 = 1 := by omega
          simp [h0, hb1]
        · have ha1 : a % 2 = 1 := by omega
          have hb0 : b % 2 = 0 := by omega
          simp [ha1, hb0]
      | succ i' =>
        rw [Nat.testBit_succ, Nat.testBit_succ]
        exact ih (a / 2) (b / 2) hdiv i' (by omega)
  exact aux w (2 ^ w - 1 - s) s hsum j hj

def lowBits (n : Nat) : Nat := (1 <<< n) - 1

theorem lowBits_eq (n : Nat) : lowBits n = 2 ^ n - 1 := by
  rw [lowBits, Nat.shiftLeft_eq, one_mul]

theorem lowBits_testBit (n j : Nat) : (lowBits n).testBit j = decide (j < n) := by
  rw [lowBits_eq, Nat.testBit_two_pow_sub_one]

def marks (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => marks p n + (1 <<< (p * n))

def repeatWord (p k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 1
    (fun i z => Nat.lor z (Nat.shiftLeft z (Nat.shiftLeft p i))) k

def pattern (p n : Nat) : Nat :=
  let k := Nat.log2 n
  let z := repeatWord p k
  Nat.lor z (Nat.shiftLeft z (Nat.mul p (Nat.sub n (Nat.shiftLeft 1 k))))

private theorem marks_lt (p n : Nat) (hp : 0 < p) : marks p n < 2 ^ (p * n) := by
  induction n with
  | zero => simp [marks]
  | succ n ih =>
    simp only [marks, Nat.shiftLeft_eq, one_mul, Nat.mul_succ, Nat.pow_add]
    have hpow : 1 < 2 ^ p := Nat.one_lt_two_pow hp.ne'
    have hpos : 0 < 2 ^ (p * n) := Nat.two_pow_pos _
    calc marks p n + 2 ^ (p * n)
        < 2 ^ (p * n) + 2 ^ (p * n) := by omega
      _ = 2 ^ (p * n) * 2 := by ring
      _ ≤ 2 ^ (p * n) * 2 ^ p := Nat.mul_le_mul_left _ hpow

theorem marks_append {p : Nat} (hp : 0 < p) (a b : Nat) :
    marks p a ||| (marks p b <<< (p * a)) = marks p (a + b) := by
  induction b with
  | zero => simp [marks]
  | succ b ih =>
    have hlt : marks p (a + b) < 2 ^ (p * (a + b)) := marks_lt p (a + b) hp
    have hbit_rhs : marks p (a + (b + 1)) = marks p (a + b) ||| (1 <<< (p * (a + b))) := by
      rw [show a + (b + 1) = (a + b) + 1 by omega, marks]
      rw [Nat.shiftLeft_eq, one_mul]
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_or, Nat.testBit_two_pow]
      by_cases hj : j = p * (a + b)
      · subst hj
        have hzero : (marks p (a + b)).testBit (p * (a + b)) = false :=
          Nat.testBit_lt_two_pow hlt
        simp only [hzero, Bool.false_or, decide_true]
        rw [Nat.add_comm, testBit_two_pow_add_gt hlt]
      · simp only [decide_eq_false (Ne.symm hj), Bool.or_false]
        by_cases hltj : j < p * (a + b)
        · rw [testBit_add_lt_two_pow_left hlt hltj]
        · have hgt : p * (a + b) < j := by omega
          have h1 : (marks p (a + b)).testBit j = false :=
            Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right (by omega) hgt.le))
          have h2 : (marks p (a + b) + 2 ^ (p * (a + b))).testBit j = false := by
            apply Nat.testBit_lt_two_pow
            calc marks p (a + b) + 2 ^ (p * (a + b))
                < 2 ^ (p * (a + b)) + 2 ^ (p * (a + b)) := by omega
              _ = 2 ^ (p * (a + b) + 1) := by rw [Nat.pow_succ]; ring
              _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
          rw [h1, h2]
    rw [hbit_rhs]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, marks, ← ih, Nat.testBit_or]
    have hsplit : (marks p b + (1 <<< (p * b))).testBit (j - p * a) =
        ((marks p b).testBit (j - p * a) || (1 <<< (p * b)).testBit (j - p * a)) := by
      have hlb : marks p b < 2 ^ (p * b) := marks_lt p b hp
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
      by_cases hk : j - p * a = p * b
      · rw [hk]
        have hz : (marks p b).testBit (p * b) = false := Nat.testBit_lt_two_pow hlb
        simp only [hz, Bool.false_or, decide_true]
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt hlb, Nat.zero_add]
        simp
      · simp only [decide_eq_false (Ne.symm hk), Bool.or_false]
        by_cases hltb : j - p * a < p * b
        · exact testBit_add_lt_two_pow_left hlb hltb
        · have h1 : (marks p b).testBit (j - p * a) = false :=
            Nat.testBit_lt_two_pow (hlb.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
          have h2 : (marks p b + 2 ^ (p * b)).testBit (j - p * a) = false := by
            apply Nat.testBit_lt_two_pow
            calc marks p b + 2 ^ (p * b)
                < 2 ^ (p * b) + 2 ^ (p * b) := by omega
              _ = 2 ^ (p * b + 1) := by rw [Nat.pow_succ]; ring
              _ ≤ 2 ^ (j - p * a) := Nat.pow_le_pow_right (by omega) (by omega)
          rw [h1, h2]
    rw [show p * (a + b) = p * a + p * b by ring]
    rw [Bool.or_assoc]
    congr 1
    by_cases hge : p * a ≤ j
    · simp only [decide_eq_true hge, Bool.true_and, hsplit, Bool.and_or_distrib_left]
      have htb_m : (marks p b <<< (p * a)).testBit j = (marks p b).testBit (j - p * a) := by
        rw [Nat.shiftLeft_eq]
        simpa using (testBit_add_mul_pow_ge (a := 0) (b := marks p b) (k := p * a) (j := j)
          (Nat.two_pow_pos _) hge)
      have h1 : (1 <<< (p * b)).testBit (j - p * a) = (1 <<< (p * a + p * b)).testBit j := by
        rw [Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq, one_mul,
          Nat.testBit_two_pow, Nat.testBit_two_pow]
        simp [show (p * b = j - p * a) ↔ (p * a + p * b = j) by omega]
      rw [htb_m, h1]
    · simp only [decide_eq_false hge, Bool.false_and]
      rw [Nat.shiftLeft_eq (marks p b) (p * a), Nat.shiftLeft_eq 1 (p * a + p * b), one_mul,
        Nat.testBit_two_pow]
      have htb_m : (marks p b * 2 ^ (p * a)).testBit j = false := by
        simpa using (testBit_add_mul_pow_lt (a := 0) (b := marks p b) (k := p * a) (j := j)
          (Nat.two_pow_pos _) (by omega))
      rw [htb_m, Bool.false_or]
      simp [show p * a + p * b ≠ j by omega]

private theorem marks_testBit {p n j : Nat} (hp : 0 < p) :
    (marks p n).testBit j = decide (j < p * n ∧ j % p = 0) := by
  induction n with
  | zero => simp [marks]
  | succ n ih =>
    have hlt : marks p n < 2 ^ (p * n) := marks_lt p n hp
    rw [marks, Nat.shiftLeft_eq, one_mul]
    by_cases hj : j < p * n
    · rw [testBit_add_lt_two_pow_left hlt hj, ih]
      simp [hj, show j < p * (n + 1) by rw [Nat.mul_succ]; omega]
    · by_cases heq : j = p * n
      · subst heq
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt hlt, Nat.zero_add]
        simp [Nat.mul_succ, hp]
      · have hgt : p * n < j := by omega
        have hf : (marks p n + 2 ^ (p * n)).testBit j = false := by
          apply Nat.testBit_lt_two_pow
          calc marks p n + 2 ^ (p * n)
              < 2 ^ (p * n) + 2 ^ (p * n) := by omega
            _ = 2 ^ (p * n + 1) := by rw [Nat.pow_succ]; ring
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        rw [hf]
        symm
        apply decide_eq_false
        intro ⟨h1, h2⟩
        have hd : p ∣ j := Nat.dvd_of_mod_eq_zero h2
        obtain ⟨q, rfl⟩ := hd
        have hq1 : n < q := by nlinarith
        have hq2 : q < n + 1 := by nlinarith
        omega

private theorem repeatWord_eq {p : Nat} (hp : 0 < p) (k : Nat) :
    repeatWord p k = marks p (2 ^ k) := by
  induction k with
  | zero => simp [repeatWord, marks]
  | succ k ih =>
    change repeatWord p k ||| (repeatWord p k <<< (p <<< k)) = _
    rw [ih, Nat.shiftLeft_eq p k, marks_append hp, Nat.pow_succ, Nat.mul_two]

theorem pattern_eq {p n : Nat} (hp : 0 < p) (hn : 0 < n) :
    pattern p n = marks p n := by
  unfold pattern
  dsimp only
  have hk : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn.ne'
  rw [repeatWord_eq hp]
  change marks p (2 ^ Nat.log2 n) |||
    (marks p (2 ^ Nat.log2 n) <<< (p * (n - 1 <<< Nat.log2 n))) = marks p n
  rw [Nat.shiftLeft_eq 1 (Nat.log2 n), one_mul]
  have hlt : n < 2 ^ (Nat.log2 n + 1) := (Nat.log2_lt hn.ne').mp (Nat.lt_succ_self _)
  have hle : n - 2 ^ Nat.log2 n ≤ 2 ^ Nat.log2 n := by
    rw [Nat.pow_succ] at hlt; omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, marks_testBit hp, marks_testBit hp, marks_testBit hp]
  by_cases h1 : j < p * (n - 2 ^ Nat.log2 n)
  · have h2 : j < p * 2 ^ Nat.log2 n := h1.trans_le (Nat.mul_le_mul_left p hle)
    have h3 : j < p * n := h2.trans_le (Nat.mul_le_mul_left p hk)
    have hng : ¬ p * (n - 2 ^ Nat.log2 n) ≤ j := not_le.mpr h1
    simp [h2, h3, hng]
  · have hge : p * (n - 2 ^ Nat.log2 n) ≤ j := not_lt.mp h1
    have hm : (j - p * (n - 2 ^ Nat.log2 n)) % p = j % p := by
      have hadd := congrArg (· % p) (Nat.add_sub_cancel' hge)
      simpa [Nat.add_mod, Nat.mul_mod_right] using hadd
    have hiff1 : j - p * (n - 2 ^ Nat.log2 n) < p * 2 ^ Nat.log2 n ↔ j < p * n := by
      have hma := Nat.mul_add p (n - 2 ^ Nat.log2 n) (2 ^ Nat.log2 n)
      rw [Nat.sub_add_cancel hk] at hma
      omega
    simp only [decide_eq_true hge, Bool.true_and, hm, hiff1]
    by_cases h2 : j < p * 2 ^ Nat.log2 n
    · have h3 : j < p * n := h2.trans_le (Nat.mul_le_mul_left p hk)
      simp [h2, h3]
    · simp [h2]

def oddMultMask (p start width : Nat) : Nat :=
  let r := (p - ((start + (p + 1) / 2) % p)) % p
  let n := (width + p - 1) / p
  (pattern p n <<< r) &&& lowBits width

theorem oddMultMask_testBit {p start width j : Nat}
    (hp : Odd p) (hw : 0 < width) (hj : j < width) :
    (oddMultMask p start width).testBit j = decide ((2 * (start + j) + 1) % p = 0) := by
  have hpp : 0 < p := hp.pos
  have hn_pos : 0 < (width + p - 1) / p := by
    apply Nat.div_pos
    · omega
    · exact hpp
  have hmul : width ≤ p * ((width + p - 1) / p) := by
    have h1 := Nat.div_add_mod (width + p - 1) p
    have h2 := Nat.mod_lt (width + p - 1) hpp
    omega
  let r := (p - ((start + (p + 1) / 2) % p)) % p
  have hr_lt : r < p := Nat.mod_lt _ hpp
  unfold oddMultMask
  rw [Nat.testBit_and, lowBits_testBit, decide_eq_true hj, Bool.and_true,
    Nat.testBit_shiftLeft, pattern_eq hpp hn_pos, marks_testBit hpp]
  have hr_spec : (2 * (start + j) + 1) % p = 0 ↔ j % p = r := by
    have haux : ∀ (m : Nat),
        (2 * (start + j) + 1) % (2 * m + 1) = 0 ↔
          j % (2 * m + 1) = (2 * m + 1 - (start + (m + 1)) % (2 * m + 1)) % (2 * m + 1) := by
      intro m
      have h2 : (2 * (start + j) + 1) % (2 * m + 1) =
          (2 * (start + j + (m + 1))) % (2 * m + 1) := by
        have : 2 * (start + j + (m + 1)) = 2 * (start + j) + 1 + (2 * m + 1) := by ring
        rw [this, Nat.add_mod_right]
      rw [h2]
      have hcop : Nat.Coprime 2 (2 * m + 1) := Nat.coprime_two_left.mpr ⟨m, rfl⟩
      have hdvd : (2 * m + 1) ∣ 2 * (start + j + (m + 1)) ↔
          (2 * m + 1) ∣ (start + j + (m + 1)) :=
        ⟨fun h => hcop.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h 2⟩
      rw [← Nat.dvd_iff_mod_eq_zero, hdvd, Nat.dvd_iff_mod_eq_zero]
      set q := 2 * m + 1
      have hq : 0 < q := by omega
      have ha : (start + (m + 1)) % q < q := Nat.mod_lt _ hq
      have hb : j % q < q := Nat.mod_lt _ hq
      have hadd : (start + j + (m + 1)) % q = ((start + (m + 1)) % q + j % q) % q := by
        rw [show start + j + (m + 1) = (start + (m + 1)) + j by ring, Nat.add_mod]
      rw [hadd]
      set x := (start + (m + 1)) % q
      set y := j % q
      by_cases hx0 : x = 0
      · simp [hx0, Nat.mod_eq_of_lt hb, Nat.mod_self]
      · have hsub_lt : q - x < q := by omega
        rw [Nat.mod_eq_of_lt hsub_lt]
        by_cases hsum : x + y < q
        · rw [Nat.mod_eq_of_lt hsum]; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    obtain ⟨m, rfl⟩ := hp
    have hr_eq : r = (2 * m + 1 - (start + (m + 1)) % (2 * m + 1)) % (2 * m + 1) := by
      dsimp only [r]
      rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
    rw [hr_eq]
    exact haux m
  by_cases hge : r ≤ j
  · have hlt_sub : j - r < p * ((width + p - 1) / p) := by omega
    have hiff : (j - r < p * ((width + p - 1) / p) ∧ (j - r) % p = 0) ↔
        (2 * (start + j) + 1) % p = 0 := by
      rw [hr_spec]
      constructor
      · intro ⟨_, h0⟩
        rw [← Nat.sub_add_cancel hge, Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt hr_lt]
      · intro he
        refine ⟨hlt_sub, ?_⟩
        have hm := congrArg (· % p) (Nat.sub_add_cancel hge)
        rw [Nat.add_mod, Nat.mod_eq_of_lt hr_lt, he] at hm
        have hltm : (j - r) % p < p := Nat.mod_lt _ hpp
        by_cases hsum : (j - r) % p + r < p
        · rw [Nat.mod_eq_of_lt hsum] at hm; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hm; omega
    have hd1 : decide (r ≤ j) = true := decide_eq_true hge
    change (decide (r ≤ j) && decide (j - r < p * ((width + p - 1) / p) ∧ (j - r) % p = 0)) = _
    rw [hd1, Bool.true_and]
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hiff)
  · have hd0 : decide (r ≤ j) = false := decide_eq_false hge
    change (decide (r ≤ j) && decide (j - r < p * ((width + p - 1) / p) ∧ (j - r) % p = 0)) = _
    rw [hd0, Bool.false_and]
    symm
    apply decide_eq_false
    rw [hr_spec]
    have hjlt : j < p := by omega
    rw [Nat.mod_eq_of_lt hjlt]
    omega

def sieveOr (start width : Nat) (ps : List Nat) : Nat :=
  ps.foldl (fun acc p => acc ||| oddMultMask p start width) 0

theorem sieveOr_testBit {start width j : Nat} {ps : List Nat}
    (hodd : ∀ p ∈ ps, Odd p) (hw : 0 < width) (hj : j < width) :
    (sieveOr start width ps).testBit j =
      decide (∃ p ∈ ps, (2 * (start + j) + 1) % p = 0) := by
  have aux : ∀ (acc : Nat) (qs : List Nat), (∀ p ∈ qs, Odd p) →
      (qs.foldl (fun a p => a ||| oddMultMask p start width) acc).testBit j =
        (acc.testBit j || decide (∃ p ∈ qs, (2 * (start + j) + 1) % p = 0)) := by
    intro acc qs
    induction qs generalizing acc with
    | nil => intro _; simp
    | cons p qs ih =>
      intro hq
      have hp := hq p (by simp)
      rw [List.foldl_cons, ih (acc ||| oddMultMask p start width) (fun q h => hq q (by simp [h])),
        Nat.testBit_or, oddMultMask_testBit hp hw hj]
      rw [Bool.or_assoc]
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, exists_eq_or_imp]
  unfold sieveOr
  simpa using aux 0 ps hodd

def primeMask (start width : Nat) (ps : List Nat) : Nat :=
  lowBits width &&& (lowBits width - sieveOr start width ps)

theorem primeMask_testBit {start width j : Nat} {ps : List Nat}
    (hstart : 1 ≤ start)
    (hodd : ∀ p ∈ ps, Odd p)
    (hlt : ∀ p ∈ ps, 1 < p ∧ p < 2 * start + 1)
    (hcov : ∀ q : Nat, q.Prime → 3 ≤ q → q * q ≤ 2 * (start + width - 1) + 1 → q ∈ ps)
    (hw : 0 < width) (hj : j < width) :
    (primeMask start width ps).testBit j = decide (Nat.Prime (2 * (start + j) + 1)) := by
  have hs_le : sieveOr start width ps ≤ lowBits width := by
    have hlt_pow : sieveOr start width ps < 2 ^ width := by
      apply lt_two_pow_of_testBit_eq_false
      intro k hk
      have aux : ∀ (acc : Nat) (qs : List Nat), acc.testBit k = false →
          (qs.foldl (fun a p => a ||| oddMultMask p start width) acc).testBit k = false := by
        intro acc qs
        induction qs generalizing acc with
        | nil => exact id
        | cons p qs ih =>
          intro ha
          apply ih
          rw [Nat.testBit_or, ha, Bool.false_or]
          unfold oddMultMask
          rw [Nat.testBit_and, lowBits_testBit, decide_eq_false (by omega), Bool.and_false]
      exact aux 0 ps (Nat.zero_testBit k)
    rw [lowBits_eq]
    omega
  have hsub_bit : (lowBits width - sieveOr start width ps).testBit j =
      !(sieveOr start width ps).testBit j := by
    rw [lowBits_eq] at hs_le ⊢
    exact testBit_sub_from_all_ones hs_le hj
  unfold primeMask
  rw [Nat.testBit_and, lowBits_testBit, decide_eq_true hj, Bool.true_and,
    hsub_bit, sieveOr_testBit hodd hw hj]
  have hn_odd : ¬ 2 ∣ (2 * (start + j) + 1) := by omega
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_exists, not_and]
  constructor
  · intro hno
    rw [Nat.prime_def_minFac]
    refine ⟨by omega, ?_⟩
    by_contra hne
    have hnotp : ¬ (2 * (start + j) + 1).Prime := by
      intro hpr
      have := hpr.minFac_eq
      exact hne this
    by_cases h1 : 2 * (start + j) + 1 = 1
    · exact absurd h1 (by omega)
    set q := (2 * (start + j) + 1).minFac
    have hqp : q.Prime := Nat.minFac_prime h1
    have hqd : q ∣ 2 * (start + j) + 1 := Nat.minFac_dvd _
    have hq2 : q ≠ 2 := fun e => hn_odd (e ▸ hqd)
    have hq3 : 3 ≤ q := by have := hqp.two_le; omega
    have hqsq : q * q ≤ 2 * (start + j) + 1 := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnotp
    have hmem : q ∈ ps := hcov q hqp hq3 (by omega)
    exact hno q hmem (Nat.mod_eq_zero_of_dvd hqd)
  · intro hpr p hp hmod
    have ⟨hp1, hpl⟩ := hlt p hp
    have hd : p ∣ 2 * (start + j) + 1 := Nat.dvd_of_mod_eq_zero hmod
    rcases hpr.eq_one_or_self_of_dvd p hd with h1 | heq <;> omega

-- Generic SWAR popcount over width w = 2^k (32 <= w <= 2^30)
def bitSum (w x : Nat) : Nat := ∑ j ∈ Finset.range w, (x.testBit j).toNat

def laneSum (s n x : Nat) : Nat := ∑ i ∈ Finset.range n, (x >>> (s * i)) % 2 ^ s

theorem laneSum_one (w x : Nat) : laneSum 1 w x = bitSum w x := by
  unfold laneSum bitSum
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [one_mul, pow_one, Nat.shiftRight_eq_div_pow]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hm := Nat.mod_lt (x / 2 ^ i) (by decide : 0 < 2)
  interval_cases (x / 2 ^ i) % 2 <;> simp

private theorem repMask_testBit (s n j : Nat) (hs : 0 < s) (hj : j < 2 * s * n) :
    (((1 <<< (2 * s * n)) - 1) / ((1 <<< s) + 1)).testBit j = decide ((j / s) % 2 = 0) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hstep : 2 * s * (n + 1) = 2 * s * n + 2 * s := by ring
    have hdvd : (2 ^ s + 1) ∣ (2 ^ (2 * s * n) - 1) := by
      have aux : ∀ k, (2 ^ s + 1) ∣ (2 ^ (2 * s * k) - 1) := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          have h1 : 2 ^ (2 * s * (k + 1)) - 1 =
              (2 ^ (2 * s * k) - 1) + 2 ^ (2 * s * k) * (2 ^ (2 * s) - 1) := by
            have ha := Nat.one_le_two_pow (n := 2 * s * k)
            have hb := Nat.one_le_two_pow (n := 2 * s)
            rw [show 2 * s * (k + 1) = 2 * s * k + 2 * s by ring, Nat.pow_add]
            zify [ha, hb, Nat.one_le_two_pow (n := 2 * s * k + 2 * s)]
            have hge : 1 ≤ 2 ^ (2 * s * k) * 2 ^ (2 * s) := Nat.mul_pos ha hb
            rw [Nat.cast_sub hge]
            push_cast; ring
          have h2 : 2 ^ (2 * s) - 1 = (2 ^ s + 1) * (2 ^ s - 1) := by
            have h := Nat.one_le_two_pow (n := s)
            have h2s : 1 ≤ 2 ^ (2 * s) := Nat.one_le_two_pow
            zify [h, h2s]
            rw [show (2 : ℤ) ^ (2 * s) = ((2 : ℤ) ^ s) * ((2 : ℤ) ^ s) by rw [← pow_add, show s + s = 2 * s by ring]]
            ring
          rw [h1, h2]
          exact dvd_add ihk (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      exact aux n
    have hquot : ((2 ^ (2 * s * (n + 1)) - 1) / (2 ^ s + 1)) =
        ((2 ^ (2 * s * n) - 1) / (2 ^ s + 1)) + 2 ^ (2 * s * n) * (2 ^ s - 1) := by
      have ha := Nat.one_le_two_pow (n := 2 * s * n)
      have h1 : 2 ^ (2 * s * (n + 1)) - 1 =
          (2 ^ (2 * s * n) - 1) + (2 ^ (2 * s * n) * (2 ^ s - 1)) * (2 ^ s + 1) := by
        have hb := Nat.one_le_two_pow (n := s)
        have htot : 1 ≤ 2 ^ (2 * s * (n + 1)) := Nat.one_le_two_pow
        zify [ha, hb, htot]
        have : (2 : ℤ) ^ (2 * s * (n + 1)) = (2 : ℤ) ^ (2 * s * n) * ((2 : ℤ) ^ s * (2 : ℤ) ^ s) := by
          rw [← pow_add, ← pow_add, show 2 * s * n + (s + s) = 2 * s * (n + 1) by ring]
        rw [this]; ring
      rw [h1, Nat.add_mul_div_right _ _ (by positivity)]
    have hlt_prev : (2 ^ (2 * s * n) - 1) / (2 ^ s + 1) < 2 ^ (2 * s * n) := by
      exact (Nat.div_le_self _ _).trans_lt (by have := Nat.two_pow_pos (2 * s * n); omega)
    rw [Nat.shiftLeft_eq 1 (2 * s * (n + 1)), one_mul, Nat.shiftLeft_eq 1 s, one_mul, hquot]
    by_cases hlow : j < 2 * s * n
    · rw [show 2 ^ (2 * s * n) * (2 ^ s - 1) = (2 ^ s - 1) * 2 ^ (2 * s * n) by ring]
      rw [testBit_add_mul_pow_lt hlt_prev hlow]
      simpa [Nat.shiftLeft_eq] using ih hlow
    · have hge : 2 * s * n ≤ j := by omega
      have hdiv : ((2 ^ (2 * s * n) - 1) / (2 ^ s + 1) + 2 ^ (2 * s * n) * (2 ^ s - 1)).testBit j =
          (2 ^ s - 1).testBit (j - 2 * s * n) := by
        rw [show 2 ^ (2 * s * n) * (2 ^ s - 1) = (2 ^ s - 1) * 2 ^ (2 * s * n) by ring]
        exact testBit_add_mul_pow_ge hlt_prev hge
      rw [hdiv, Nat.testBit_two_pow_sub_one]
      have hq : j / s = 2 * n + (j - 2 * s * n) / s := by
        have h1 : j = s * (2 * n) + (j - 2 * s * n) := by
          have : s * (2 * n) = 2 * s * n := by ring
          omega
        conv_lhs => rw [h1]
        have := Nat.mul_add_div hs (2 * n) (j - 2 * s * n)
        rw [show s * (2 * n) = 2 * s * n by ring] at this ⊢
        exact this
      rw [hq]
      congr 1
      have hsub_lt : j - 2 * s * n < 2 * s := by omega
      by_cases hb : j - 2 * s * n < s
      · have hd0 : (j - 2 * s * n) / s = 0 := Nat.div_eq_of_lt hb
        simp [hd0, hb]
      · have hd1 : (j - 2 * s * n) / s = 1 :=
          Nat.div_eq_of_lt_le (by simpa using (show s ≤ j - 2 * s * n by omega))
            (by omega)
        simp [hd1, hb]

private theorem swarMask_lane (s n x i : Nat) (hs : 0 < s) (hi : i < n) :
    let m := ((1 <<< (2 * s * n)) - 1) / ((1 <<< s) + 1)
    ((x &&& m) >>> (2 * s * i)) % 2 ^ (2 * s) = (x >>> (s * (2 * i))) % 2 ^ s := by
  intro m
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and]
  by_cases hj1 : j < s
  · have hj2 : j < 2 * s := by omega
    have hlt : 2 * s * i + j < 2 * s * n := by nlinarith
    have hmb : m.testBit (2 * s * i + j) = true := by
      rw [repMask_testBit s n _ hs hlt]
      apply decide_eq_true
      have hq : (2 * s * i + j) / s = 2 * i + j / s := by
        rw [show 2 * s * i = s * (2 * i) by ring, Nat.mul_add_div hs]
      rw [hq, Nat.div_eq_of_lt hj1]
      omega
    rw [hmb, Bool.and_true, show 2 * s * i + j = s * (2 * i) + j by ring]
    simp [hj1, hj2]
  · by_cases hj2 : j < 2 * s
    · have hlt : 2 * s * i + j < 2 * s * n := by nlinarith
      have hmb : m.testBit (2 * s * i + j) = false := by
        rw [repMask_testBit s n _ hs hlt]
        apply decide_eq_false
        have hq : (2 * s * i + j) / s = 2 * i + j / s := by
          rw [show 2 * s * i = s * (2 * i) by ring, Nat.mul_add_div hs]
        have hjd : j / s = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hq, hjd]
        omega
      rw [hmb, Bool.and_false]
      simp [hj1, hj2]
    · simp [hj1, hj2]

private theorem add_lane_eq (B n : Nat) (hB : 0 < B) (a b : Nat)
    (ha : ∀ i < n, (a / B ^ i) % B + (b / B ^ i) % B < B) :
    ∀ i < n, ((a + b) / B ^ i) % B = (a / B ^ i) % B + (b / B ^ i) % B := by
  induction n generalizing a b with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    have h0 : a % B + b % B < B := by simpa using ha 0 (by omega)
    have hq_add : (a + b) / B = a / B + b / B := by
      have ha1 := Nat.div_add_mod a B
      have hb1 := Nat.div_add_mod b B
      have : a + b = B * (a / B + b / B) + (a % B + b % B) := by nlinarith
      rw [this, Nat.mul_add_div hB, Nat.div_eq_of_lt h0, Nat.add_zero]
    cases i with
    | zero =>
      simp only [pow_zero, Nat.div_one] at h0 ⊢
      have ha1 := Nat.div_add_mod a B
      have hb1 := Nat.div_add_mod b B
      have : a + b = B * (a / B + b / B) + (a % B + b % B) := by nlinarith
      rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
    | succ k =>
      have hdiv : ∀ z j, z / B ^ (j + 1) = (z / B) / B ^ j := by
        intro z j; rw [pow_succ', Nat.div_div_eq_div_mul]
      rw [hdiv (a + b) k, hdiv a k, hdiv b k, hq_add]
      apply ih (a / B) (b / B)
      · intro j hj
        have := ha (j + 1) (by omega)
        rwa [hdiv a j, hdiv b j] at this
      · omega

theorem swarStep_laneSum (s n x c : Nat) (hs : 0 < s)
    (hcap : ∀ i < 2 * n, (x >>> (s * i)) % 2 ^ s ≤ c)
    (hfit : 2 * c < 2 ^ (2 * s)) :
    let m := ((1 <<< (2 * s * n)) - 1) / ((1 <<< s) + 1)
    let y := (x &&& m) + ((x >>> s) &&& m)
    laneSum (2 * s) n y = laneSum s (2 * n) x ∧
      ∀ i < n, (y >>> (2 * s * i)) % 2 ^ (2 * s) ≤ 2 * c := by
  intro m y
  let a := x &&& m
  let b := (x >>> s) &&& m
  have hB : 0 < 2 ^ (2 * s) := Nat.two_pow_pos _
  have ha_eq : ∀ i < n, (a / (2 ^ (2 * s)) ^ i) % 2 ^ (2 * s) = (x >>> (s * (2 * i))) % 2 ^ s := by
    intro i hi
    rw [← Nat.pow_mul, ← Nat.shiftRight_eq_div_pow]
    exact swarMask_lane s n x i hs hi
  have hb_eq : ∀ i < n, (b / (2 ^ (2 * s)) ^ i) % 2 ^ (2 * s) = (x >>> (s * (2 * i + 1))) % 2 ^ s := by
    intro i hi
    rw [← Nat.pow_mul, ← Nat.shiftRight_eq_div_pow]
    have hsr : b >>> (2 * s * i) % 2 ^ (2 * s) = (x >>> s) >>> (s * (2 * i)) % 2 ^ s :=
      swarMask_lane s n (x >>> s) i hs hi
    rw [hsr, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      ← Nat.pow_add, ← Nat.shiftRight_eq_div_pow, show s + s * (2 * i) = s * (2 * i + 1) by ring]
  have hsum_fit : ∀ i < n,
      (a / (2 ^ (2 * s)) ^ i) % 2 ^ (2 * s) + (b / (2 ^ (2 * s)) ^ i) % 2 ^ (2 * s) < 2 ^ (2 * s) := by
    intro i hi
    rw [ha_eq i hi, hb_eq i hi]
    have h1 := hcap (2 * i) (by omega)
    have h2 := hcap (2 * i + 1) (by omega)
    omega
  have hlane : ∀ i < n, (y >>> (2 * s * i)) % 2 ^ (2 * s) =
      (x >>> (s * (2 * i))) % 2 ^ s + (x >>> (s * (2 * i + 1))) % 2 ^ s := by
    intro i hi
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]
    rw [add_lane_eq (2 ^ (2 * s)) n hB a b hsum_fit i hi, ha_eq i hi, hb_eq i hi]
  constructor
  · unfold laneSum
    rw [show 2 * n = n * 2 by ring]
    have aux : ∀ k ≤ n, (∑ i ∈ Finset.range k, ((x >>> (s * (2 * i))) % 2 ^ s + (x >>> (s * (2 * i + 1))) % 2 ^ s)) =
        ∑ i ∈ Finset.range (2 * k), (x >>> (s * i)) % 2 ^ s := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Finset.sum_range_succ, ihk (by omega), show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
        omega
    rw [show n * 2 = 2 * n by ring, ← aux n le_rfl]
    exact Finset.sum_congr rfl fun i hi => hlane i (Finset.mem_range.mp hi)
  · intro i hi
    rw [hlane i hi]
    have h1 := hcap (2 * i) (by omega)
    have h2 := hcap (2 * i + 1) (by omega)
    omega

theorem laneSum_mod_mersenne (s n x : Nat) (_hs : 0 < s)
    (hx : x < 2 ^ (s * n)) (hsum : laneSum s n x < 2 ^ s - 1) :
    x % (2 ^ s - 1) = laneSum s n x := by
  have hmod_eq : x % (2 ^ s - 1) = laneSum s n x % (2 ^ s - 1) := by
    induction n generalizing x with
    | zero =>
      simp only [Nat.mul_zero, pow_zero] at hx
      have hx0 : x = 0 := by omega
      simp [hx0, laneSum]
    | succ n ih =>
      have hB : 0 < 2 ^ s := Nat.two_pow_pos s
      have hq_lt : x / 2 ^ s < 2 ^ (s * n) := by
        rw [Nat.div_lt_iff_lt_mul hB, ← Nat.pow_add, show s * n + s = s * (n + 1) by ring]
        exact hx
      have hM : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      have hmod_pow : (2 ^ s) % (2 ^ s - 1) = 1 % (2 ^ s - 1) := by
        calc 2 ^ s % (2 ^ s - 1)
            = (1 + (2 ^ s - 1)) % (2 ^ s - 1) := by congr 1; omega
          _ = 1 % (2 ^ s - 1) := Nat.add_mod_right _ _
      have hx_split : x = x % 2 ^ s + 2 ^ s * (x / 2 ^ s) := (Nat.mod_add_div x (2 ^ s)).symm
      have hls : laneSum s (n + 1) x = x % 2 ^ s + laneSum s n (x / 2 ^ s) := by
        unfold laneSum
        rw [Finset.sum_range_succ', Nat.mul_zero, Nat.shiftRight_zero, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
          ← Nat.pow_add, show s + s * i = s * (i + 1) by ring]
      have ih' := ih (x / 2 ^ s) hq_lt (by omega)
      rw [hls]
      conv_lhs => rw [hx_split]
      rw [Nat.add_mod, Nat.mul_mod, hmod_pow, ← Nat.mul_mod, one_mul, ← Nat.add_mod]
      rw [Nat.add_mod (x % 2 ^ s) (x / 2 ^ s), ih', ← Nat.add_mod]
  rw [hmod_eq, Nat.mod_eq_of_lt hsum]

-- Specialized SWAR popcount for width w (multiple of 32, w < 2^32 - 1)
def swarPop (w x : Nat) : Nat :=
  let m1 := ((1 <<< w) - 1) / 3
  let m2 := ((1 <<< w) - 1) / 5
  let m4 := ((1 <<< w) - 1) / 17
  let m8 := ((1 <<< w) - 1) / 257
  let m16 := ((1 <<< w) - 1) / 65537
  let x1 := (x &&& m1) + ((x >>> 1) &&& m1)
  let x2 := (x1 &&& m2) + ((x1 >>> 2) &&& m2)
  let x3 := (x2 &&& m4) + ((x2 >>> 4) &&& m4)
  let x4 := (x3 &&& m8) + ((x3 >>> 8) &&& m8)
  let x5 := (x4 &&& m16) + ((x4 >>> 16) &&& m16)
  x5 % ((1 <<< 32) - 1)

private theorem swarPop_lt (s n x c : Nat) (hs : 0 < s)
    (hcap : ∀ i < 2 * n, (x >>> (s * i)) % 2 ^ s ≤ c) (hfit : 2 * c < 2 ^ (2 * s)) :
    let m := ((1 <<< (2 * s * n)) - 1) / ((1 <<< s) + 1)
    ((x &&& m) + ((x >>> s) &&& m)) < 2 ^ (2 * s * n) := by
  intro m
  let a := x &&& m
  let b := (x >>> s) &&& m
  have hlt_m : m < 2 ^ (2 * s * n) := by
    have h1 : (1 <<< (2 * s * n)) - 1 < 2 ^ (2 * s * n) := by
      rw [Nat.shiftLeft_eq, one_mul]; have := Nat.two_pow_pos (2 * s * n); omega
    exact (Nat.div_le_self _ _).trans_lt h1
  have ha_lt : a < 2 ^ (2 * s * n) := (Nat.and_le_right).trans_lt hlt_m
  have hb_lt : b < 2 ^ (2 * s * n) := (Nat.and_le_right).trans_lt hlt_m
  have hB : 0 < 2 ^ (2 * s) := Nat.two_pow_pos _
  have aux : ∀ k ≤ n, ∀ p q, p < (2 ^ (2 * s)) ^ k → q < (2 ^ (2 * s)) ^ k →
      (∀ i < k, (p / (2 ^ (2 * s)) ^ i) % 2 ^ (2 * s) + (q / (2 ^ (2 * s)) ^ i) % 2 ^ (2 * s) < 2 ^ (2 * s)) →
      p + q < (2 ^ (2 * s)) ^ k := by
    intro k hk
    induction k with
    | zero => intro p q hp hq _; simp at hp hq; simp [hp, hq]
    | succ k ihk =>
      intro p q hp hq hf
      have h0 : p % 2 ^ (2 * s) + q % 2 ^ (2 * s) < 2 ^ (2 * s) := by simpa using hf 0 (by omega)
      have hq_p : p / 2 ^ (2 * s) < (2 ^ (2 * s)) ^ k := by
        rwa [Nat.div_lt_iff_lt_mul hB, ← pow_succ]
      have hq_q : q / 2 ^ (2 * s) < (2 ^ (2 * s)) ^ k := by
        rwa [Nat.div_lt_iff_lt_mul hB, ← pow_succ]
      have hdiv_add := ihk (by omega) (p / 2 ^ (2 * s)) (q / 2 ^ (2 * s)) hq_p hq_q (fun i hi => by
        have := hf (i + 1) (by omega)
        simpa [pow_succ', Nat.div_div_eq_div_mul] using this)
      have hp1 := Nat.div_add_mod p (2 ^ (2 * s))
      have hq1 := Nat.div_add_mod q (2 ^ (2 * s))
      have hpow : (2 ^ (2 * s)) ^ (k + 1) = 2 ^ (2 * s) * (2 ^ (2 * s)) ^ k := by rw [pow_succ']
      nlinarith
  rw [show 2 * s * n = (2 * s) * n from rfl, Nat.pow_mul]
  apply aux n le_rfl a b (by rwa [← Nat.pow_mul]) (by rwa [← Nat.pow_mul])
  intro i hi
  rw [← Nat.pow_mul, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow]
  rw [swarMask_lane s n x i hs hi]
  have hb : b >>> (2 * s * i) % 2 ^ (2 * s) = (x >>> (s * (2 * i + 1))) % 2 ^ s := by
    have hsr : b >>> (2 * s * i) % 2 ^ (2 * s) = (x >>> s) >>> (s * (2 * i)) % 2 ^ s :=
      swarMask_lane s n (x >>> s) i hs hi
    rw [hsr, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      ← Nat.pow_add, ← Nat.shiftRight_eq_div_pow, show s + s * (2 * i) = s * (2 * i + 1) by ring]
  rw [hb]
  have h1 := hcap (2 * i) (by omega)
  have h2 := hcap (2 * i + 1) (by omega)
  omega

theorem swarPop_eq {w x : Nat} (hd : 32 ∣ w) (hw : w < 2 ^ 32 - 1) :
    swarPop w x = bitSum w x := by
  obtain ⟨n, rfl⟩ := hd
  let m1 := ((1 <<< (32 * n)) - 1) / 3
  let m2 := ((1 <<< (32 * n)) - 1) / 5
  let m4 := ((1 <<< (32 * n)) - 1) / 17
  let m8 := ((1 <<< (32 * n)) - 1) / 257
  let m16 := ((1 <<< (32 * n)) - 1) / 65537
  let x1 := (x &&& m1) + ((x >>> 1) &&& m1)
  let x2 := (x1 &&& m2) + ((x1 >>> 2) &&& m2)
  let x3 := (x2 &&& m4) + ((x2 >>> 4) &&& m4)
  let x4 := (x3 &&& m8) + ((x3 >>> 8) &&& m8)
  let x5 := (x4 &&& m16) + ((x4 >>> 16) &&& m16)
  have h1 : ∀ i < 2 * (16 * n), (x >>> (1 * i)) % 2 ^ 1 ≤ 1 := fun i _ => by
    have := Nat.mod_lt (x >>> i) (by decide : 0 < 2); omega
  obtain ⟨ls1, hc1⟩ := swarStep_laneSum 1 (16 * n) x 1 (by decide) h1 (by decide)
  have ls1' : laneSum 2 (16 * n) x1 = laneSum 1 (32 * n) x := by
    simpa [m1, x1, show 2 * 1 * (16 * n) = 32 * n by ring, show (1 <<< 1) + 1 = 3 by decide,
      show 2 * (16 * n) = 32 * n by ring] using ls1
  have hc1' : ∀ i < 2 * (8 * n), (x1 >>> (2 * i)) % 2 ^ 2 ≤ 2 := fun i hi => by
    simpa [m1, x1, show 2 * 1 * (16 * n) = 32 * n by ring, show (1 <<< 1) + 1 = 3 by decide]
      using hc1 i (by omega)
  obtain ⟨ls2, hc2⟩ := swarStep_laneSum 2 (8 * n) x1 2 (by decide) hc1' (by decide)
  have ls2' : laneSum 4 (8 * n) x2 = laneSum 2 (16 * n) x1 := by
    simpa [m2, x2, show 2 * 2 * (8 * n) = 32 * n by ring, show (1 <<< 2) + 1 = 5 by decide,
      show 2 * (8 * n) = 16 * n by ring] using ls2
  have hc2' : ∀ i < 2 * (4 * n), (x2 >>> (4 * i)) % 2 ^ 4 ≤ 4 := fun i hi => by
    simpa [m2, x2, show 2 * 2 * (8 * n) = 32 * n by ring, show (1 <<< 2) + 1 = 5 by decide]
      using hc2 i (by omega)
  obtain ⟨ls3, hc3⟩ := swarStep_laneSum 4 (4 * n) x2 4 (by decide) hc2' (by decide)
  have ls3' : laneSum 8 (4 * n) x3 = laneSum 4 (8 * n) x2 := by
    simpa [m4, x3, show 2 * 4 * (4 * n) = 32 * n by ring, show (1 <<< 4) + 1 = 17 by decide,
      show 2 * (4 * n) = 8 * n by ring] using ls3
  have hc3' : ∀ i < 2 * (2 * n), (x3 >>> (8 * i)) % 2 ^ 8 ≤ 8 := fun i hi => by
    simpa [m4, x3, show 2 * 4 * (4 * n) = 32 * n by ring, show (1 <<< 4) + 1 = 17 by decide]
      using hc3 i (by omega)
  obtain ⟨ls4, hc4⟩ := swarStep_laneSum 8 (2 * n) x3 8 (by decide) hc3' (by decide)
  have ls4' : laneSum 16 (2 * n) x4 = laneSum 8 (4 * n) x3 := by
    simpa [m8, x4, show 2 * 8 * (2 * n) = 32 * n by ring, show (1 <<< 8) + 1 = 257 by decide,
      show 2 * (2 * n) = 4 * n by ring] using ls4
  have hc4' : ∀ i < 2 * n, (x4 >>> (16 * i)) % 2 ^ 16 ≤ 16 := fun i hi => by
    simpa [m8, x4, show 2 * 8 * (2 * n) = 32 * n by ring, show (1 <<< 8) + 1 = 257 by decide]
      using hc4 i (by omega)
  obtain ⟨ls5, _⟩ := swarStep_laneSum 16 n x4 16 (by decide) hc4' (by decide)
  have ls5' : laneSum 32 n x5 = laneSum 16 (2 * n) x4 := by
    simpa [m16, x5, show 2 * 16 * n = 32 * n by ring, show (1 <<< 16) + 1 = 65537 by decide] using ls5
  have hlt5 : x5 < 2 ^ (32 * n) := by
    simpa [m16, x5, show 2 * 16 * n = 32 * n by ring, show (1 <<< 16) + 1 = 65537 by decide]
      using swarPop_lt 16 n x4 16 (by decide) hc4' (by decide)
  have hsum_eq : laneSum 32 n x5 = bitSum (32 * n) x :=
    ls5'.trans (ls4'.trans (ls3'.trans (ls2'.trans (ls1'.trans (laneSum_one _ _)))))
  have hsum_le : bitSum (32 * n) x ≤ 32 * n := by
    unfold bitSum
    calc ∑ j ∈ Finset.range (32 * n), (x.testBit j).toNat
        ≤ ∑ _j ∈ Finset.range (32 * n), 1 := Finset.sum_le_sum fun j _ => by cases x.testBit j <;> decide
      _ = 32 * n := by simp
  have hm_eq := laneSum_mod_mersenne 32 n x5 (by decide) hlt5 (by omega)
  change x5 % ((1 <<< 32) - 1) = bitSum (32 * n) x
  rw [Nat.shiftLeft_eq 1 32, one_mul]
  exact hm_eq.trans hsum_eq

theorem bitSum_eq_card (w x : Nat) :
    bitSum w x = ((Finset.range w).filter (fun j => x.testBit j = true)).card := by
  unfold bitSum
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases x.testBit j <;> simp

-- Block count helper connecting `swarPop (pm &&& dm)` to exact prime count in [2*start+1, 2*(start+width)+1)
def blockCount (start width d : Nat) (pm : Nat) : Nat :=
  let dm := oddMultMask d (start + 1) width
  ((Finset.range width).filter (fun j =>
    pm.testBit j = true ∧ dm.testBit j = true)).card

theorem blockCount_eq_swar {start width d pm : Nat}
    (hd : 32 ∣ width) (hw : width < 2 ^ 32 - 1) :
    swarPop width (pm &&& oddMultMask d (start + 1) width) = blockCount start width d pm := by
  rw [swarPop_eq hd hw, bitSum_eq_card, blockCount]
  congr 1
  ext j
  simp [Nat.testBit_and]

theorem blockCount_eq_primes {start width d pm : Nat}
    (hstart : 2 ≤ start) (hodd : Odd d) (hw : 0 < width)
    (hpm : ∀ j < width, pm.testBit j = decide (Nat.Prime (2 * (start + j) + 1))) :
    blockCount start width d pm =
      ((Finset.Ico (2 * start) (2 * (start + width))).filter
        (fun p => p.Prime ∧ d ∣ p + 2)).card := by
  have h1 : blockCount start width d pm =
      ((Finset.range width).filter (fun j =>
        Nat.Prime (2 * (start + j) + 1) ∧ d ∣ (2 * (start + j) + 1) + 2)).card := by
    unfold blockCount
    refine congrArg Finset.card (Finset.ext fun j => ?_)
    simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun hj => ?_
    rw [hpm j hj, oddMultMask_testBit hodd hw hj]
    have hEq : 2 * (start + 1 + j) + 1 = 2 * (start + j) + 1 + 2 := by ring
    rw [hEq, decide_eq_true_eq, decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero]
  rw [h1]
  apply Finset.card_bij (fun j _ => 2 * (start + j) + 1)
  · intro j hj
    obtain ⟨hj1, hpr, hd⟩ := Finset.mem_filter.mp hj
    rw [Finset.mem_range] at hj1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hpr, hd⟩
  · intro j1 _ j2 _ he
    omega
  · intro p hp
    obtain ⟨hmem, hpr, hd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hmem
    have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hpr.odd_of_ne_two (by omega))
    refine ⟨(p - 2 * start - 1) / 2, ?_, by omega⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by rwa [show 2 * (start + (p - 2 * start - 1) / 2) + 1 = p by omega],
      by rwa [show 2 * (start + (p - 2 * start - 1) / 2) + 1 = p by omega]⟩

noncomputable def twinTarget (X : Nat) : ℝ :=
  ∑ p ∈ (Finset.Ico X (2 * X)).filter Nat.Prime,
    Real.log p * ∑ d ∈ (p + 2).divisors.filter (fun d => d ^ 3 ≤ X),
      (moebius d : ℝ) * (Real.log X / 3 - Real.log d)

noncomputable def twinPrimeApSum (a b d : Nat) : ℝ :=
  ∑ p ∈ (Finset.Ico a b).filter (fun p => p.Prime ∧ d ∣ p + 2), Real.log p

theorem twinTarget_eq_sum_d {X : Nat} (hX : 128 ≤ X) :
    let dmax := Nat.floor ((X : ℝ) ^ (1 / 3 : ℝ))
    let ds := (Finset.Icc 1 dmax).filter (fun d => Odd d ∧ Squarefree d)
    twinTarget X = ∑ d ∈ ds, (moebius d : ℝ) * (Real.log X / 3 - Real.log d) *
      twinPrimeApSum X (2 * X) d := by
  intro dmax ds
  have hcut : ∀ d : Nat, d ^ 3 ≤ X ↔ d ≤ dmax := by
    intro d
    have h0 : 0 ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by positivity
    have hcube : ((X : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = X := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
      norm_num
    rw [show dmax = Nat.floor ((X : ℝ) ^ (1 / 3 : ℝ)) from rfl, Nat.le_floor_iff h0]
    rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg d) h0 (by decide : 3 ≠ 0), hcube]
    exact_mod_cast Iff.rfl
  unfold twinTarget twinPrimeApSum
  simp_rw [Finset.mul_sum]
  have hrw : ∀ p ∈ (Finset.Ico X (2 * X)).filter Nat.Prime,
      (∑ d ∈ (p + 2).divisors.filter (fun d => d ^ 3 ≤ X),
        Real.log p * ((moebius d : ℝ) * (Real.log X / 3 - Real.log d))) =
      ∑ d ∈ ds, if d ∣ p + 2 then
        (moebius d : ℝ) * (Real.log X / 3 - Real.log d) * Real.log p else 0 := by
    intro p hp
    obtain ⟨hmem, hpr⟩ := Finset.mem_filter.mp hp
    have hpl : X ≤ p := (Finset.mem_Ico.mp hmem).1
    have hpodd : Odd p := hpr.odd_of_ne_two (by omega)
    let f : Nat → ℝ := fun d =>
      (moebius d : ℝ) * (Real.log X / 3 - Real.log d) * Real.log p
    have hlhs : (∑ d ∈ (p + 2).divisors.filter (fun d => d ^ 3 ≤ X),
        Real.log p * ((moebius d : ℝ) * (Real.log X / 3 - Real.log d))) =
        ∑ d ∈ (p + 2).divisors.filter (fun d => d ^ 3 ≤ X), f d :=
      Finset.sum_congr rfl fun d _ => by dsimp [f]; ring
    rw [hlhs, ← Finset.sum_filter]
    let A := ((p + 2).divisors.filter (fun d => d ^ 3 ≤ X)).filter Squarefree
    have hA1 : (∑ d ∈ (p + 2).divisors.filter (fun d => d ^ 3 ≤ X), f d) =
        ∑ d ∈ A, f d := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro d hd hnot
      have hnsq : ¬ Squarefree d := fun hs => hnot (Finset.mem_filter.mpr ⟨hd, hs⟩)
      simp [f, moebius_eq_zero_of_not_squarefree hnsq]
    have hA2 : A = ds.filter (fun d => d ∣ p + 2) := by
      ext d
      simp only [A, ds, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc, hcut]
      constructor
      · rintro ⟨⟨⟨hdvd, _⟩, hdc⟩, hsq⟩
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
        have hdodd : Odd d := by
          obtain ⟨k, hk⟩ := hpodd
          by_contra hno
          have h2 : 2 ∣ d := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hno)
          have h2p : 2 ∣ p + 2 := dvd_trans h2 hdvd
          omega
        exact ⟨⟨⟨hd1, hdc⟩, hdodd, hsq⟩, hdvd⟩
      · rintro ⟨⟨⟨_, hdc⟩, _, hsq⟩, hdvd⟩
        exact ⟨⟨⟨hdvd, by omega⟩, hdc⟩, hsq⟩
    rw [hA1, hA2]
  rw [Finset.sum_congr rfl hrw, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.sum_filter, Finset.filter_filter]

-- Integer-scaled lower bound for an entire dyadic block interval [lo, hi)
open Conjectures.Goldbach.GmUnsmoothPsiApAux in
def stepLower (lo hi : Nat) (d c : Nat) : Int :=
  let logXlo : Int := logLo lo
  let logXhi : Int := logHi hi
  let logPlo : Int := logLo lo
  let logPhi : Int := logHi (2 * hi)
  if 3 * (logHi d : Int) ≤ logXlo then
    if moebius d = 1 then
      (logXlo - 3 * (logHi d : Int)) * (c : Int) * logPlo
    else if moebius d = -1 then
      -((logXhi - 3 * (logLo d : Int)) * (c : Int) * logPhi)
    else 0
  else 0

-- Wait: for d with (d^3 <= X) possibly TRUE at some X in [lo, hi) (i.e. d^3 < hi) and mu(d) = -1,
-- we must ALWAYS charge the negative term when 3 * logLo d <= logXhi (i.e. d^3 < hi)!
-- Fix: separate positivity condition `d^3 ≤ lo` (guaranteed active for ALL X in [lo, hi))
-- vs `d^3 < hi` (possibly active for SOME X in [lo, hi))!
open Conjectures.Goldbach.GmUnsmoothPsiApAux in
def muSign (d : Nat) : Int := moebius d

-- Even faster & kernel-friendly: pass exact precomputed `μ ∈ {1, -1}` checked by `muCheck`!
-- Or compute `muSign` directly via small prime factorization (for d <= 200, super fast!):
def muFast (d : Nat) : Int :=
  let s := CentralRamp.Explicit.MassCheck.signedDen 10 d
  if s = 0 then 0 else if 0 < s then 1 else -1

theorem muFast_eq {d : Nat} (hd1 : 1 ≤ d) (hdu : d < 1024) :
    muFast d = moebius d := by
  have hsd := CentralRamp.Explicit.MassCheck.signedDen_eq 10 d hd1 (by omega) (by omega)
  unfold muFast
  set s := CentralRamp.Explicit.MassCheck.signedDen 10 d
  have hphi : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd1
  by_cases hs : s = 0
  · rw [hs] at hsd ⊢
    simp only [Int.cast_zero, inv_zero] at hsd
    have hm0 : (moebius d : ℝ) = 0 := by
      have := (div_eq_zero_iff.mp hsd.symm).resolve_right hphi.ne'
      exact this
    have : moebius d = 0 := by exact_mod_cast hm0
    simp [this]
  · simp only [hs, ite_false]
    have hmul : (moebius d : ℝ) * (s : ℝ) = d.totient := by
      have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs
      have h1 := congrArg (fun x => x * (s : ℝ) * (d.totient : ℝ)) hsd
      field_simp at h1
      linarith
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · rw [ite_eq_right (not_lt.mpr hlt.le)]
      have hltR : (s : ℝ) < 0 := by exact_mod_cast hlt
      have hm_neg : (moebius d : ℝ) < 0 := by nlinarith
      rcases ArithmeticFunction.moebius_eq_or d with h0 | h1 | hn1
      · simp [h0] at hm_neg
      · simp [h1] at hm_neg; linarith
      · exact hn1.symm
    · rw [ite_eq_left hgt]
      have hgtR : (0 : ℝ) < s := by exact_mod_cast hgt
      have hm_pos : (0 : ℝ) < moebius d := by nlinarith
      rcases ArithmeticFunction.moebius_eq_or d with h0 | h1 | hn1
      · simp [h0] at hm_pos
      · exact h1.symm
      · simp [hn1] at hm_pos; linarith

open Conjectures.Goldbach.GmUnsmoothPsiApAux in
def rowLowerInt (lo hi d cLo cHi : Nat) : Int :=
  let m := muFast d
  if m = 1 then
    if d ^ 3 ≤ lo then
      ((logLo lo : Int) - 3 * (logHi d : Int)) * (cLo : Int) * (logLo lo : Int)
    else 0
  else if m = -1 then
    if d ^ 3 < hi then
      -(((logHi hi : Int) - 3 * (logLo d : Int)) * (cHi : Int) * (logHi (2 * hi) : Int))
    else 0
  else 0

theorem twinPrimeApSum_nonneg (a b d : Nat) : 0 ≤ twinPrimeApSum a b d := by
  unfold twinPrimeApSum
  refine Finset.sum_nonneg fun p hp => ?_
  have hpr := (Finset.mem_filter.mp hp).2.1
  exact Real.log_nonneg (by exact_mod_cast hpr.one_le)

open Conjectures.Goldbach.GmUnsmoothPsiApAux in
theorem rowLowerInt_le {X lo hi d cLo cHi : Nat}
    (hlo : 128 ≤ lo) (hXl : lo ≤ X) (hXh : X < hi)
    (hd1 : 1 ≤ d) (hdu : d < 1024)
    (hcLo : cLo ≤ ((Finset.Ico hi (2 * lo)).filter (fun p => p.Prime ∧ d ∣ p + 2)).card)
    (hcHi : ((Finset.Ico lo (2 * hi)).filter (fun p => p.Prime ∧ d ∣ p + 2)).card ≤ cHi)
    (hpos : d ^ 3 ≤ lo → 3 * logHi d ≤ logLo lo) :
    (rowLowerInt lo hi d cLo cHi : ℝ) ≤
      3000000000000 * (if d ^ 3 ≤ X then
        (moebius d : ℝ) * (Real.log X / 3 - Real.log d) * twinPrimeApSum X (2 * X) d else 0) := by
  have hm := muFast_eq hd1 hdu
  have hlo1 : 1 ≤ lo := by omega
  have hhi1 : 1 ≤ hi := by omega
  have hX1 : 1 ≤ X := by omega
  have h2hi1 : 1 ≤ 2 * hi := by omega
  have hlogX_lo : (logLo lo : ℝ) ≤ L X :=
    (log_bounds hlo1).1.trans (L_mono (by exact_mod_cast hlo1) (Nat.cast_le.mpr hXl))
  have hlogX_hi : L X ≤ (logHi hi : ℝ) :=
    (L_mono (by exact_mod_cast hX1) (Nat.cast_le.mpr hXh.le)).trans (log_bounds hhi1).2
  have hlogD_lo : (logLo d : ℝ) ≤ L d := (log_bounds hd1).1
  have hlogD_hi : L d ≤ (logHi d : ℝ) := (log_bounds hd1).2
  have hscale : ∀ (s : ℝ), 3000000000000 * ((Real.log X / 3 - Real.log d) * s) =
      (L X - 3 * L d) * (1000000 * s) := fun s => by unfold L; ring
  unfold rowLowerInt
  rw [hm]
  rcases ArithmeticFunction.moebius_eq_or d with h0 | h1 | hn1
  · simp [h0]
  · simp only [h1, ite_true, Int.cast_one, one_mul]
    by_cases hdc : d ^ 3 ≤ lo
    · have hdX : d ^ 3 ≤ X := hdc.trans hXl
      simp only [hdc, hdX, ite_true]
      have hw_lo : (logLo lo : ℝ) - 3 * (logHi d : ℝ) ≤ L X - 3 * L d := by linarith
      have hw_nn : 0 ≤ (logLo lo : ℝ) - 3 * (logHi d : ℝ) := by
        have := hpos hdc
        exact_mod_cast (show (0 : Int) ≤ (logLo lo : Int) - 3 * (logHi d : Int) by omega)
      have hsub : (Finset.Ico hi (2 * lo)).filter (fun p => p.Prime ∧ d ∣ p + 2) ⊆
          (Finset.Ico X (2 * X)).filter (fun p => p.Prime ∧ d ∣ p + 2) :=
        Finset.filter_subset_filter _ (Finset.Ico_subset_Ico hXh.le (by omega))
      have hap : (logLo lo : ℝ) * (cLo : ℝ) ≤ 1000000 * twinPrimeApSum X (2 * X) d := by
        by_cases hne : hi ≤ 2 * lo
        · have hcard : (cLo : ℝ) ≤
              (((Finset.Ico X (2 * X)).filter (fun p => p.Prime ∧ d ∣ p + 2)).card : ℝ) := by
            exact_mod_cast hcLo.trans (Finset.card_le_card hsub)
          calc (logLo lo : ℝ) * (cLo : ℝ)
              ≤ (logLo lo : ℝ) * (((Finset.Ico X (2 * X)).filter (fun p => p.Prime ∧ d ∣ p + 2)).card : ℝ) :=
                  mul_le_mul_of_nonneg_left hcard (by positivity)
            _ = ∑ _p ∈ (Finset.Ico X (2 * X)).filter (fun p => p.Prime ∧ d ∣ p + 2), (logLo lo : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            _ ≤ 1000000 * twinPrimeApSum X (2 * X) d := by
                  unfold twinPrimeApSum
                  rw [Finset.mul_sum]
                  refine Finset.sum_le_sum fun p hp => ?_
                  have hpl : lo ≤ p := hXl.trans (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1
                  exact (log_bounds hlo1).1.trans
                    (L_mono (by exact_mod_cast hlo1) (Nat.cast_le.mpr hpl))
        · have hemp : Finset.Ico hi (2 * lo) = ∅ := Finset.Ico_eq_empty (by omega)
          rw [hemp, Finset.filter_empty, Finset.card_empty] at hcLo
          have h0 : cLo = 0 := by omega
          rw [h0, Nat.cast_zero, mul_zero]
          exact mul_nonneg (by norm_num) (twinPrimeApSum_nonneg _ _ _)
      rw [hscale]
      push_cast
      have hprod := mul_le_mul hw_lo hap (by positivity) (by linarith)
      linarith
    · simp only [hdc, ite_false, Int.cast_zero]
      by_cases hdX : d ^ 3 ≤ X
      · simp only [hdX, ite_true]
        have h0 : (d : ℝ) ^ 3 ≤ X := by exact_mod_cast hdX
        have hl := Real.log_le_log (by positivity : 0 < (d : ℝ) ^ 3) h0
        rw [Real.log_pow] at hl; push_cast at hl
        exact mul_nonneg (by norm_num)
          (mul_nonneg (by linarith) (twinPrimeApSum_nonneg _ _ _))
      · simp [hdX]
  · simp only [hn1, show (-1 : Int) ≠ 1 by decide, ite_false, ite_true, Int.cast_neg, Int.cast_one, neg_one_mul]
    by_cases hdc : d ^ 3 < hi
    · simp only [hdc, ite_true]
      by_cases hdX : d ^ 3 ≤ X
      · simp only [hdX, ite_true]
        have h0 : (d : ℝ) ^ 3 ≤ X := by exact_mod_cast hdX
        have hl := Real.log_le_log (by positivity : 0 < (d : ℝ) ^ 3) h0
        rw [Real.log_pow] at hl; push_cast at hl
        have hw_hi : L X - 3 * L d ≤ (logHi hi : ℝ) - 3 * (logLo d : ℝ) := by linarith
        have hw_nn : 0 ≤ L X - 3 * L d := by unfold L; linarith
        have hsub : (Finset.Ico X (2 * X)).filter (fun p => p.Prime ∧ d ∣ p + 2) ⊆
            (Finset.Ico lo (2 * hi)).filter (fun p => p.Prime ∧ d ∣ p + 2) :=
          Finset.filter_subset_filter _ (Finset.Ico_subset_Ico hXl (by omega))
        have hcard : (((Finset.Ico X (2 * X)).filter (fun p => p.Prime ∧ d ∣ p + 2)).card : ℝ) ≤ (cHi : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans hcHi
        have hap : 1000000 * twinPrimeApSum X (2 * X) d ≤ (logHi (2 * hi) : ℝ) * (cHi : ℝ) := by
          calc 1000000 * twinPrimeApSum X (2 * X) d
              ≤ ∑ _p ∈ (Finset.Ico X (2 * X)).filter (fun p => p.Prime ∧ d ∣ p + 2),
                  (logHi (2 * hi) : ℝ) := by
                  unfold twinPrimeApSum; rw [Finset.mul_sum]
                  refine Finset.sum_le_sum fun p hp => ?_
                  have hpu : p ≤ 2 * hi := by
                    have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2; omega
                  exact (L_mono (by exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos)
                    (Nat.cast_le.mpr hpu)).trans (log_bounds h2hi1).2
            _ = (logHi (2 * hi) : ℝ) *
                  (((Finset.Ico X (2 * X)).filter (fun p => p.Prime ∧ d ∣ p + 2)).card : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
            _ ≤ (logHi (2 * hi) : ℝ) * (cHi : ℝ) := mul_le_mul_of_nonneg_left hcard (by positivity)
        have hprod := mul_le_mul hw_hi hap
          (mul_nonneg (by norm_num) (twinPrimeApSum_nonneg _ _ _)) (by linarith)
        have hsc := hscale (twinPrimeApSum X (2 * X) d)
        push_cast
        linarith
      · simp only [hdX, ite_false, mul_zero]
        have h0 : (d : ℝ) ^ 3 ≤ hi := by exact_mod_cast hdc.le
        have hl := Real.log_le_log (by positivity : 0 < (d : ℝ) ^ 3) h0
        rw [Real.log_pow] at hl; push_cast at hl
        have hw_nn : 0 ≤ (logHi hi : ℝ) - 3 * (logLo d : ℝ) := by
          have := (log_bounds hhi1).2
          have := (log_bounds hd1).1
          unfold L at *
          linarith
        push_cast
        have : 0 ≤ ((logHi hi : ℝ) - 3 * (logLo d : ℝ)) * (cHi : ℝ) * (logHi (2 * hi) : ℝ) := by
          positivity
        linarith
    · simp only [hdc, ite_false, Int.cast_zero]
      have hdX : ¬ d ^ 3 ≤ X := fun h => hdc (h.trans_lt hXh)
      simp [hdX]

-- Unified popcount covering both tiny widths (w < 32) and SWAR widths (32 ∣ w)
def popW (w x : Nat) : Nat := if 32 ∣ w then swarPop w x else bitSum w x

theorem popW_eq {w x : Nat} (hw : w < 2 ^ 32 - 1) : popW w x = bitSum w x := by
  unfold popW
  split_ifs with hd
  · exact swarPop_eq hd hw
  · rfl

theorem blockCount_eq_popW {start w d pm : Nat} (hw : w < 2 ^ 32 - 1) :
    popW w (pm &&& oddMultMask d (start + 1) w) = blockCount start w d pm := by
  rw [popW_eq hw, bitSum_eq_card, blockCount]
  refine congrArg Finset.card (Finset.ext fun j => ?_)
  simp [Nat.testBit_and]

-- Prime-list certification helper: a bitmask covering odd integers [2*start+1, 2*(start+w)+1)
def bitmaskToList (start w bm : Nat) : List Nat :=
  (List.range w).filterMap (fun j => if bm.testBit j then some (2 * (start + j) + 1) else none)

theorem mem_bitmaskToList {start w bm q : Nat} (hw : 0 < w)
    (hbm : ∀ j < w, bm.testBit j = decide (Nat.Prime (2 * (start + j) + 1))) :
    q ∈ bitmaskToList start w bm ↔
      q.Prime ∧ Odd q ∧ 2 * start + 1 ≤ q ∧ q ≤ 2 * (start + w - 1) + 1 := by
  unfold bitmaskToList
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨j, hj, hsome⟩
    have htb : bm.testBit j = true := by
      cases hb : bm.testBit j <;> simp [hb] at hsome ⊢
    have hpr : Nat.Prime (2 * (start + j) + 1) := by
      have := htb
      rwa [hbm j hj, decide_eq_true_eq] at this
    simp only [htb, ite_true, Option.some.injEq] at hsome
    subst hsome
    exact ⟨hpr, ⟨start + j, rfl⟩, by omega, by omega⟩
  · rintro ⟨hpr, ⟨k, rfl⟩, hl, hu⟩
    have hj : k - start < w := by omega
    refine ⟨k - start, hj, ?_⟩
    have heq : 2 * (start + (k - start)) + 1 = 2 * k + 1 := by omega
    rw [hbm (k - start) hj, heq, decide_eq_true hpr]
    simp

-- Soundness of summing `rowLowerInt` over a certified list `ds` of all odd sqf d <= dmax(hi-1)
theorem interval_sound {X lo hi : Nat} {ds : List Nat} {cLo cHi : Nat → Nat}
    (hlo : 128 ≤ lo) (hXl : lo ≤ X) (hXh : X < hi)
    (hnodup : ds.Nodup)
    (hd_bounds : ∀ d ∈ ds, 1 ≤ d ∧ d < 1024)
    (hcov : ∀ d : Nat, 1 ≤ d → d ^ 3 < hi → Odd d → Squarefree d → d ∈ ds)
    (hpos : ∀ d ∈ ds, d ^ 3 ≤ lo → 3 * Conjectures.Goldbach.GmUnsmoothPsiApAux.logHi d ≤
      Conjectures.Goldbach.GmUnsmoothPsiApAux.logLo lo)
    (hcLo : ∀ d ∈ ds, cLo d ≤
      ((Finset.Ico hi (2 * lo)).filter (fun p => p.Prime ∧ d ∣ p + 2)).card)
    (hcHi : ∀ d ∈ ds,
      ((Finset.Ico lo (2 * hi)).filter (fun p => p.Prime ∧ d ∣ p + 2)).card ≤ cHi d)
    (hpass : (2250000000000 : Int) * (hi : Int) ≤
      ds.foldl (fun acc d => acc + rowLowerInt lo hi d (cLo d) (cHi d)) 0) :
    (3 / 4 : ℝ) * X ≤ twinTarget X := by
  have hfold : ∀ (l : List Nat) (init : Int),
      l.foldl (fun acc d => acc + rowLowerInt lo hi d (cLo d) (cHi d)) init =
        init + (l.map (fun d => rowLowerInt lo hi d (cLo d) (cHi d))).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a l ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [hfold, zero_add] at hpass
  have hsum_int : ((ds.map (fun d => rowLowerInt lo hi d (cLo d) (cHi d))).sum : ℝ) =
      ∑ d ∈ ds.toFinset, (rowLowerInt lo hi d (cLo d) (cHi d) : ℝ) := by
    rw [List.sum_toFinset _ hnodup, Int.cast_list_sum, List.map_map]
    rfl
  have hsum_le : (∑ d ∈ ds.toFinset, (rowLowerInt lo hi d (cLo d) (cHi d) : ℝ)) ≤
      3000000000000 * twinTarget X := by
    have h1 : (∑ d ∈ ds.toFinset, (rowLowerInt lo hi d (cLo d) (cHi d) : ℝ)) ≤
        ∑ d ∈ ds.toFinset, 3000000000000 * (if d ^ 3 ≤ X then
          (moebius d : ℝ) * (Real.log X / 3 - Real.log d) * twinPrimeApSum X (2 * X) d else 0) :=
      Finset.sum_le_sum fun d hd => by
        have hm := List.mem_toFinset.mp hd
        exact rowLowerInt_le hlo hXl hXh (hd_bounds d hm).1 (hd_bounds d hm).2
          (hcLo d hm) (hcHi d hm) (hpos d hm)
    rw [← Finset.mul_sum, ← Finset.sum_filter] at h1
    refine h1.trans_eq ?_
    congr 1
    rw [twinTarget_eq_sum_d (show 128 ≤ X by omega)]
    let dmax := Nat.floor ((X : ℝ) ^ (1 / 3 : ℝ))
    let D := (Finset.Icc 1 dmax).filter (fun d => Odd d ∧ Squarefree d)
    have hcut : ∀ d : Nat, d ^ 3 ≤ X ↔ d ≤ dmax := by
      intro d
      have h0 : 0 ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by positivity
      have hcube : ((X : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = X := by
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg X)]; norm_num
      rw [show dmax = Nat.floor ((X : ℝ) ^ (1 / 3 : ℝ)) from rfl, Nat.le_floor_iff h0]
      rw [← pow_le_pow_iff_left₀ (Nat.cast_nonneg d) h0 (by decide : 3 ≠ 0), hcube]
      exact_mod_cast Iff.rfl
    have hsub : D ⊆ ds.toFinset.filter (fun d => d ^ 3 ≤ X) := by
      intro d hd
      obtain ⟨hI, hodd, hsq⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd1, hdm⟩ := Finset.mem_Icc.mp hI
      have hdc : d ^ 3 ≤ X := (hcut d).mpr hdm
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr
        (hcov d hd1 (hdc.trans_lt hXh) hodd hsq), hdc⟩
    symm
    apply Finset.sum_subset hsub
    intro d hd hnot
    obtain ⟨hm, hdc⟩ := Finset.mem_filter.mp hd
    have hdm : d ≤ dmax := (hcut d).mp hdc
    have hd1 : 1 ≤ d := (hd_bounds d (List.mem_toFinset.mp hm)).1
    have hfail : ¬ (Odd d ∧ Squarefree d) := fun h =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdm⟩, h⟩)
    by_cases hsq : Squarefree d
    · have hodd : ¬ Odd d := fun ho => hfail ⟨ho, hsq⟩
      -- If d is even, no prime p in [X, 2X) satisfies d ∣ p + 2!
      have h0 : twinPrimeApSum X (2 * X) d = 0 := by
        unfold twinPrimeApSum
        have hemp : (Finset.Ico X (2 * X)).filter (fun p => p.Prime ∧ d ∣ p + 2) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p hp
          obtain ⟨hmem, hpr, hdvd⟩ := Finset.mem_filter.mp hp
          have hpl : X ≤ p := (Finset.mem_Ico.mp hmem).1
          have hpo : Odd p := hpr.odd_of_ne_two (by omega)
          have h2 : 2 ∣ p + 2 := (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hodd)).trans hdvd
          obtain ⟨k, hk⟩ := hpo
          omega
        simp [hemp]
      rw [h0, mul_zero]
    · simp [moebius_eq_zero_of_not_squarefree hsq]
  have hpassR : (2250000000000 : ℝ) * (hi : ℝ) ≤
      ((ds.map (fun d => rowLowerInt lo hi d (cLo d) (cHi d))).sum : ℝ) := by
    exact_mod_cast hpass
  have hXhi : (X : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hXh.le
  rw [hsum_int] at hpassR
  linarith only [hpassR, hsum_le, hXhi]

-- Add-step verification for consecutive blocks covering [b0*W, 2*b1*W)
def vecAdd : List Nat → List Nat → List Nat
  | a :: as, b :: bs => (a + b) :: vecAdd as bs
  | _, _ => []

def vecSub : List Nat → List Nat → List Nat
  | a :: as, b :: bs => (a - b) :: vecSub as bs
  | _, _ => []

def blkCounts (w : Nat) (ps ds : List Nat) (start : Nat) : List Nat :=
  let pm := primeMask start w ps
  ds.map (fun d => popW w (pm &&& oddMultMask d (start + 1) w))

theorem vecAdd_getElem {a b : List Nat} {i : Nat} (ha : i < a.length) (hb : i < b.length) :
    (vecAdd a b).getD i 0 = a.getD i 0 + b.getD i 0 := by
  induction i generalizing a b with
  | zero =>
    cases a with
    | nil => simp at ha
    | cons x xs =>
      cases b with
      | nil => simp at hb
      | cons y ys => simp [vecAdd]
  | succ i ih =>
    cases a with
    | nil => simp at ha
    | cons x xs =>
      cases b with
      | nil => simp at hb
      | cons y ys =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at ha hb
        simpa [vecAdd] using ih ha hb

theorem vecSub_getElem {a b : List Nat} {i : Nat} (ha : i < a.length) (hb : i < b.length) :
    (vecSub a b).getD i 0 = a.getD i 0 - b.getD i 0 := by
  induction i generalizing a b with
  | zero =>
    cases a with
    | nil => simp at ha
    | cons x xs =>
      cases b with
      | nil => simp at hb
      | cons y ys => simp [vecSub]
  | succ i ih =>
    cases a with
    | nil => simp at ha
    | cons x xs =>
      cases b with
      | nil => simp at hb
      | cons y ys =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff] at ha hb
        simpa [vecSub] using ih ha hb

theorem vecAdd_length {a b : List Nat} (he : a.length = b.length) :
    (vecAdd a b).length = a.length := by
  induction a generalizing b with
  | nil => simp [vecAdd]
  | cons x xs ih =>
    cases b with
    | nil => simp at he
    | cons y ys =>
      simp only [vecAdd, List.length_cons, Nat.succ.injEq] at he ⊢
      exact ih he

theorem vecSub_length {a b : List Nat} (he : a.length = b.length) :
    (vecSub a b).length = a.length := by
  induction a generalizing b with
  | nil => simp [vecSub]
  | cons x xs ih =>
    cases b with
    | nil => simp at he
    | cons y ys =>
      simp only [vecSub, List.length_cons, Nat.succ.injEq] at he ⊢
      exact ih he

def rowSumInt (lo hi : Nat) : List Nat → List Nat → List Nat → Int
  | d :: ds, c1 :: cs1, c2 :: cs2 => rowLowerInt lo hi d c1 c2 + rowSumInt lo hi ds cs1 cs2
  | _, _, _ => 0

theorem rowSumInt_eq (lo hi : Nat) (ds c1 c2 : List Nat)
    (h1 : c1.length = ds.length) (h2 : c2.length = ds.length) :
    rowSumInt lo hi ds c1 c2 =
      ds.zipIdx.foldl (fun acc p => acc + rowLowerInt lo hi p.1 (c1.getD p.2 0) (c2.getD p.2 0)) 0 := by
  have aux : ∀ (l a b : List Nat) (off : Nat) (init : Int),
      a.length = l.length → b.length = l.length →
      (l.zipIdx off).foldl (fun acc p => acc + rowLowerInt lo hi p.1 (a.getD (p.2 - off) 0) (b.getD (p.2 - off) 0)) init =
      init + rowSumInt lo hi l a b := by
    intro l
    induction l with
    | nil => intro a b off init _ _; simp [rowSumInt]
    | cons d l ih =>
      intro a b off init ha hb
      cases a with
      | nil => simp at ha
      | cons x xs =>
        cases b with
        | nil => simp at hb
        | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at ha hb
          simp only [List.zipIdx_cons, List.foldl_cons, Nat.sub_self, List.getD_cons_zero, rowSumInt]
          have hshift := ih xs ys (off + 1) (init + rowLowerInt lo hi d x y) ha hb
          have hmem : ∀ (q : List (Nat × Nat)) (acc : Int),
              (∀ p ∈ q, off + 1 ≤ p.2) →
              q.foldl (fun a p => a + rowLowerInt lo hi p.1
                ((x :: xs).getD (p.2 - off) 0) ((y :: ys).getD (p.2 - off) 0)) acc =
              q.foldl (fun a p => a + rowLowerInt lo hi p.1
                (xs.getD (p.2 - (off + 1)) 0) (ys.getD (p.2 - (off + 1)) 0)) acc := by
            intro q
            induction q with
            | nil => intro acc _; rfl
            | cons p ps ihq =>
              intro acc hge
              have hp := hge p (by simp)
              have hsub : p.2 - off = (p.2 - (off + 1)) + 1 := by omega
              simp only [List.foldl_cons, hsub, List.getD_cons_succ]
              exact ihq _ (fun r hr => hge r (by simp [hr]))
          rw [hmem _ _ (fun p hp => (List.mem_zipIdx hp).1), hshift]
          omega
  symm
  simpa using aux ds c1 c2 0 0 h1 h2

-- Compact tier running-sum verifier!
def checkPrefix (w : Nat) (ps ds : List Nat) (k : Nat) (cur : List Nat) : List (List Nat) → Bool
  | [] => true
  | nxt :: rest =>
    decide (vecAdd cur (blkCounts w ps ds (k * w)) = nxt) &&
    checkPrefix w ps ds (k + 1) nxt rest

def checkSteps (W b0 : Nat) (ds : List Nat) (prefs : List (List Nat)) : Nat → Nat → Bool
  | _, 0 => true
  | b, n + 1 =>
    let p_b := prefs.getD (b - b0) []
    let p_b1 := prefs.getD (b + 1 - b0) []
    let p_2b := prefs.getD (2 * b - b0) []
    let p_2b2 := prefs.getD (2 * b + 2 - b0) []
    let cLo := if 2 * b ≤ b + 1 then ds.map (fun _ => 0) else vecSub p_2b p_b1
    let cHi := vecSub p_2b2 p_b
    let lo := b * W
    let hi := (b + 1) * W
    decide ((2250000000000 : Int) * (hi : Int) ≤ rowSumInt lo hi ds cLo cHi) &&
    checkSteps W b0 ds prefs (b + 1) n

-- Version storing relative running sum starting at b0*W (starts from all-zero vector!)
theorem checkPrefix_rel_sound {w : Nat} {ps ds : List Nat} {k : Nat} {cur : List Nat}
    {tail : List (List Nat)} {base : Nat}
    (hbase : base ≤ k * w)
    (hodd_ps : ∀ p ∈ ps, Odd p)
    (hlt_ps : ∀ p ∈ ps, 1 < p ∧ p < 2 * (k * w) + 1)
    (hcov_ps : ∀ q : Nat, q.Prime → 3 ≤ q →
      q * q ≤ 2 * ((k + tail.length) * w - 1) + 1 → q ∈ ps)
    (hw_pos : 0 < w) (hw_lt : w < 2 ^ 32 - 1)
    (hk_ge : 2 ≤ k * w)
    (hodd_ds : ∀ d ∈ ds, Odd d)
    (hcur_len : cur.length = ds.length)
    (hcur_eq : ∀ i, i < ds.length →
      cur.getD i 0 =
        ((Finset.Ico (2 * base) (2 * (k * w))).filter
          (fun p => p.Prime ∧ ds.getD i 0 ∣ p + 2)).card)
    (hok : checkPrefix w ps ds k cur tail = true) :
    ∀ j, j ≤ tail.length →
      let v := (cur :: tail).getD j []
      v.length = ds.length ∧
      ∀ i, i < ds.length →
        v.getD i 0 =
          ((Finset.Ico (2 * base) (2 * ((k + j) * w))).filter
            (fun p => p.Prime ∧ ds.getD i 0 ∣ p + 2)).card := by
  induction tail generalizing k cur with
  | nil =>
    intro j hj
    simp only [List.length_nil, Nat.le_zero] at hj
    subst hj
    exact ⟨hcur_len, fun i hi => by simpa using hcur_eq i hi⟩
  | cons nxt rest ih =>
    simp only [checkPrefix, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hstep, hrest⟩ := hok
    have hblk_len : (blkCounts w ps ds (k * w)).length = ds.length := by simp [blkCounts]
    have hnxt_len : nxt.length = ds.length := by
      rw [← hstep, vecAdd_length (by omega), hcur_len]
    have hpm : ∀ r < w, (primeMask (k * w) w ps).testBit r =
        decide (Nat.Prime (2 * (k * w + r) + 1)) := fun r hr =>
      primeMask_testBit (by omega) hodd_ps hlt_ps
        (fun q hqp hq3 hqsq => hcov_ps q hqp hq3 (by
          simp only [List.length_cons]
          have : (k + 1) * w ≤ (k + (rest.length + 1)) * w :=
            Nat.mul_le_mul_right w (by omega)
          have : k * w + w = (k + 1) * w := by ring
          omega))
        hw_pos hr
    have hnxt_eq : ∀ i, i < ds.length →
        nxt.getD i 0 =
          ((Finset.Ico (2 * base) (2 * ((k + 1) * w))).filter
            (fun p => p.Prime ∧ ds.getD i 0 ∣ p + 2)).card := by
      intro i hi
      rw [← hstep, vecAdd_getElem (by omega) (by omega), hcur_eq i hi]
      have hbc : (blkCounts w ps ds (k * w)).getD i 0 =
          ((Finset.Ico (2 * (k * w)) (2 * ((k + 1) * w))).filter
            (fun p => p.Prime ∧ ds.getD i 0 ∣ p + 2)).card := by
        have hget : (blkCounts w ps ds (k * w)).getD i 0 =
            popW w (primeMask (k * w) w ps &&& oddMultMask (ds.getD i 0) (k * w + 1) w) := by
          unfold blkCounts
          simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
        rw [hget, blockCount_eq_popW hw_lt,
          blockCount_eq_primes hk_ge (hodd_ds (ds.getD i 0) (by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])) hw_pos hpm]
        congr 2; ring
      rw [hbc]
      have hdisj : Disjoint
          ((Finset.Ico (2 * base) (2 * (k * w))).filter (fun p => p.Prime ∧ ds.getD i 0 ∣ p + 2))
          ((Finset.Ico (2 * (k * w)) (2 * ((k + 1) * w))).filter
            (fun p => p.Prime ∧ ds.getD i 0 ∣ p + 2)) :=
        Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)
      rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union,
        Finset.Ico_union_Ico_eq_Ico (by omega) (by nlinarith)]
    have hih := ih (k := k + 1) (cur := nxt)
      (by nlinarith)
      (fun p hp => ⟨(hlt_ps p hp).1, (hlt_ps p hp).2.trans_le (by nlinarith)⟩)
      (fun q hqp hq3 hqsq => hcov_ps q hqp hq3 (by
        simp only [List.length_cons]
        have : k + 1 + rest.length = k + (rest.length + 1) := by omega
        rwa [← this]))
      (by nlinarith) hnxt_len hnxt_eq hrest
    intro j hj
    cases j with
    | zero => exact ⟨hcur_len, fun i hi => by simpa using hcur_eq i hi⟩
    | succ j' =>
      have := hih j' (by simp only [List.length_cons] at hj; omega)
      have heq : k + 1 + j' = k + (j' + 1) := by omega
      simpa only [List.getD_cons_succ, heq] using this

private theorem nodup_idxOf_getElem {l : List Nat} (hn : l.Nodup) {i : Nat}
    (hi : i < l.length) : l.idxOf l[i] = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a as ih =>
    rw [List.nodup_cons] at hn
    cases i with
    | zero => simp
    | succ i' =>
      have hi' : i' < as.length := by simpa using hi
      have hne : a ≠ as[i'] := fun h => hn.1 (h ▸ List.getElem_mem hi')
      simp [List.idxOf_cons_ne _ hne, ih hn.2 hi']

private theorem card_Ico_filter_sub {a b c d : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    ((Finset.Ico a c).filter (fun p => p.Prime ∧ d ∣ p + 2)).card -
      ((Finset.Ico a b).filter (fun p => p.Prime ∧ d ∣ p + 2)).card =
    ((Finset.Ico b c).filter (fun p => p.Prime ∧ d ∣ p + 2)).card := by
  have hdisj : Disjoint
      ((Finset.Ico a b).filter (fun p => p.Prime ∧ d ∣ p + 2))
      ((Finset.Ico b c).filter (fun p => p.Prime ∧ d ∣ p + 2)) :=
    Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c)
  have hc := Finset.card_union_of_disjoint hdisj
  rw [← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico hab hbc] at hc
  omega

theorem checkSteps_sound {W w b0 n : Nat} {ds : List Nat} {prefs : List (List Nat)}
    (_hW : W = 2 * w) (_hw : 0 < w)
    (hb0 : 128 ≤ b0 * W)
    (hnodup : ds.Nodup)
    (hd_bounds : ∀ d ∈ ds, 1 ≤ d ∧ d < 1024)
    (hcov : ∀ d : Nat, 1 ≤ d → d ^ 3 < (b0 + n) * W → Odd d → Squarefree d → d ∈ ds)
    (hpos : ∀ d ∈ ds, ∀ b, b0 ≤ b → b < b0 + n → d ^ 3 ≤ b * W →
      3 * Conjectures.Goldbach.GmUnsmoothPsiApAux.logHi d ≤
        Conjectures.Goldbach.GmUnsmoothPsiApAux.logLo (b * W))
    (hpref : ∀ j, j ≤ 2 * (b0 + n) - b0 →
      (prefs.getD j []).length = ds.length ∧
      ∀ i, i < ds.length →
        (prefs.getD j []).getD i 0 =
          ((Finset.Ico (b0 * W) ((b0 + j) * W)).filter
            (fun p => p.Prime ∧ ds.getD i 0 ∣ p + 2)).card)
    (hok : checkSteps W b0 ds prefs b0 n = true) :
    ∀ X : Nat, b0 * W ≤ X → X < (b0 + n) * W → (3 / 4 : ℝ) * X ≤ twinTarget X := by
  have hstep_all : ∀ b k, b0 ≤ b → b + k = b0 + n →
      checkSteps W b0 ds prefs b k = true →
      ∀ X : Nat, b * W ≤ X → X < (b + k) * W → (3 / 4 : ℝ) * X ≤ twinTarget X := by
    intro b k
    induction k generalizing b with
    | zero => intro _ _ _ X h1 h2; simp only [Nat.add_zero] at h2; omega
    | succ k ih =>
      intro hge htot hck X hXlo hXhi
      simp only [checkSteps, Bool.and_eq_true, decide_eq_true_eq] at hck
      obtain ⟨hpass, hrest⟩ := hck
      by_cases hX1 : X < (b + 1) * W
      · -- Apply interval_sound at lo = b*W, hi = (b+1)*W
        have hlt_b : b < b0 + n := by omega
        have hp_b := hpref (b - b0) (by omega)
        have hp_b1 := hpref (b + 1 - b0) (by omega)
        have hp_2b := hpref (2 * b - b0) (by omega)
        have hp_2b2 := hpref (2 * b + 2 - b0) (by omega)
        have hlen_hi : (vecSub (prefs.getD (2 * b + 2 - b0) []) (prefs.getD (b - b0) [])).length =
            ds.length := by rw [vecSub_length (by omega), hp_2b2.1]
        have hlen_lo : (if 2 * b ≤ b + 1 then ds.map (fun _ => 0)
            else vecSub (prefs.getD (2 * b - b0) []) (prefs.getD (b + 1 - b0) [])).length =
            ds.length := by
          split_ifs
          · simp
          · rw [vecSub_length (by omega), hp_2b.1]
        let cLoVec := if 2 * b ≤ b + 1 then ds.map (fun _ => 0)
          else vecSub (prefs.getD (2 * b - b0) []) (prefs.getD (b + 1 - b0) [])
        let cHiVec := vecSub (prefs.getD (2 * b + 2 - b0) []) (prefs.getD (b - b0) [])
        let idxOf : Nat → Nat := fun d => ds.idxOf d
        let cLo : Nat → Nat := fun d => cLoVec.getD (idxOf d) 0
        let cHi : Nat → Nat := fun d => cHiVec.getD (idxOf d) 0
        have hsum_eq : rowSumInt (b * W) ((b + 1) * W) ds cLoVec cHiVec =
            ds.foldl (fun acc d => acc + rowLowerInt (b * W) ((b + 1) * W) d (cLo d) (cHi d)) 0 := by
          rw [rowSumInt_eq _ _ _ _ _ hlen_lo hlen_hi]
          have hmem : ∀ (l : List (Nat × Nat)) (acc : Int),
              (∀ p ∈ l, p.2 < ds.length ∧ ds.getD p.2 0 = p.1) →
              l.foldl (fun a p => a + rowLowerInt (b * W) ((b + 1) * W) p.1
                (cLoVec.getD p.2 0) (cHiVec.getD p.2 0)) acc =
              (l.map Prod.fst).foldl (fun a d => a + rowLowerInt (b * W) ((b + 1) * W) d (cLo d) (cHi d)) acc := by
            intro l
            induction l with
            | nil => intro acc _; rfl
            | cons p ps ihl =>
              intro acc hcond
              have hp := hcond p (by simp)
              have hidx : ds.idxOf p.1 = p.2 := by
                have hget : ds[p.2]'hp.1 = p.1 := by
                  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp.1] using hp.2
                rw [← hget, nodup_idxOf_getElem hnodup hp.1]
              simp only [List.foldl_cons, List.map_cons, cLo, cHi, idxOf, hidx]
              exact ihl _ (fun r hr => hcond r (by simp [hr]))
          have hm : ∀ p ∈ ds.zipIdx, p.2 < ds.length ∧ ds.getD p.2 0 = p.1 := by
            intro p hp
            have ⟨_, hlt, heq⟩ := List.mem_zipIdx hp
            exact ⟨by omega, by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show p.2 < ds.length by omega), heq]⟩
          rw [hmem ds.zipIdx 0 hm]
          have : ds.zipIdx.map Prod.fst = ds := by simp
          rw [this]
        rw [hsum_eq] at hpass
        refine interval_sound (by nlinarith) hXlo hX1 hnodup hd_bounds
          (fun d hd1 hdc hodd hsq => hcov d hd1 (hdc.trans_le (by nlinarith)) hodd hsq)
          (fun d hm hdc => hpos d hm b hge hlt_b hdc) ?_ ?_ hpass
        · intro d hm
          have hi : idxOf d < ds.length := List.idxOf_lt_length_iff.mpr hm
          have hd_eq : ds.getD (idxOf d) 0 = d := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, idxOf, List.getElem_idxOf hi]
          dsimp only [cLo, cLoVec]
          split_ifs with hle
          · simp [List.getD_eq_getElem?_getD]
          · rw [vecSub_getElem (hp_2b.1.symm ▸ hi) (hp_b1.1.symm ▸ hi),
              hp_2b.2 _ hi, hp_b1.2 _ hi, hd_eq,
              show b0 + (2 * b - b0) = 2 * b by omega,
              show b0 + (b + 1 - b0) = b + 1 by omega,
              card_Ico_filter_sub (Nat.mul_le_mul_right W (by omega))
                (Nat.mul_le_mul_right W (by omega)),
              show 2 * (b * W) = 2 * b * W by ring]
        · intro d hm
          have hi : idxOf d < ds.length := List.idxOf_lt_length_iff.mpr hm
          have hd_eq : ds.getD (idxOf d) 0 = d := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, idxOf, List.getElem_idxOf hi]
          dsimp only [cHi, cHiVec]
          rw [vecSub_getElem (hp_2b2.1.symm ▸ hi) (hp_b.1.symm ▸ hi),
            hp_2b2.2 _ hi, hp_b.2 _ hi, hd_eq,
            show b0 + (2 * b + 2 - b0) = 2 * b + 2 by omega,
            show b0 + (b - b0) = b by omega,
            card_Ico_filter_sub (Nat.mul_le_mul_right W hge)
              (Nat.mul_le_mul_right W (by omega)),
            show 2 * ((b + 1) * W) = (2 * b + 2) * W by ring]
      · exact ih (b + 1) (by omega) (by omega) hrest X (by omega) (by
          rw [show b + 1 + k = b + (k + 1) by omega]; exact hXhi)
  exact hstep_all b0 n le_rfl rfl hok

end TwinRamp.Sieve
