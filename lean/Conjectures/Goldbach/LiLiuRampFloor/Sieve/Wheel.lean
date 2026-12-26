import Conjectures.Goldbach.LiLiuRampFloor.Sieve.Density
import Conjectures.Goldbach.LiLiuRampFloor.Sieve.MassGrid

section

open Finset

namespace CentralRamp.Wheel30

noncomputable section

def g (d : ℕ) : ℝ :=
  (d : ℝ) * (if 3 ∣ d then 2/3 else 1) * (if 5 ∣ d then 4/5 else 1)

def V (y : ℝ) : ℝ :=
  4/15 * ∑ d ∈ (Icc 1 ⌊y⌋₊).filter Odd,
    ∑ e ∈ (Icc 1 ⌊y⌋₊).filter Odd,
      Hybrid.lam y d * Hybrid.lam y e / g (d.lcm e)

end
end CentralRamp.Wheel30

end

section

/-! Simultaneous discrepancy of the two moving endpoints on the wheel
2·3·5. For each pair of residues we center the counting function once.
The unknown ends of the progression then cost at most 28/15 together. -/

open Finset CentralRamp.Explicit

namespace CentralRamp.Wheel30

def good (x : ℕ) := x % 3 ≠ 0 ∧ x % 5 ≠ 0

instance (x : ℕ) : Decidable (good x) := by unfold good; infer_instance

def keep (x n : ℕ) := n % 2 = 1 ∧ n % 3 ≠ x % 3 ∧ n % 5 ≠ x % 5

instance (x n : ℕ) : Decidable (keep x n) := by unfold keep; infer_instance

def tally (x l : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally x l n + if keep x (l*(n+1)) then 1 else 0

def rate (l : ℕ) := (if 3 ∣ l then 3 else 2) * (if 5 ∣ l then 5 else 4)

def offset (x l : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun n z => max z (rate l*n-30*tally x l n)) 30

def aligned (x l : ℕ) : Prop :=
  tally x l 30 = rate l ∧ ∀ n < 30,
    rate l*n ≤ 30*tally x l n + offset x l ∧
    30*tally x l n + offset x l + rate l ≤ rate l*n + 56

instance (x l : ℕ) : Decidable (aligned x l) := by unfold aligned; infer_instance

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem aligned_small :
    ∀ x < 15, ∀ l < 30, good x → l % 2 = 1 → aligned x l := by decide +kernel

theorem keep_residue (x l n : ℕ) :
    keep (x % 15) ((l % 30)*n) ↔ keep x (l*n) := by
  have hm : (l % 30)*n % 30 = l*n % 30 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  unfold keep
  omega

theorem keep_period (x l n : ℕ) : keep x (l*(n+30)) ↔ keep x (l*n) := by
  rw [mul_add]
  unfold keep
  omega

theorem tally_small (x l n : ℕ) : tally (x % 15) (l % 30) n = tally x l n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tally,ih,keep_residue]

theorem rate_small (l : ℕ) : rate (l % 30) = rate l := by
  unfold rate
  split_ifs <;> omega

theorem aligned_of {x l : ℕ} (hx : good x) (hl : Odd l) : aligned x l := by
  have ha := aligned_small (x % 15) (by omega) (l % 30) (by omega)
    (by unfold good at *; omega) (by have := Nat.odd_iff.mp hl; omega)
  unfold aligned offset at *
  simp only [tally_small, rate_small] at ha
  exact ha

theorem tally_period {x l : ℕ} (hx : good x) (hl : Odd l) (n : ℕ) :
    tally x l (n+30) = tally x l n + rate l := by
  induction n with
  | zero => simpa [tally] using (aligned_of hx hl).1
  | succ n ih =>
    rw [show n+1+30 = n+30+1 by omega, tally, ih, tally,
      show n+30+1 = n+1+30 by omega]
    simp only [keep_period]
    omega

theorem tally_bounds {x l : ℕ} (hx : good x) (hl : Odd l) (n : ℕ) :
    rate l*n ≤ 30*tally x l n + offset x l ∧
    30*tally x l n + offset x l + rate l ≤ rate l*n + 56 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 30
    · exact (aligned_of hx hl).2 n h
    have hi := ih (n-30) (by omega)
    have hcount := tally_period hx hl (n-30)
    have hr : rate l*(n-30+30) = rate l*(n-30) + rate l*30 := mul_add _ _ _
    rw [Nat.sub_add_cancel (by omega : 30 ≤ n)] at hcount hr
    omega

noncomputable section

theorem tally_eq (x l n : ℕ) (c : ℝ) :
    (∑ k ∈ Icc 1 n, if keep x (l*k) then c else 0) = (tally x l n:ℝ)*c := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), ih, tally, Nat.cast_add,add_mul]
    split <;> simp

theorem weighted_before (x : ℕ) {l : ℕ} (hl : 0 < l) (t c : ℝ) :
    (∑ n ∈ Icc 1 ⌊t⌋₊, if l ∣ n ∧ keep x n then c else 0) =
      (tally x l ⌊t/l⌋₊:ℝ) * c := by
  refine Eq.trans ?_ ((sum_multiples hl t (fun n => if keep x n then c else 0)).trans
    (tally_eq x l _ c))
  rw [sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hd : l ∣ n <;> simp [hd]

theorem discrepancy {x l : ℕ} (hx : good x) (hl : Odd l) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    |(tally x l ⌊b/l⌋₊:ℝ) - tally x l ⌊a/l⌋₊ - (b/l-a/l)*rate l/30| ≤ 28/15 := by
  have hi (t : ℝ) (ht : 0 ≤ t) :
      (rate l:ℝ)*(t/l) ≤ 30*tally x l ⌊t/l⌋₊ + offset x l + rate l ∧
      30*(tally x l ⌊t/l⌋₊:ℝ) + offset x l + rate l ≤ (rate l:ℝ)*(t/l) + 56 := by
    obtain ⟨h₁,h₂⟩ := tally_bounds hx hl ⌊t/l⌋₊
    have hr := Nat.cast_nonneg (α := ℝ) (rate l)
    have h1 : (rate l:ℝ)*⌊t/l⌋₊ ≤ 30*tally x l ⌊t/l⌋₊ + offset x l := by exact_mod_cast h₁
    have h2 : 30*(tally x l ⌊t/l⌋₊:ℝ) + offset x l + rate l ≤
        (rate l:ℝ)*⌊t/l⌋₊ + 56 := by exact_mod_cast h₂
    constructor
    · linarith only [h1, mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (t/l)).le hr]
    · linarith only [h2, mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg ht
        (Nat.cast_nonneg (α := ℝ) l))) hr]
  obtain ⟨ha₁,ha₂⟩ := hi a ha
  obtain ⟨hb₁,hb₂⟩ := hi b hb
  rw [abs_le]
  constructor <;> linarith

theorem count_row {x l : ℕ} (hx : good x) (hl : Odd l) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (c : ℝ) :
    (∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, if l ∣ n ∧ keep x n then c else 0) ≤
      (b-a)*(4/15*(c/g l)) + (28/15)*|c| := by
  have hl' : 0 < l := hl.pos
  have hlr : (0:ℝ) < l := Nat.cast_pos.mpr hl'
  have h := sum_Ioc_consecutive (fun n : ℕ => if l ∣ n ∧ keep x n then c else 0)
    (Nat.zero_le _) (Nat.floor_mono hab)
  have eq (n : ℕ) : Ioc 0 n = Icc 1 n := by
    ext i
    simp only [mem_Ioc,mem_Icc]
    omega
  rw [eq,eq] at h
  rw [weighted_before x hl', weighted_before x hl'] at h
  have hd := mul_le_mul_of_nonneg_right (discrepancy hx hl ha (ha.trans hab)) (abs_nonneg c)
  rw [← abs_mul] at hd
  have he : (b/(l:ℝ)-a/l) * (rate l:ℝ)/30*c = (b-a)*(4/15*(c/g l)) := by
    unfold rate g
    split_ifs <;> push_cast <;> field_simp <;> ring
  linarith only [h,(abs_le.mp hd).2,he]

end
end CentralRamp.Wheel30

end

section

/-! Two signed integer envelopes for the odd logarithmic hinge with denominator g. -/

open Finset ArithmeticFunction
open CentralRamp.Explicit.MassCheck
open Conjectures.Goldbach.GmUnsmoothPsiApAux

namespace CentralRamp.Wheel30

theorem g_pos {n : ℕ} (hn : 0 < n) : 0 < g n := by
  unfold g
  split_ifs <;> positivity

private theorem local_mul {d e p : ℕ} (hp : p.Prime) (hc : d.Coprime e) (c : ℝ) :
    (if p ∣ d*e then c else 1) =
      (if p ∣ d then c else 1) * (if p ∣ e then c else 1) := by
  simp only [hp.dvd_mul]
  by_cases hd : p ∣ d
  · have he : ¬p ∣ e := fun h => hp.ne_one (Nat.eq_one_of_dvd_coprimes hc hd h)
    simp [hd, he]
  · simp [hd]

theorem g_mul {d e : ℕ} (hc : d.Coprime e) : g (d*e) = g d * g e := by
  unfold g
  rw [Nat.cast_mul, local_mul Nat.prime_three hc, local_mul (by decide : Nat.Prime 5) hc]
  ring

def primeDen (p : ℕ) : ℕ := if p = 3 then 2 else if p = 5 then 4 else p

theorem g_prime {p : ℕ} (hp : p.Prime) : g p = primeDen p := by
  by_cases h3 : p = 3
  · norm_num [h3, primeDen, g]
  by_cases h5 : p = 5
  · norm_num [h5, primeDen, g]
  have hd3 := mt (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Ne.symm h3)
  have hd5 := mt (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hp).mp (Ne.symm h5)
  simp [g, primeDen, h3, h5, hd3, hd5]

theorem g_prime_gt {p : ℕ} (hp : p.Prime) : 1 < g p := by
  rw [g_prime hp]
  have h : 1 < primeDen p := by
    unfold primeDen
    split_ifs <;> first | decide | exact hp.one_lt
  exact_mod_cast h

noncomputable def hinge (m : ℕ) (x : ℝ) :=
  ∑ d ∈ Icc 1 ⌊x⌋₊, if m.Coprime d then Hybrid.lam x d / g d else 0

namespace Check

def signedG : ℕ → ℕ → ℤ
  | 0, _ => 1
  | k+1, n =>
    if n = 1 then 1 else
    let p := smallFactor n
    let d := n/p
    if d % p = 0 then 0 else -(primeDen p : ℤ) * signedG k d

theorem signedG_eq (k n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 1048576) (hk : n < 2^(k+1)) :
    (signedG k n : ℝ)⁻¹ = (moebius n : ℝ) / g n := by
  induction k generalizing n with
  | zero =>
    have h : n = 1 := by omega
    norm_num [h, signedG, g]
  | succ k ih =>
    by_cases h1 : n = 1
    · norm_num [h1, signedG, g]
    let p := smallFactor n
    let d := n/p
    have hfac : p = n.minFac := smallFactor_eq (by omega) hu
    have hp : p.Prime := by rw [hfac]; exact Nat.minFac_prime h1
    have hdvd : p ∣ n := by rw [hfac]; exact Nat.minFac_dvd n
    have hpd : p*d = n := Nat.mul_div_cancel' hdvd
    have hd1 : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd hn hdvd) hp.pos
    have hdu : d ≤ 1048576 := (Nat.div_le_self n p).trans hu
    have hdk : d < 2^(k+1) := by
      have hle : 2*d ≤ n := (Nat.mul_le_mul_right d hp.two_le).trans_eq hpd
      rw [pow_succ] at hk
      omega
    rw [signedG, ite_eq_right h1]
    change ((↑(if d % p = 0 then 0 else -(primeDen p : ℤ) * signedG k d) : ℝ))⁻¹ = _
    by_cases hv : p ∣ d
    · have hs : ¬Squarefree n := by
        rw [← hpd]
        exact fun h => hp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul h) hv
      rw [ite_eq_left (Nat.dvd_iff_mod_eq_zero.mp hv), moebius_eq_zero_of_not_squarefree hs]
      simp
    · have hco := hp.coprime_iff_not_dvd.mpr hv
      have hμ : moebius n = -1 * moebius d := by
        rw [← hpd, isMultiplicative_moebius.map_mul_of_coprime hco, moebius_apply_prime hp]
      have hg : g n = primeDen p * g d := by rw [← hpd, g_mul hco, g_prime hp]
      rw [ite_eq_right (mt Nat.dvd_iff_mod_eq_zero.mpr hv), Int.cast_mul, mul_inv_rev,
        ih d hd1 hdu hdk, Int.cast_neg, Int.cast_natCast, inv_neg, hμ, hg,
        Int.cast_mul, Int.cast_neg, Int.cast_one]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

def den (upper : Bool) (d : ℕ) : ℤ :=
  if d % 2 = 1 then (if upper then -(signedG 11 d) else signedG 11 d) else 0

def coeff (upper : Bool) (d : ℕ) : ℤ := roundedInv (den upper d)

def goal (upper : Bool) : ℤ := if upper then -1490000000000000 else 0

def jump (upper : Bool) (a : ℕ) (s : ℤ × ℤ) : ℤ × ℤ :=
  let w := coeff upper a
  (s.1 + w, s.2 + w * (if w < 0 then (logLo a : ℤ) else logHi a))

def test (upper : Bool) (a : ℕ) (s : ℤ × ℤ) : Prop :=
  goal upper + s.2 ≤ s.1 * (if s.1 < 0 then (logHi (a+1) : ℤ) else logLo a)

instance (upper : Bool) (a : ℕ) (s : ℤ × ℤ) : Decidable (test upper a s) := by
  unfold test
  infer_instance

def check (upper : Bool) (out : ℤ × ℤ) : ℕ → ℕ → ℤ × ℤ → Bool
  | 0, _, s => decide (s = out)
  | k+1, a, s =>
    let t := jump upper a s
    decide (test upper a t) && check upper out k (a+1) t

noncomputable section

def signR (upper : Bool) : ℝ := if upper then -1 else 1

def realCoeff (upper : Bool) (d : ℕ) : ℝ :=
  1000000000 * signR upper * (if Nat.Coprime 2 d then (moebius d : ℝ) / g d else 0)

theorem coeff_le (upper : Bool) {d : ℕ} (hl : 1 ≤ d) (hu : d ≤ 3000) :
    (coeff upper d : ℝ) ≤ realCoeff upper d := by
  refine (roundedInv_le (den upper d)).trans_eq ?_
  have h := signedG_eq 11 d hl (by omega) (by omega)
  have hc : Nat.Coprime 2 d ↔ d % 2 = 1 := Nat.coprime_two_left.trans Nat.odd_iff
  by_cases hd : d % 2 = 1
  · cases upper <;> simp [realCoeff, signR, den, hd, hc, h, inv_neg]
  · simp [realCoeff, den, hd, hc]

def prefixG (upper : Bool) (a : ℕ) (y : ℝ) :=
  ∑ d ∈ Ico 1 a, realCoeff upper d * (L y - L d)

theorem jump_le {upper : Bool} {a : ℕ} {s : ℤ × ℤ} {y : ℝ}
    (ha : 1 ≤ a) (hu : a ≤ 3000) (hy : (a : ℝ) ≤ y) (h : line s y ≤ prefixG upper a y) :
    line (jump upper a s) y ≤ prefixG upper (a+1) y := by
  let w := coeff upper a
  have hw : (w : ℝ) ≤ realCoeff upper a := coeff_le upper ha hu
  have hm := L_mono (by exact_mod_cast ha : (0 : ℝ) < a) hy
  have hn : (w : ℝ) * (L y - ↑(if w < 0 then (logLo a : ℤ) else logHi a)) ≤
      realCoeff upper a * (L y - L a) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hm))
    by_cases hz : w < 0
    · rw [ite_eq_left hz, Int.cast_natCast]
      exact mul_le_mul_of_nonpos_left (sub_le_sub_left (log_bounds ha).1 _)
        (by exact_mod_cast hz.le)
    · rw [ite_eq_right hz, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (log_bounds ha).2 _)
        (by exact_mod_cast not_lt.mp hz)
  unfold prefixG
  rw [sum_Ico_succ_top ha]
  refine le_trans (le_of_eq ?_) (add_le_add h hn)
  dsimp only [line, jump, w]
  rw [Int.cast_add, Int.cast_add, Int.cast_mul]
  ring

theorem test_le {upper : Bool} {a : ℕ} {s : ℤ × ℤ} {y : ℝ} (ha : 1 ≤ a)
    (hl : (a : ℝ) ≤ y) (hu : y < ((a+1 : ℕ) : ℝ)) (ht : test upper a s) :
    (goal upper : ℝ) ≤ line s y := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hlo := (log_bounds ha).1.trans (L_mono ha0 hl)
  have hhi := (L_mono (ha0.trans_le hl) hu.le).trans (log_bounds (by omega)).2
  unfold test at ht
  rw [line, le_sub_iff_add_le]
  by_cases hz : s.1 < 0
  · rw [ite_eq_left hz] at ht
    refine le_trans ?_ (mul_le_mul_of_nonpos_left hhi (by exact_mod_cast hz.le : (s.1 : ℝ) ≤ 0))
    exact_mod_cast ht
  · rw [ite_eq_right hz] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo (by exact_mod_cast (not_lt.mp hz) : (0 : ℝ) ≤ s.1))
    exact_mod_cast ht

theorem prefixG_eq (upper : Bool) {a : ℕ} {y : ℝ} (hy : ⌊y⌋₊ = a) :
    prefixG upper (a+1) y = 1000000000000000 * signR upper * hinge 2 y := by
  have he : Ico 1 (a+1) = Icc 1 a := by ext d; rw [mem_Ico, mem_Icc]; omega
  rw [prefixG, he, hinge, hy, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  unfold realCoeff L Hybrid.lam
  by_cases hc : Nat.Coprime 2 d
  · simp only [ite_eq_left hc]
    ring
  · simp only [ite_eq_right hc, zero_mul, mul_zero]

structure State (upper : Bool) (a : ℕ) (s : ℤ × ℤ) : Prop where
  start : 1 ≤ a
  bound : ∀ y : ℝ, (a : ℝ) ≤ y → line s y ≤ prefixG upper a y
  done : ∀ y : ℝ, 1 ≤ y → y < a →
    (goal upper : ℝ) ≤ 1000000000000000 * signR upper * hinge 2 y

theorem initState (upper : Bool) : State upper 1 (0,0) := by
  refine ⟨le_rfl, ?_, ?_⟩
  · intro y _
    simp [line, prefixG]
  · intro y hy h
    rw [Nat.cast_one] at h
    exact (not_le.mpr h hy).elim

theorem State.step {upper : Bool} {a : ℕ} {s : ℤ × ℤ} (h : State upper a s)
    (hu : a ≤ 3000) (ht : test upper a (jump upper a s)) :
    State upper (a+1) (jump upper a s) := by
  refine ⟨Nat.succ_pos _, ?_, ?_⟩
  · intro y hy
    have hl := (Nat.cast_le.mpr (Nat.le_succ a)).trans hy
    exact jump_le h.start hu hl (h.bound y hl)
  · intro y hy hhi
    rcases lt_or_ge y (a : ℝ) with hlt | hl
    · exact h.done y hy hlt
    have hf : ⌊y⌋₊ = a := (Nat.floor_eq_iff (zero_le_one.trans hy)).mpr
      ⟨hl, by simpa using hhi⟩
    have hb := (test_le h.start hl hhi ht).trans (jump_le h.start hu hl (h.bound y hl))
    rw [prefixG_eq upper hf] at hb
    exact hb

theorem State.run {upper : Bool} {a n : ℕ} {s out : ℤ × ℤ} (h : State upper a s)
    (hu : a+n ≤ 3001) (ht : check upper out n a s = true) : State upper (a+n) out := by
  induction n generalizing a s with
  | zero =>
    simp only [check, decide_eq_true_eq] at ht
    subst out
    simpa using h
  | succ n ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ht
    rw [show a+n.succ = a+1+n by omega]
    exact ih (h.step (by omega) ht.1) (by omega) ht.2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lo501 : State false 501 (-14956080, -1508299212335728) := by
  have h : check false (-14956080, -1508299212335728) 500 1 (0, 0) = true := by decide +kernel
  exact (initState false).run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lo1001 : State false 1001 (-2646781, -1430038686726499) := by
  have h : check false (-2646781, -1430038686726499) 500 501 (-14956080, -1508299212335728) = true := by decide +kernel
  exact lo501.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lo1501 : State false 1501 (-3014141, -1432219779848598) := by
  have h : check false (-3014141, -1432219779848598) 500 1001 (-2646781, -1430038686726499) = true := by decide +kernel
  exact lo1001.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lo2001 : State false 2001 (2965310, -1386347942054321) := by
  have h : check false (2965310, -1386347942054321) 500 1501 (-3014141, -1432219779848598) = true := by decide +kernel
  exact lo1501.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lo2501 : State false 2501 (-2190286, -1425641640769979) := by
  have h : check false (-2190286, -1425641640769979) 500 2001 (2965310, -1386347942054321) = true := by decide +kernel
  exact lo2001.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lo3001 : State false 3001 (-4593437, -1444689387121357) := by
  have h : check false (-4593437, -1444689387121357) 500 2501 (-2190286, -1425641640769979) = true := by decide +kernel
  exact lo2501.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem hi501 : State true 501 (14955880, 1508325645537616) := by
  have h : check true (14955880, 1508325645537616) 500 1 (0, 0) = true := by decide +kernel
  exact (initState true).run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem hi1001 : State true 1001 (2646381, 1430068709174816) := by
  have h : check true (2646381, 1430068709174816) 500 501 (14955880, 1508325645537616) = true := by decide +kernel
  exact hi501.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem hi1501 : State true 1501 (3013535, 1432251398317854) := by
  have h : check true (3013535, 1432251398317854) 500 1001 (2646381, 1430068709174816) = true := by decide +kernel
  exact hi1001.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem hi2001 : State true 2001 (-2966117, 1386380346031179) := by
  have h : check true (-2966117, 1386380346031179) 500 1501 (3013535, 1432251398317854) = true := by decide +kernel
  exact hi1501.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem hi2501 : State true 2501 (2189275, 1425674292745730) := by
  have h : check true (2189275, 1425674292745730) 500 2001 (-2966117, 1386380346031179) = true := by decide +kernel
  exact hi2001.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem hi3001 : State true 3001 (4592227, 1444721816959933) := by
  have h : check true (4592227, 1444721816959933) 500 2501 (2189275, 1425674292745730) = true := by decide +kernel
  exact hi2501.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem bounded {x : ℝ} (hx : 1 ≤ x) (hu : x ≤ 3000) :
    0 ≤ hinge 2 x ∧ hinge 2 x ≤ 149/100 := by
  have h : x < ((3001 : ℕ) : ℝ) := by norm_num; linarith
  have hl := lo3001.done x hx h
  have hr := hi3001.done x hx h
  norm_num [goal, signR] at hl hr
  constructor <;> linarith

end
end Check

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem base_bounds {x : ℝ} (hu : x ≤ 3000) :
    0 ≤ hinge 2 x ∧ hinge 2 x ≤ 149/100 := by
  by_cases h : 1 ≤ x
  · exact Check.bounded h hu
  · have hh : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr (not_le.mp h)
    norm_num [hinge, hh]

end CentralRamp.Wheel30

end

section

-- SPDX-License-Identifier: Apache-2.0

/-! Adapt the Selberg rearrangement of RampSelberg to the wheel 2·3·5.
For a squarefree divisor r, each factor g(p)-1 in the Dirichlet
convolution g * μ exactly matches the cost of omitting p from the hinge. -/

open Finset ArithmeticFunction CentralRamp.Explicit
open CentralRamp.Hybrid (lam)

namespace CentralRamp.Wheel30
noncomputable section

private def gFun : ArithmeticFunction ℝ where
  toFun := g
  map_zero' := by simp [g]

private theorem g_mult : gFun.IsMultiplicative := by
  refine ⟨by norm_num [gFun, g], ?_⟩
  intro d e hc
  exact g_mul hc

def diagWeight : ArithmeticFunction ℝ := gFun * (moebius : ArithmeticFunction ℝ)

theorem diagWeight_mult : diagWeight.IsMultiplicative :=
  g_mult.mul isMultiplicative_moebius.intCast

theorem weight_sum (n : ℕ) : ∑ r ∈ n.divisors, diagWeight r = g n := by
  rw [← ArithmeticFunction.coe_mul_zeta_apply, diagWeight, mul_assoc,
    ArithmeticFunction.coe_moebius_mul_coe_zeta, mul_one]
  rfl

theorem weight_prime {p : ℕ} (hp : p.Prime) : diagWeight p = g p - 1 := by
  have h := weight_sum (p^1)
  rw [Nat.sum_divisors_prime_pow hp, sum_range_succ, sum_range_one, pow_zero, pow_one,
    diagWeight_mult.map_one] at h
  linarith

private theorem local_gcd_lcm {p : ℕ} (hp : p.Prime) (c : ℝ) (d e : ℕ) :
    (if p ∣ d.gcd e then c else 1) * (if p ∣ d.lcm e then c else 1) =
      (if p ∣ d then c else 1) * (if p ∣ e then c else 1) := by
  simp only [Nat.dvd_gcd_iff, hp.dvd_lcm]
  by_cases hd : p ∣ d <;> by_cases he : p ∣ e <;> simp [hd, he]

theorem g_gcd_lcm (d e : ℕ) : g (d.gcd e) * g (d.lcm e) = g d * g e := by
  have h0 : (d.gcd e : ℝ) * (d.lcm e : ℝ) = d*e := by
    exact_mod_cast Nat.gcd_mul_lcm d e
  unfold g
  rw [mul_mul_mul_comm, mul_mul_mul_comm (d.gcd e : ℝ) _ (d.lcm e : ℝ), h0,
    local_gcd_lcm Nat.prime_three, local_gcd_lcm (by decide : Nat.Prime 5)]
  ring

private theorem multiple_hinge {m r : ℕ} (hr : 0 < r) (hc : m.Coprime r)
    {x : ℝ} (hx : 0 < x) :
    (∑ d ∈ (Icc 1 ⌊x⌋₊).filter (fun d => r ∣ d),
      if m.Coprime d then lam x d / g d else 0) =
      ((moebius r : ℝ) / g r) * hinge (m*r) (x/r) := by
  rw [sum_multiples hr, hinge, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk0 : 0 < k := (mem_Icc.mp hk).1
  have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
  by_cases hmk : m.Coprime k
  · by_cases hrk : r.Coprime k
    · have hl := Nat.coprime_mul_iff_right.mpr ⟨hc, hmk⟩
      have hr'k := Nat.coprime_mul_iff_left.mpr ⟨hmk, hrk⟩
      rw [ite_eq_left hl, ite_eq_left hr'k, g_mul hrk]
      simp only [lam, Nat.cast_mul, isMultiplicative_moebius.map_mul_of_coprime hrk,
        Int.cast_mul, Real.log_mul hr' hk', Real.log_div hx.ne' hr']
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · have hn : ¬Squarefree (r*k) := fun h => hrk (Nat.coprime_of_squarefree_mul h)
      simp [Nat.coprime_mul_iff_left, hrk, lam, moebius_eq_zero_of_not_squarefree hn]
  · simp [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, hmk]

private theorem remove_prime {m p : ℕ} (hp : p.Prime) (hc : m.Coprime p)
    {x : ℝ} (hx : 0 < x) :
    hinge (m*p) x = hinge m x + hinge (m*p) (x/p) / g p := by
  let f := fun d : ℕ => if m.Coprime d then lam x d / g d else 0
  have heq : hinge m x =
      ((moebius p : ℝ) / g p) * hinge (m*p) (x/p) + hinge (m*p) x := by
    change (∑ d ∈ Icc 1 ⌊x⌋₊, f d) = _
    rw [← sum_filter_add_sum_filter_not _ (fun d => p ∣ d)]
    refine congrArg₂ (· + ·) (multiple_hinge hp.pos hc hx) ?_
    rw [sum_filter, hinge]
    refine sum_congr rfl fun d _ => ?_
    simp only [Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd, f]
    by_cases hd : p ∣ d <;> simp [hd]
  rw [moebius_apply_prime hp, Int.cast_neg, Int.cast_one] at heq
  rw [heq]
  ring

theorem hinge_bounds (r : ℕ) : Squarefree r → Odd r → ∀ x : ℝ, 0 < x → x ≤ 3000 →
    0 ≤ hinge (2*r) x ∧ diagWeight r * hinge (2*r) x ≤ 149/100 * g r := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro hr ho x hx hcap
    by_cases hr1 : r = 1
    · subst r
      rw [mul_one, diagWeight_mult.map_one, one_mul, show g 1 = 1 by norm_num [g], mul_one]
      exact base_bounds hcap
    obtain ⟨p, hp, s, rfl⟩ := Nat.exists_prime_and_dvd hr1
    rw [mul_comm p s] at hr ho ⊢
    have hs := hr.squarefree_of_dvd (dvd_mul_right s p)
    have hsp := Nat.coprime_of_squarefree_mul hr
    have hso : Odd s := ho.of_dvd_nat (dvd_mul_right s p)
    have hpo : Odd p := ho.of_dvd_nat (dvd_mul_left p s)
    have h2sp : (2*s).Coprime p := Nat.coprime_mul_iff_left.mpr
      ⟨hpo.coprime_two_left, hsp⟩
    have sp := Nat.pos_of_ne_zero hs.ne_zero
    have sl : s < p*s := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt sp
    have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have pp := zero_lt_one.trans hpR
    have gp := g_pos hp.pos
    rw [← Nat.mul_assoc]
    have loop : ∀ n : ℕ, ∀ t : ℝ, 0 < t → t ≤ 3000 → ⌊t⌋₊ = n →
        0 ≤ hinge (2*s*p) t ∧ diagWeight (s*p) * hinge (2*s*p) t ≤
          149/100 * g (s*p) := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n prev =>
        intro t ht htcap hfloor
        by_cases hn : n = 0
        · have hzero := hfloor.trans hn
          simp only [hinge, hzero, Icc_eq_empty_of_lt (by decide : (0 : ℕ) < 1),
            sum_empty, mul_zero]
          exact ⟨le_rfl, mul_nonneg (by norm_num) (g_pos (Nat.mul_pos sp hp.pos)).le⟩
        obtain ⟨h0, hu⟩ := ih s sl hs hso t ht htcap
        have hn' : ⌊t / (p:ℝ)⌋₊ < n := by
          rw [Nat.floor_div_natCast, hfloor]
          exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
        have htc := (div_le_self ht.le hpR.le).trans htcap
        obtain ⟨hv, hv'⟩ := prev _ hn' _ (div_pos ht pp) htc rfl
        rw [remove_prime hp h2sp ht, mul_add, mul_div_assoc']
        refine ⟨add_nonneg h0 (div_nonneg hv gp.le), ?_⟩
        have bound := div_le_div_of_nonneg_right hv' gp.le
        rw [g_mul hsp, ← mul_assoc (149/100 : ℝ) (g s) (g p),
          mul_div_cancel_right₀ _ gp.ne'] at bound
        have hw : diagWeight (s*p) = diagWeight s * (g p-1) := by
          rw [diagWeight_mult.map_mul_of_coprime hsp, weight_prime hp]
        rw [hw] at bound
        rw [hw, g_mul hsp]
        have hmain := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (g_prime_gt hp).le)
        linarith only [bound, hmain]
    exact loop _ x hx hcap rfl

def column (y : ℝ) (r : ℕ) :=
  ∑ d ∈ (Icc 1 ⌊y⌋₊).filter Odd, if r ∣ d then lam y d / g d else 0

theorem column_eq {r : ℕ} (hr : 0 < r) (ho : Odd r) {x : ℝ} (hx : 0 < x) :
    column x r = ((moebius r : ℝ) / g r) * hinge (2*r) (x/r) := by
  rw [← multiple_hinge hr ho.coprime_two_left hx, column, sum_filter, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  simp only [Nat.coprime_two_left]
  by_cases hd : r ∣ d <;> simp [hd]

private theorem single_column {r : ℕ} (hr : 0 < r) {x : ℝ} (hx : 0 < x) (hu : x ≤ 3000) :
    diagWeight r * column x r ^ 2 ≤ 149/100 * ((moebius r : ℝ) * column x r) := by
  by_cases ho : Odd r
  · rw [column_eq hr ho hx]
    by_cases hs : Squarefree r
    · have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
      have hgr := g_pos hr
      have hp := zero_lt_one.trans_le hr'
      obtain ⟨h0, hb⟩ := hinge_bounds r hs ho _ (div_pos hx hp)
        ((div_le_self hx.le hr').trans hu)
      have bound := mul_le_mul_of_nonneg_right hb
        (mul_nonneg (sq_nonneg (moebius r : ℝ)) h0)
      field_simp
      linarith only [bound]
    · simp [moebius_eq_zero_of_not_squarefree hs]
  · have hz : column x r = 0 := by
      unfold column
      refine sum_eq_zero fun d hd => ?_
      have hod : Odd d := (mem_filter.mp hd).2
      exact ite_eq_right fun h => ho (hod.of_dvd_nat h)
    simp [hz]

theorem signed_columns {x : ℝ} (hx : 1 ≤ x) :
    ∑ r ∈ Icc 1 ⌊x⌋₊, (moebius r : ℝ) * column x r = Real.log x := by
  unfold column
  simp_rw [mul_sum]
  rw [sum_comm]
  have h1 := (Nat.one_le_floor_iff x).mpr hx
  have hm : 1 ∈ (Icc 1 ⌊x⌋₊).filter Odd :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, h1⟩, by decide⟩
  rw [sum_eq_single_of_mem 1 hm]
  · simp [Nat.dvd_one, lam, h1, mul_ite, show g 1 = 1 by norm_num [g]]
  · intro d hd hn
    obtain ⟨hp, hlu⟩ := mem_Icc.mp (mem_filter.mp hd).1
    have hμ : (∑ r ∈ d.divisors, (moebius r : ℝ)) = 0 := by
      rw [← Int.cast_sum, ← ArithmeticFunction.coe_mul_zeta_apply,
        ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply_ne hn,
        Int.cast_zero]
    simp_rw [mul_ite, mul_zero]
    rw [← sum_filter, divisor_filter hp hlu, ← sum_mul, hμ, zero_mul]

theorem V_eq (y : ℝ) :
    V y = 4/15 * ∑ r ∈ Icc 1 ⌊y⌋₊, diagWeight r * column y r ^ 2 := by
  let I := Icc 1 ⌊y⌋₊
  let J := I.filter Odd
  let f := fun (r d : ℕ) => if r ∣ d then lam y d / g d else 0
  let term := fun (r d e : ℕ) => diagWeight r * f r d * f r e
  have entry (d e : ℕ) (hd : d ∈ J) (he : e ∈ J) :
      lam y d * lam y e / g (d.lcm e) = ∑ r ∈ I, term r d e := by
    obtain ⟨dp, du⟩ := mem_Icc.mp (mem_filter.mp hd).1
    have ep := (mem_Icc.mp (mem_filter.mp he).1).1
    have hpos := Nat.gcd_pos_of_pos_left e dp
    have hle := (Nat.le_of_dvd dp (Nat.gcd_dvd_left d e)).trans du
    have htot : (∑ r ∈ I, if r ∣ d.gcd e then diagWeight r else 0) = g (d.gcd e) := by
      rw [← sum_filter, divisor_filter hpos hle, weight_sum]
    have d0 := g_pos dp
    have e0 := g_pos ep
    have l0 := g_pos (Nat.pos_of_ne_zero
      (Nat.lcm_ne_zero (show 0 < d from dp).ne' (show 0 < e from ep).ne'))
    calc
      _ = (lam y d / g d) * (lam y e / g e) * g (d.gcd e) := by
        field_simp
        linear_combination -(lam y d * lam y e) * g_gcd_lcm d e
      _ = _ := by
        rw [← htot, mul_sum]
        refine sum_congr rfl fun r _ => ?_
        by_cases hd' : r ∣ d <;> by_cases he' : r ∣ e <;>
          simp [Nat.dvd_gcd_iff, term, f, hd', he']
        ring
  unfold V
  refine congrArg (fun z : ℝ => 4/15 * z) ?_
  calc
    _ = ∑ i ∈ J ×ˢ J, ∑ r ∈ I, term r i.1 i.2 := by
      rw [sum_product]
      exact sum_congr rfl fun d hd => sum_congr rfl fun e he => entry d e hd he
    _ = ∑ r ∈ I, ∑ i ∈ J ×ˢ J, term r i.1 i.2 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun r _ => ?_
      rw [sum_product, column, pow_two, sum_mul, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      dsimp [term, f]
      ring

theorem V_le_sharp {y : ℝ} (hl : 1 ≤ y) (hu : y ≤ 3000) :
    V y ≤ 149/375 * Real.log y := by
  have h : (∑ r ∈ Icc 1 ⌊y⌋₊, diagWeight r * column y r ^ 2) ≤
      149/100 * Real.log y := by
    rw [← signed_columns hl, mul_sum]
    exact sum_le_sum fun _ hr => single_column (mem_Icc.mp hr).1 (zero_lt_one.trans_le hl) hu
  rw [V_eq]
  linarith only [h]

theorem V_le {y : ℝ} (hl : 600 ≤ y) (hu : y ≤ 3000) :
    V y ≤ 2/5 * Real.log y := by
  have h : 1 ≤ y := by linarith
  exact (V_le_sharp h hu).trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.log_nonneg h))

end
end CentralRamp.Wheel30

end

section

-- SPDX-License-Identifier: Apache-2.0

/-! Difference of two logarithmic ramps. The diagonal rearrangement is
the one in RampWheel30Diag, with the same weight at each common divisor. -/

open Finset ArithmeticFunction CentralRamp.Explicit

namespace CentralRamp.Wheel30
noncomputable section

def lamDiff (y A : ℝ) (d : ℕ) : ℝ :=
  Hybrid.lam y d - (if d ≤ ⌊A⌋₊ then Hybrid.lam A d else 0)

def Vdiff (y A : ℝ) : ℝ :=
  4/15 * ∑ d ∈ (Icc 1 ⌊y⌋₊).filter Odd,
    ∑ e ∈ (Icc 1 ⌊y⌋₊).filter Odd,
      lamDiff y A d * lamDiff y A e / g (d.lcm e)

def columnDiff (y A : ℝ) (r : ℕ) : ℝ :=
  ∑ d ∈ (Icc 1 ⌊y⌋₊).filter Odd, if r ∣ d then lamDiff y A d / g d else 0

theorem lamDiff_eq {A : ℝ} (ha : 0 ≤ A) (y : ℝ) (d : ℕ) :
    lamDiff y A d = (moebius d : ℝ) * (Real.log y - Real.log (max A d)) := by
  rw [lamDiff]
  by_cases hd : d ≤ ⌊A⌋₊
  · rw [ite_eq_left hd, max_eq_left ((Nat.le_floor_iff ha).mp hd)]
    unfold Hybrid.lam
    ring
  · rw [ite_eq_right hd, max_eq_right ((Nat.floor_lt ha).mp (not_le.mp hd)).le, sub_zero, Hybrid.lam]

theorem columnDiff_eq {A : ℝ} (ha : 0 ≤ A) (y : ℝ) {r : ℕ} (hr : 0 < r) :
    columnDiff y A r =
      ∑ k ∈ Icc 1 ⌊y/r⌋₊, (if Nat.Coprime 2 (r*k) then (moebius (r*k) : ℝ) / g (r*k) else 0) *
        (Real.log y - Real.log (max A ((r*k : ℕ) : ℝ))) := by
  let f := fun d : ℕ => if Odd d then lamDiff y A d / g d else 0
  have he : columnDiff y A r = ∑ d ∈ (Icc 1 ⌊y⌋₊).filter (fun d => r ∣ d), f d := by
    rw [columnDiff, sum_filter, sum_filter]
    refine sum_congr rfl fun d _ => ?_
    by_cases hd : r ∣ d <;> simp [hd, f]
  rw [he, sum_multiples hr]
  refine sum_congr rfl fun k _ => ?_
  simp only [f, lamDiff_eq ha, Nat.coprime_two_left]
  by_cases h : Odd (r*k)
  · simp only [ite_eq_left h]
    ring
  · simp [h]

theorem columnDiff_zero (y A : ℝ) {r : ℕ} (hn : ¬ Squarefree r) :
    columnDiff y A r = 0 := by
  unfold columnDiff
  refine sum_eq_zero fun d hd => ?_
  by_cases h : r ∣ d
  · have hs : ¬Squarefree d := fun hs => hn (hs.squarefree_of_dvd h)
    simp [lamDiff, Hybrid.lam, moebius_eq_zero_of_not_squarefree hs]
  · simp [h]

theorem columnDiff_even (y A : ℝ) {r : ℕ} (hn : ¬ Odd r) :
    columnDiff y A r = 0 := by
  unfold columnDiff
  refine sum_eq_zero fun d hd => ?_
  have hod : Odd d := (mem_filter.mp hd).2
  exact ite_eq_right fun h => hn (hod.of_dvd_nat h)

theorem Vdiff_eq (y A : ℝ) :
    Vdiff y A = 4/15 * ∑ r ∈ Icc 1 ⌊y⌋₊, diagWeight r * columnDiff y A r ^ 2 := by
  let I := Icc 1 ⌊y⌋₊
  let J := I.filter Odd
  let f := fun (r d : ℕ) => if r ∣ d then lamDiff y A d / g d else 0
  let term := fun (r d e : ℕ) => diagWeight r * f r d * f r e
  have entry (d e : ℕ) (hd : d ∈ J) (he : e ∈ J) :
      lamDiff y A d * lamDiff y A e / g (d.lcm e) = ∑ r ∈ I, term r d e := by
    obtain ⟨dp, du⟩ := mem_Icc.mp (mem_filter.mp hd).1
    have ep := (mem_Icc.mp (mem_filter.mp he).1).1
    have hpos := Nat.gcd_pos_of_pos_left e dp
    have hle := (Nat.le_of_dvd dp (Nat.gcd_dvd_left d e)).trans du
    have htot : (∑ r ∈ I, if r ∣ d.gcd e then diagWeight r else 0) = g (d.gcd e) := by
      rw [← sum_filter, divisor_filter hpos hle, weight_sum]
    have d0 := g_pos dp
    have e0 := g_pos ep
    have l0 := g_pos (Nat.pos_of_ne_zero
      (Nat.lcm_ne_zero (show 0 < d from dp).ne' (show 0 < e from ep).ne'))
    calc
      _ = (lamDiff y A d / g d) * (lamDiff y A e / g e) * g (d.gcd e) := by
        field_simp
        linear_combination -(lamDiff y A d * lamDiff y A e) * g_gcd_lcm d e
      _ = _ := by
        rw [← htot, mul_sum]
        refine sum_congr rfl fun r _ => ?_
        by_cases hd' : r ∣ d <;> by_cases he' : r ∣ e <;>
          simp [Nat.dvd_gcd_iff, term, f, hd', he']
        ring
  unfold Vdiff
  refine congrArg (fun z : ℝ => 4/15 * z) ?_
  calc
    _ = ∑ i ∈ J ×ˢ J, ∑ r ∈ I, term r i.1 i.2 := by
      rw [sum_product]
      exact sum_congr rfl fun d hd => sum_congr rfl fun e he => entry d e hd he
    _ = ∑ r ∈ I, ∑ i ∈ J ×ˢ J, term r i.1 i.2 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun r _ => ?_
      rw [sum_product, columnDiff, pow_two, sum_mul, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun e _ => ?_
      dsimp [term, f]
      ring

end
end CentralRamp.Wheel30

end

section

/-! Extending the basic hinge to 87². Only the first Selberg column needs
the longer interval. Its improved bound pays for a smaller coefficient. -/

open Finset ArithmeticFunction
open CentralRamp.Explicit.MassCheck
open Conjectures.Goldbach.GmUnsmoothPsiApAux

namespace CentralRamp.Wheel30
namespace Wide

open Check (signedG signedG_eq realCoeff signR prefixG prefixG_eq)

def den (upper : Bool) (d : ℕ) : ℤ :=
  if d % 2 = 1 then (if upper then -(signedG 12 d) else signedG 12 d) else 0

def coeff (upper : Bool) (d : ℕ) : ℤ := roundedInv (den upper d)

def goal (upper : Bool) : ℤ := if upper then -1415000000000000 else 1406000000000000

def jump (upper : Bool) (a : ℕ) (s : ℤ × ℤ) : ℤ × ℤ :=
  let w := coeff upper a
  (s.1 + w, s.2 + w * (if w < 0 then (logLo a : ℤ) else logHi a))

def test (upper : Bool) (a : ℕ) (s : ℤ × ℤ) : Prop :=
  a < 600 ∨ goal upper + s.2 ≤ s.1 * (if s.1 < 0 then (logHi (a+1) : ℤ) else logLo a)

instance (upper : Bool) (a : ℕ) (s : ℤ × ℤ) : Decidable (test upper a s) := by
  unfold test
  infer_instance

def check (upper : Bool) (out : ℤ × ℤ) : ℕ → ℕ → ℤ × ℤ → Bool
  | 0, _, s => decide (s = out)
  | k+1, a, s =>
    let t := jump upper a s
    decide (test upper a t) && check upper out k (a+1) t

noncomputable section

theorem coeff_le (upper : Bool) {d : ℕ} (hl : 1 ≤ d) (hu : d ≤ 7569) :
    (coeff upper d : ℝ) ≤ realCoeff upper d := by
  refine (roundedInv_le (den upper d)).trans_eq ?_
  have h := signedG_eq 12 d hl (by omega) (by omega)
  have hc : Nat.Coprime 2 d ↔ d % 2 = 1 := Nat.coprime_two_left.trans Nat.odd_iff
  by_cases hd : d % 2 = 1
  · cases upper <;> simp [realCoeff, signR, den, hd, hc, h, inv_neg]
  · simp [realCoeff, den, hd, hc]

theorem jump_le {upper : Bool} {a : ℕ} {s : ℤ × ℤ} {y : ℝ}
    (ha : 1 ≤ a) (hu : a ≤ 7569) (hy : (a : ℝ) ≤ y) (h : line s y ≤ prefixG upper a y) :
    line (jump upper a s) y ≤ prefixG upper (a+1) y := by
  let w := coeff upper a
  have hw : (w : ℝ) ≤ realCoeff upper a := coeff_le upper ha hu
  have hm := L_mono (by exact_mod_cast ha : (0 : ℝ) < a) hy
  have hn : (w : ℝ) * (L y - ↑(if w < 0 then (logLo a : ℤ) else logHi a)) ≤
      realCoeff upper a * (L y - L a) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hm))
    by_cases hz : w < 0
    · rw [ite_eq_left hz, Int.cast_natCast]
      exact mul_le_mul_of_nonpos_left (sub_le_sub_left (log_bounds ha).1 _)
        (by exact_mod_cast hz.le)
    · rw [ite_eq_right hz, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (log_bounds ha).2 _)
        (by exact_mod_cast not_lt.mp hz)
  unfold prefixG
  rw [sum_Ico_succ_top ha]
  refine le_trans (le_of_eq ?_) (add_le_add h hn)
  dsimp only [line, jump, w]
  rw [Int.cast_add, Int.cast_add, Int.cast_mul]
  ring

theorem test_le {upper : Bool} {a : ℕ} {s : ℤ × ℤ} {y : ℝ} (ha : 1 ≤ a)
    (hl : (a : ℝ) ≤ y) (hu : y < ((a+1 : ℕ) : ℝ)) (hy : 600 ≤ y) (ht : test upper a s) :
    (goal upper : ℝ) ≤ line s y := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hlo := (log_bounds ha).1.trans (L_mono ha0 hl)
  have hhi := (L_mono (ha0.trans_le hl) hu.le).trans (log_bounds (by omega)).2
  have hbig : 600 ≤ a := by
    have h : 600 < a+1 := by exact_mod_cast hy.trans_lt hu
    omega
  unfold test at ht
  have ht := Or.resolve_left ht (not_lt.mpr hbig)
  rw [line, le_sub_iff_add_le]
  by_cases hz : s.1 < 0
  · rw [ite_eq_left hz] at ht
    refine le_trans ?_ (mul_le_mul_of_nonpos_left hhi (by exact_mod_cast hz.le : (s.1 : ℝ) ≤ 0))
    exact_mod_cast ht
  · rw [ite_eq_right hz] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo (by exact_mod_cast (not_lt.mp hz) : (0 : ℝ) ≤ s.1))
    exact_mod_cast ht

structure State (upper : Bool) (a : ℕ) (s : ℤ × ℤ) : Prop where
  start : 1 ≤ a
  bound : ∀ y : ℝ, (a : ℝ) ≤ y → line s y ≤ prefixG upper a y
  done : ∀ y : ℝ, 600 ≤ y → y < a →
    (goal upper : ℝ) ≤ 1000000000000000 * signR upper * hinge 2 y

theorem initState (upper : Bool) : State upper 1 (0,0) := by
  refine ⟨le_rfl, ?_, ?_⟩
  · intro y _
    simp [line, prefixG]
  · intro y hy h
    rw [Nat.cast_one] at h
    linarith

theorem State.step {upper : Bool} {a : ℕ} {s : ℤ × ℤ} (h : State upper a s)
    (hu : a ≤ 7569) (ht : test upper a (jump upper a s)) :
    State upper (a+1) (jump upper a s) := by
  refine ⟨Nat.succ_pos _, ?_, ?_⟩
  · intro y hy
    have hl := (Nat.cast_le.mpr (Nat.le_succ a)).trans hy
    exact jump_le h.start hu hl (h.bound y hl)
  · intro y hy hhi
    rcases lt_or_ge y (a : ℝ) with hlt | hl
    · exact h.done y hy hlt
    have hf : ⌊y⌋₊ = a := (Nat.floor_eq_iff (by linarith : 0 ≤ y)).mpr
      ⟨hl, by simpa using hhi⟩
    have hb := (test_le h.start hl hhi hy ht).trans (jump_le h.start hu hl (h.bound y hl))
    rw [prefixG_eq upper hf] at hb
    exact hb

theorem State.run {upper : Bool} {a n : ℕ} {s out : ℤ × ℤ} (h : State upper a s)
    (hu : a+n ≤ 7570) (ht : check upper out n a s = true) : State upper (a+n) out := by
  induction n generalizing a s with
  | zero =>
    simp only [check, decide_eq_true_eq] at ht
    subst out
    simpa using h
  | succ n ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at ht
    rw [show a+n.succ = a+1+n by omega]
    exact ih (h.step (by omega) ht.1) (by omega) ht.2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lo501 : State false 501 (-14956080, -1508299212335728) := by
  have h : check false (-14956080, -1508299212335728) 500 1 (0, 0) = true := by decide +kernel
  exact (initState false).run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lo1001 : State false 1001 (-2646781, -1430038686726499) := by
  have h : check false (-2646781, -1430038686726499) 500 501 (-14956080, -1508299212335728) = true := by decide +kernel
  exact lo501.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lo1501 : State false 1501 (-3014141, -1432219779848598) := by
  have h : check false (-3014141, -1432219779848598) 500 1001 (-2646781, -1430038686726499) = true := by decide +kernel
  exact lo1001.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lo2001 : State false 2001 (2965310, -1386347942054321) := by
  have h : check false (2965310, -1386347942054321) 500 1501 (-3014141, -1432219779848598) = true := by decide +kernel
  exact lo1501.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lo2501 : State false 2501 (-2190286, -1425641640769979) := by
  have h : check false (-2190286, -1425641640769979) 500 2001 (2965310, -1386347942054321) = true := by decide +kernel
  exact lo2001.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lo3001 : State false 3001 (-4593437, -1444689387121357) := by
  have h : check false (-4593437, -1444689387121357) 500 2501 (-2190286, -1425641640769979) = true := by decide +kernel
  exact lo2501.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lo3501 : State false 3501 (440288, -1404444865423561) := by
  have h : check false (440288, -1404444865423561) 500 3001 (-4593437, -1444689387121357) = true := by decide +kernel
  exact lo3001.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lo4001 : State false 4001 (-427112, -1411314151767573) := by
  have h : check false (-427112, -1411314151767573) 500 3501 (440288, -1404444865423561) = true := by decide +kernel
  exact lo3501.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lo4501 : State false 4501 (-702966, -1413281214677321) := by
  have h : check false (-702966, -1413281214677321) 500 4001 (-427112, -1411314151767573) = true := by decide +kernel
  exact lo4001.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lo5001 : State false 5001 (-24483, -1407555598140955) := by
  have h : check false (-24483, -1407555598140955) 500 4501 (-702966, -1413281214677321) = true := by decide +kernel
  exact lo4501.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lo5501 : State false 5501 (117259, -1406386912009746) := by
  have h : check false (117259, -1406386912009746) 500 5001 (-24483, -1407555598140955) = true := by decide +kernel
  exact lo5001.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lo6001 : State false 6001 (-1872699, -1423558841598517) := by
  have h : check false (-1872699, -1423558841598517) 500 5501 (117259, -1406386912009746) = true := by decide +kernel
  exact lo5501.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lo6501 : State false 6501 (-1427207, -1419671246616529) := by
  have h : check false (-1427207, -1419671246616529) 500 6001 (-1872699, -1423558841598517) = true := by decide +kernel
  exact lo6001.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lo7001 : State false 7001 (-3875537, -1441328017706038) := by
  have h : check false (-3875537, -1441328017706038) 500 6501 (-1427207, -1419671246616529) = true := by decide +kernel
  exact lo6501.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lo7501 : State false 7501 (954970, -1398428463725917) := by
  have h : check false (954970, -1398428463725917) 500 7001 (-3875537, -1441328017706038) = true := by decide +kernel
  exact lo7001.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem lo7570 : State false 7570 (-1283499, -1418413021282120) := by
  have h : check false (-1283499, -1418413021282120) 69 7501 (954970, -1398428463725917) = true := by decide +kernel
  exact lo7501.run (n := 69) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem hi501 : State true 501 (14955880, 1508325645537616) := by
  have h : check true (14955880, 1508325645537616) 500 1 (0, 0) = true := by decide +kernel
  exact (initState true).run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem hi1001 : State true 1001 (2646381, 1430068709174816) := by
  have h : check true (2646381, 1430068709174816) 500 501 (14955880, 1508325645537616) = true := by decide +kernel
  exact hi501.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem hi1501 : State true 1501 (3013535, 1432251398317854) := by
  have h : check true (3013535, 1432251398317854) 500 1001 (2646381, 1430068709174816) = true := by decide +kernel
  exact hi1001.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem hi2001 : State true 2001 (-2966117, 1386380346031179) := by
  have h : check true (-2966117, 1386380346031179) 500 1501 (3013535, 1432251398317854) = true := by decide +kernel
  exact hi1501.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem hi2501 : State true 2501 (2189275, 1425674292745730) := by
  have h : check true (2189275, 1425674292745730) 500 2001 (-2966117, 1386380346031179) = true := by decide +kernel
  exact hi2001.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem hi3001 : State true 3001 (4592227, 1444721816959933) := by
  have h : check true (4592227, 1444721816959933) 500 2501 (2189275, 1425674292745730) = true := by decide +kernel
  exact hi2501.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem hi3501 : State true 3501 (-441705, 1404476831964133) := by
  have h : check true (-441705, 1404476831964133) 500 3001 (4592227, 1444721816959933) = true := by decide +kernel
  exact hi3001.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem hi4001 : State true 4001 (425494, 1411345722367988) := by
  have h : check true (425494, 1411345722367988) 500 3501 (-441705, 1404476831964133) = true := by decide +kernel
  exact hi3501.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem hi4501 : State true 4501 (701146, 1413312149685275) := by
  have h : check true (701146, 1413312149685275) 500 4001 (425494, 1411345722367988) = true := by decide +kernel
  exact hi4001.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem hi5001 : State true 5001 (22460, 1407585667227929) := by
  have h : check true (22460, 1407585667227929) 500 4501 (701146, 1413312149685275) = true := by decide +kernel
  exact hi4501.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem hi5501 : State true 5501 (-119483, 1406416020430464) := by
  have h : check true (-119483, 1406416020430464) 500 5001 (22460, 1407585667227929) = true := by decide +kernel
  exact hi5001.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem hi6001 : State true 6001 (1870271, 1423586892232297) := by
  have h : check true (1870271, 1423586892232297) 500 5501 (-119483, 1406416020430464) = true := by decide +kernel
  exact hi5501.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem hi6501 : State true 6501 (1424576, 1419698169897762) := by
  have h : check true (1424576, 1419698169897762) 500 6001 (1870271, 1423586892232297) = true := by decide +kernel
  exact hi6001.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem hi7001 : State true 7001 (3872707, 1441353785069386) := by
  have h : check true (3872707, 1441353785069386) 500 6501 (1424576, 1419698169897762) = true := by decide +kernel
  exact hi6501.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem hi7501 : State true 7501 (-958005, 1398453041347813) := by
  have h : check true (-958005, 1398453041347813) 500 7001 (3872707, 1441353785069386) = true := by decide +kernel
  exact hi7001.run (n := 500) (by decide) h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem hi7570 : State true 7570 (1280434, 1418437429683999) := by
  have h : check true (1280434, 1418437429683999) 69 7501 (-958005, 1398453041347813) = true := by decide +kernel
  exact hi7501.run (n := 69) (by decide) h

end
end Wide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem hinge_two_wide {x : ℝ} (hl : 600 ≤ x) (hu : x ≤ 7569) :
    1406/1000 ≤ hinge 2 x ∧ hinge 2 x ≤ 1415/1000 := by
  have h : x < ((7570 : ℕ) : ℝ) := by norm_num; linarith
  have hlo := Wide.lo7570.done x hl h
  have hhi := Wide.hi7570.done x hl h
  norm_num [Wide.goal, Check.signR] at hlo hhi
  constructor <;> linarith

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem base_bounds_wide {x : ℝ} (hu : x ≤ 7569) :
    0 ≤ hinge 2 x ∧ hinge 2 x ≤ 149/100 := by
  rcases le_total x 600 with h | h
  · exact base_bounds (by linarith)
  obtain ⟨hl,hh⟩ := hinge_two_wide h hu
  constructor <;> linarith

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem other_column {r : ℕ} (hr : 0 < r) (hne : r ≠ 1)
    {x : ℝ} (hx : 0 < x) (hu : x ≤ 7569) :
    diagWeight r * column x r ^ 2 ≤ 149/100 * ((moebius r : ℝ) * column x r) := by
  by_cases ho : Odd r
  · rw [column_eq hr ho hx]
    by_cases hs : Squarefree r
    · have hr' : (3 : ℝ) ≤ r := by
        have hodd := Nat.odd_iff.mp ho
        exact_mod_cast (show 3 ≤ r by omega)
      have hgr := g_pos hr
      have hp : (0 : ℝ) < r := by linarith
      have hcap : x / r ≤ 3000 := (div_le_iff₀ hp).mpr (by linarith)
      obtain ⟨h0, hb⟩ := hinge_bounds r hs ho _ (div_pos hx hp) hcap
      have bound := mul_le_mul_of_nonneg_right hb
        (mul_nonneg (sq_nonneg (moebius r : ℝ)) h0)
      field_simp
      linarith only [bound]
    · simp [moebius_eq_zero_of_not_squarefree hs]
  · have hz : column x r = 0 := by
      unfold column
      refine sum_eq_zero fun d hd => ?_
      have hod : Odd d := (mem_filter.mp hd).2
      exact ite_eq_right fun h => ho (hod.of_dvd_nat h)
    simp [hz]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem V_le_wide_sharp {y : ℝ} (hl : 600 ≤ y) (hu : y ≤ 7569) :
    V y ≤ 1577/4000 * Real.log y := by
  let I := Icc 1 ⌊y⌋₊
  have h1 : 1 ≤ y := by linarith
  have h0 := zero_lt_one.trans_le h1
  have hm : 1 ∈ I := mem_Icc.mpr ⟨le_rfl, (Nat.one_le_floor_iff y).mpr h1⟩
  have hrest : (∑ r ∈ I.erase 1, diagWeight r * column y r ^ 2) ≤
      149/100 * ∑ r ∈ I.erase 1, (moebius r : ℝ) * column y r := by
    rw [mul_sum]
    refine sum_le_sum fun r hr => ?_
    obtain ⟨hn, hi⟩ := mem_erase.mp hr
    exact other_column (mem_Icc.mp hi).1 hn h0 hu
  have hc : column y 1 = hinge 2 y := by
    rw [column_eq (r := 1) (by decide) (by decide) h0, show g 1 = 1 by norm_num [g]]
    simp
  obtain ⟨ha,hb⟩ := hinge_two_wide hl hu
  have hgap : diagWeight 1 * column y 1 ^ 2 + 105/1000 ≤
      149/100 * ((moebius 1 : ℝ) * column y 1) := by
    rw [hc, diagWeight_mult.map_one]
    norm_num
    nlinarith only [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ hinge 2 y), ha]
  have hlog : Real.log y ≤ 9 := by
    have h := (L_mono h0 (by exact_mod_cast hu : y ≤ ((7569 : ℕ) : ℝ))).trans
      (log_bounds (by decide : 1 ≤ 7569)).2
    have hc : logHi 7569 ≤ 9000000 := by decide +kernel
    have hb : (logHi 7569 : ℝ) ≤ 9000000 := by exact_mod_cast hc
    unfold L at h
    linarith only [h, hb]
  have hz := signed_columns h1
  rw [← sum_erase_add _ _ hm] at hz
  rw [V_eq, ← sum_erase_add _ _ hm]
  linarith only [hz, hrest, hgap, hlog]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
theorem V_le_wide {y : ℝ} (hl : 600 ≤ y) (hu : y ≤ 7569) :
    V y ≤ 397/1000 * Real.log y := by
  exact (V_le_wide_sharp hl hu).trans (mul_le_mul_of_nonneg_right (by norm_num)
    (Real.log_nonneg (by linarith)))

end CentralRamp.Wheel30

end

section

/-! Integer upper envelopes for the absolute values of the individual
difference columns. Each step handles one whole real interval in log y. -/

open Finset ArithmeticFunction CentralRamp.Explicit.MassCheck
open Conjectures.Goldbach.GmUnsmoothPsiApAux

namespace CentralRamp.Wheel30
namespace DiffCheck

/-- On squarefree inputs, the integer value of diagWeight. -/
def factor : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, n =>
    if n = 1 then 1 else
    let p := smallFactor n
    let d := n / p
    if d % p = 0 then 0 else (primeDen p - 1) * factor k d

theorem factor_eq (k n : ℕ) (hs : Squarefree n) (hu : n ≤ 1048576) (hk : n < 2^(k+1)) :
    (factor k n : ℝ) = diagWeight n := by
  induction k generalizing n with
  | zero =>
    have hn := hs.ne_zero
    have h : n = 1 := by omega
    simp [h, factor, diagWeight_mult.map_one]
  | succ k ih =>
    by_cases h1 : n = 1
    · simp [h1, factor, diagWeight_mult.map_one]
    have hn := Nat.pos_of_ne_zero hs.ne_zero
    let p := smallFactor n
    let d := n/p
    have hfac : p = n.minFac := smallFactor_eq (by omega) hu
    have hp : p.Prime := by rw [hfac]; exact Nat.minFac_prime h1
    have hdvd : p ∣ n := by rw [hfac]; exact Nat.minFac_dvd n
    have hpd : p*d = n := Nat.mul_div_cancel' hdvd
    have hdu : d ≤ 1048576 := (Nat.div_le_self n p).trans hu
    have hdk : d < 2^(k+1) := by
      have hle : 2*d ≤ n := (Nat.mul_le_mul_right d hp.two_le).trans_eq hpd
      rw [pow_succ] at hk
      omega
    have hs' : Squarefree (p*d) := hpd.symm ▸ hs
    have hco := Nat.coprime_of_squarefree_mul hs'
    have hsd := hs'.squarefree_of_dvd (dvd_mul_left d p)
    have hmod := mt Nat.dvd_iff_mod_eq_zero.mpr (hp.coprime_iff_not_dvd.mp hco)
    have hpos : 1 ≤ primeDen p := by
      have h := (g_prime_gt hp).le
      rw [g_prime hp] at h
      exact_mod_cast h
    have hmul := diagWeight_mult.map_mul_of_coprime hco
    rw [hpd, weight_prime hp, g_prime hp] at hmul
    rw [factor, ite_eq_right h1]
    change (↑(if d % p = 0 then 0 else (primeDen p-1) * factor k d) : ℝ) = _
    rw [ite_eq_right hmod, Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one,
      ih d hsd hdu hdk, hmul]

theorem coeff_le (b : Bool) {d : ℕ} (hl : 1 ≤ d) (hu : d ≤ 4095) :
    (Check.coeff b d : ℝ) ≤ Check.realCoeff b d := by
  refine (roundedInv_le (Check.den b d)).trans_eq ?_
  have h := Check.signedG_eq 11 d hl (by omega) (by omega)
  have hc : Nat.Coprime 2 d ↔ d % 2 = 1 := Nat.coprime_two_left.trans Nat.odd_iff
  by_cases hd : d % 2 = 1
  · cases b <;> simp [Check.realCoeff, Check.signR, Check.den, hd, hc, h, inv_neg]
  · simp [Check.realCoeff, Check.den, hd, hc]

def update (A d : ℕ) (b : Bool) (s : ℤ × ℤ) : ℤ × ℤ :=
  let w := Check.coeff b d
  let j := max A d
  (s.1 + w, s.2 + w * (if w < 0 then (logLo j : ℤ) else logHi j))

def loss (lo hi : ℕ) (s : ℤ × ℤ) : ℕ :=
  (s.2 - s.1 * (if s.1 < 0 then (logHi hi : ℤ) else logLo lo)).toNat

def sweep (A U r : ℕ) (b : Bool) (n : ℕ) : (ℤ × ℤ) × ℕ :=
  Nat.rec (motive := fun _ => (ℤ × ℤ) × ℕ) ((0,0),0) (fun k acc =>
    let d := r*(k+1)
    let s := update A d b acc.1
    (s, max acc.2 (loss (max A d) (min U (d+r)) s))) n

def peak (A U r : ℕ) : ℕ :=
  max (sweep A U r false (U/r)).2 (sweep A U r true (U/r)).2

def cost (A U r : ℕ) : ℕ :=
  if r % 2 = 1 then
    let w := factor 11 r
    if w = 0 then 0 else w * peak A U r ^ 2
  else 0

theorem sweep_mono (A U r : ℕ) (b : Bool) :
    Monotone (fun n => (sweep A U r b n).2) := by
  apply monotone_nat_of_le_succ
  intro k
  change (sweep A U r b k).2 ≤ max (sweep A U r b k).2
    (loss (max A (r*(k+1))) (min U (r*(k+1)+r)) (update A (r*(k+1)) b (sweep A U r b k).1))
  exact le_max_left _ _

noncomputable section

def term (A d : ℕ) (b : Bool) (y : ℝ) :=
  Check.realCoeff b d * (L y - L (max A d : ℕ))

theorem update_le {A d : ℕ} {y : ℝ} (hd : 1 ≤ d) (hu : d ≤ 4095)
    (hy : ((max A d : ℕ) : ℝ) ≤ y) (b : Bool) (s : ℤ × ℤ) :
    line (update A d b s) y ≤ line s y + term A d b y := by
  let w := Check.coeff b d
  let j := max A d
  have hj : 1 ≤ j := hd.trans (le_max_right _ _)
  have hm := L_mono (by exact_mod_cast hj : (0 : ℝ) < j) hy
  have hw : (w : ℝ) ≤ Check.realCoeff b d := coeff_le b hd hu
  have hn : (w : ℝ) * (L y - ↑(if w < 0 then (logLo j : ℤ) else logHi j)) ≤
      term A d b y := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hm))
    by_cases hz : w < 0
    · rw [ite_eq_left hz, Int.cast_natCast]
      exact mul_le_mul_of_nonpos_left (sub_le_sub_left (log_bounds hj).1 _)
        (by exact_mod_cast hz.le)
    · rw [ite_eq_right hz, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (log_bounds hj).2 _)
        (by exact_mod_cast not_lt.mp hz)
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl hn)
  dsimp only [line, update, w, j]
  rw [Int.cast_add, Int.cast_add, Int.cast_mul]
  ring

theorem loss_le {lo hi : ℕ} {y : ℝ} (h1 : 1 ≤ lo) (hl : (lo : ℝ) ≤ y)
    (hu : y ≤ hi) (s : ℤ × ℤ) : -(loss lo hi s : ℝ) ≤ line s y := by
  have h0 : (0 : ℝ) < lo := by exact_mod_cast h1
  have hhi : 1 ≤ hi := h1.trans (Nat.cast_le.mp (hl.trans hu))
  have hlo := (log_bounds h1).1.trans (L_mono h0 hl)
  have htop := (L_mono (h0.trans_le hl) hu).trans (log_bounds hhi).2
  have ht : s.2 - s.1 * (if s.1 < 0 then (logHi hi : ℤ) else logLo lo) ≤
      (loss lo hi s : ℤ) := Int.self_le_toNat _
  rw [line, le_sub_iff_add_le]
  by_cases hz : s.1 < 0
  · rw [ite_eq_left hz] at ht
    refine le_trans ?_ (mul_le_mul_of_nonpos_left htop (by exact_mod_cast hz.le : (s.1 : ℝ) ≤ 0))
    have hh : (s.2 : ℝ) - (s.1 : ℝ) * logHi hi ≤ loss lo hi s := by exact_mod_cast ht
    linarith only [hh]
  · rw [ite_eq_right hz] at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo
      (by exact_mod_cast (not_lt.mp hz) : (0 : ℝ) ≤ s.1))
    have hh : (s.2 : ℝ) - (s.1 : ℝ) * logLo lo ≤ loss lo hi s := by exact_mod_cast ht
    linarith only [hh]

theorem line_le {A U r : ℕ} {y : ℝ} (b : Bool) (hr : 1 ≤ r) (ha : (A : ℝ) ≤ y)
    (hy : y ≤ U) (hu : U ≤ 4095) (n : ℕ) (hn : ((r*n : ℕ) : ℝ) ≤ y) :
    line (sweep A U r b n).1 y ≤ ∑ k ∈ Icc 1 n, term A (r*k) b y := by
  induction n with
  | zero => simp [sweep, line]
  | succ k ih =>
    have hd : 1 ≤ r*(k+1) := Nat.mul_pos hr (Nat.succ_pos k)
    have hmax : ((max A (r*(k+1)) : ℕ) : ℝ) ≤ y := by rw [Nat.cast_max]; exact max_le ha hn
    have hdu : r*(k+1) ≤ 4095 := (Nat.cast_le.mp (hn.trans hy)).trans hu
    have hk : ((r*k : ℕ) : ℝ) ≤ y :=
      (Nat.cast_le.mpr (Nat.mul_le_mul_left r (Nat.le_succ k))).trans hn
    rw [sum_Icc_succ_top (by omega)]
    exact (update_le hd hdu hmax b (sweep A U r b k).1).trans (add_le_add (ih hk) le_rfl)

theorem signed_lower {A U r : ℕ} {y : ℝ} (b : Bool) (hr : 1 ≤ r) (ha : (A : ℝ) ≤ y)
    (hy : y ≤ U) (hu : U ≤ 4095) :
    -(peak A U r : ℝ) ≤ 1000000000000000 * Check.signR b * columnDiff y A r := by
  let n := ⌊y/r⌋₊
  have h0 := (Nat.cast_nonneg A).trans ha
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hn : ((r*n : ℕ) : ℝ) ≤ y := by
    rw [Nat.cast_mul, mul_comm]
    exact (le_div_iff₀ hr').mp (Nat.floor_le (div_nonneg h0 hr'.le))
  have hnr : y ≤ ((r*n+r : ℕ) : ℝ) := by
    have h := (div_lt_iff₀ hr').mp (Nat.lt_floor_add_one (y/r))
    rw [Nat.cast_add, Nat.cast_mul]
    rw [add_mul, one_mul, mul_comm] at h
    exact h.le
  have hnU : n ≤ U/r := (Nat.le_div_iff_mul_le hr).mpr (by
    rw [Nat.mul_comm]
    exact Nat.cast_le.mp (hn.trans hy))
  have hp : (sweep A U r b n).2 ≤ peak A U r := by
    refine (sweep_mono A U r b hnU).trans ?_
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hl : -(peak A U r : ℝ) ≤ line (sweep A U r b n).1 y := by
    by_cases hn0 : n = 0
    · rw [hn0]
      change -(peak A U r : ℝ) ≤ line (0,0) y
      simp [line]
    obtain ⟨k, hk⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
    have hlo : 1 ≤ max A (r*n) :=
      (show 1 ≤ r*n from Nat.mul_pos hr (Nat.pos_of_ne_zero hn0)).trans (le_max_right _ _)
    have hly : ((max A (r*n) : ℕ) : ℝ) ≤ y := by rw [Nat.cast_max]; exact max_le ha hn
    have huy : y ≤ ((min U (r*n+r) : ℕ) : ℝ) := by rw [Nat.cast_min]; exact le_min hy hnr
    refine le_trans ?_ (loss_le hlo hly huy (sweep A U r b n).1)
    apply neg_le_neg
    apply Nat.cast_le.mpr
    refine le_trans ?_ hp
    rw [hk]
    exact le_max_right _ _
  refine (hl.trans (line_le b hr ha hy hu n hn)).trans_eq ?_
  rw [columnDiff_eq (Nat.cast_nonneg A) y hr, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [term, Check.realCoeff, Nat.cast_max, L]
  ring

theorem abs_le_peak {A U r : ℕ} {y : ℝ} (hr : 1 ≤ r) (ha : (A : ℝ) ≤ y)
    (hy : y ≤ U) (hu : U ≤ 4095) :
    |1000000000000000 * columnDiff y A r| ≤ peak A U r := by
  have hl := signed_lower false hr ha hy hu
  have hh := signed_lower true hr ha hy hu
  norm_num [Check.signR] at hl hh
  rw [abs_le]
  constructor <;> linarith only [hl, hh]

theorem cost_bound {A U : ℕ} {y : ℝ} (ha : (A : ℝ) ≤ y)
    (hy : y ≤ U) (hu : U ≤ 4095) {r : ℕ} (hr : r ∈ Icc 1 ⌊y⌋₊) :
    1000000000000000000000000000000 * (diagWeight r * columnDiff y A r ^ 2) ≤
      cost A U r := by
  obtain ⟨hr1, hry⟩ := mem_Icc.mp hr
  have hrU : r ≤ U := (Nat.cast_le.mp (((Nat.le_floor_iff
    ((Nat.cast_nonneg A).trans ha)).mp hry).trans hy))
  by_cases ho : Odd r
  · by_cases hs : Squarefree r
    · have he := factor_eq 11 r hs (by omega) (by omega)
      have hc : cost A U r = factor 11 r * peak A U r ^ 2 := by
        rw [cost, ite_eq_left (Nat.odd_iff.mp ho)]
        by_cases hz : factor 11 r = 0 <;> simp [hz]
      rw [hc, Nat.cast_mul, Nat.cast_pow, ← he]
      have h := pow_le_pow_left₀ (abs_nonneg _) (abs_le_peak hr1 ha hy hu) 2
      rw [sq_abs] at h
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
      ring
    · rw [columnDiff_zero y A hs]
      simp
  · rw [columnDiff_even y A ho]
    simp

theorem total_bound {A U : ℕ} {y : ℝ} (ha : (A : ℝ) ≤ y)
    (hy : y ≤ U) (hu : U ≤ 4095) :
    15 * 1000000000000000000000000000000 * Vdiff y A ≤
      4 * (blockSum (cost A U) 1 U : ℝ) := by
  have sub : Icc 1 ⌊y⌋₊ ⊆ Ico 1 (1+U) := by
    intro r hr
    obtain ⟨h1, h2⟩ := mem_Icc.mp hr
    have hU : r ≤ U := Nat.cast_le.mp (((Nat.le_floor_iff
      ((Nat.cast_nonneg A).trans ha)).mp h2).trans hy)
    rw [mem_Ico]
    omega
  have h := sum_le_sum (s := Icc 1 ⌊y⌋₊) fun _ hr => cost_bound ha hy hu hr
  have hb := h.trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.cast_nonneg _))
  rw [← mul_sum] at hb
  rw [Vdiff_eq, blockSum_eq, Nat.cast_sum]
  linarith only [hb]

end
end DiffCheck

/-- A single integer certificate covers all real cutoffs between A and U. -/
theorem Vdiff_cert {A U m : ℕ} {y : ℝ} (ha : (A : ℝ) ≤ y) (hy : y ≤ U)
    (hu : U ≤ 4095)
    (hc : 4 * blockSum (DiffCheck.cost A U) 1 U ≤ 15 * 10^24 * m) :
    Vdiff y A ≤ (m : ℝ)/1000000 := by
  have h : 4 * (blockSum (DiffCheck.cost A U) 1 U : ℝ) ≤ 15 * 10^24 * (m : ℝ) := by
    exact_mod_cast hc
  linarith only [DiffCheck.total_bound ha hy hu, h]

end CentralRamp.Wheel30

end
