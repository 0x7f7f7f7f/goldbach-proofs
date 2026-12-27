import Conjectures.GaussianBeal.FiveSevenPrime.SeptN

noncomputable section

namespace SeptSharp
open SeventeenThreeHighMaster

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical

open SeptN

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def rB : ℝ := 0.028146
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def rC (n : ℕ) : ℝ := if 13 ≤ n then 0.07479 else if 11 ≤ n then 0.0743 else 0.0702
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def d2 (n : ℕ) : ℝ := if 13 ≤ n then 59/220 else if 11 ≤ n then 17/50 else 0.367

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma d2_lb (n : ℕ) : (59:ℝ)/220 ≤ d2 n := by unfold d2; split_ifs <;> norm_num

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def dTargetG (b c : GaussianInt) (m n : ℕ) (p : Nat.Primes) : ℝ :=
  rC n * ((gN (c ^ n)).factorization p.val : ℝ) +
  rB * ((gN (b ^ m)).factorization p.val : ℝ) -
    (if p.val = 2 then d2 n else 0) -
    (if p.val = 3 then 19 / 110 else 0)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma sum_dTargetG (b c : GaussianInt) (m n : ℕ) :
    HasPrimeSum (dTargetG b c m n)
      (rC n * log (gN (c ^ n) : ℝ) + rB * log (gN (b ^ m) : ℝ) -
        (d2 n) * log 2 - (19 / 110) * log 3) := by
  have h := ((((HasPrimeSum.factorization (gN (c ^ n))).const_mul (rC n)).add
    ((HasPrimeSum.factorization (gN (b ^ m))).const_mul rB)).sub
    (HasPrimeSum.two.const_mul (d2 n))).sub
    (HasPrimeSum.three.const_mul (19 / 110))
  refine h.congr fun p => ?_
  simp [dTargetG, mul_ite]

section
open OAI.NumberTheory.Beal.Cyclic.Shape
variable {p : ℕ} [Fact p.Prime] {w u : PadicAlgCl p} {b : Bool} {m : ℝ}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma chart_three_two (hw : hex.Root w) (hp : p = 3)
    (hz : JBound (u^3 - ε b) m (m-1)) (hm : 2 ≤ m) :
    Chart w u (hex.weightLog b) (OrderTriple.contact3 b m)
      (OrderTriple.contact3 b m-1) (OrderTriple.extra b) := by
  have h := chart_active hw hz (c:=OrderTriple.contact3 b m)
    (by norm_num [vd,wild,n,hp]; linarith)
    (by cases b <;> norm_num [depth,vf,vd,wild,n,hp,OrderTriple.contact3,OrderTriple.extra] <;> ring)
  have hv : hex.vf p b = OrderTriple.extra b := by
    cases b <;> norm_num [vf,vd,wild,n,hp,OrderTriple.extra]
  rwa [hv] at h
end

open OrderTriple.Column in

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma baseL4 : 11/9*0.196 ≤ income (fee false) (1/2) 2 1 := by
  rw [income,cut_eval (z:=10/7),cut_eval (z:=2),cut_eval (z:=18/5),cut_eval (z:=4)]
      <;> norm_num [log_midPN,log_endPN]
  have h4 : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
  linarith only [fee_long,h4,lxPN7.1,lxPN7.2,
    log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9,log_five_gt_d9,log_five_lt_d9]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma bid_long4 {p : Nat.Primes} {c : ℝ} (hc : 2 ≤ c) :
    Neighbours.Bid p (Shape.hex.weightLog false) c (c - 1)
      (0.196 + (c - 2) * 0.141736) := by
  have h := Neighbours.bid_increment (p := p) (by norm_num) (by norm_num)
    baseL4 Neighbours.baseL2 (c - 2) (by linarith)
  simpa only [show 2 + (c - 2) = c by ring,show 1 + (c - 2) = c - 1 by ring] using h

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma bid_short3 {p : Nat.Primes} {c : ℝ} (hc : 3/2 ≤ c) :
    Neighbours.Bid p (Shape.hex.weightLog true) c (c - 1)
      (0.249024 + (c - 3/2) * 0.310092) := by
  have h := Neighbours.bid_increment (p := p) (by norm_num) (by norm_num)
    Neighbours.baseS3 Neighbours.baseS2 (c - 3/2) (by linarith)
  simpa only [show (3:ℝ)/2 + (c - 3/2) = c by ring,
    show (1:ℝ)/2 + (c - 3/2) = c - 1 by ring] using h

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma bid_short5 {p : Nat.Primes} {c : ℝ} (hc : 5/2 ≤ c) :
    Neighbours.Bid p (Shape.hex.weightLog true) c (c - 1)
      (0.628922 + (c - 5/2) * 0.310092) := by
  have h := Neighbours.bid_increment (p := p) (by norm_num) (by norm_num)
    Neighbours.baseS5 Neighbours.baseS2 (c - 5/2) (by linarith)
  simpa only [show (5:ℝ)/2 + (c - 5/2) = c by ring,
    show (3:ℝ)/2 + (c - 5/2) = c - 1 by ring] using h

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma localPN_D_unit {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    (hx : JExact (x ^ 2) 0 0) (hy : JExact (y ^ 2) 0 0) (ht : VExact p.val (x ^ 2 - y ^ 2) 0) :
    LocalPN p w (x + y) (x - y) (if p.val = 3 then -19 / 110 else 0) := by
  have h1 := OrderTriple.square_unit hx hp2
  have h2 := OrderTriple.square_unit hy hp2
  obtain ⟨ha, hb⟩ := OrderTriple.unit_add_sub h1 h2 ht
  apply localPN_zeros ha.val hb.val
  intro z hz
  have hzu : JExact (z ^ 3) 0 0 := by rw [hz]; simpa using ha.div hb
  by_cases hp3 : p.val = 3
  · simp only [hp3, ↓reduceIte]
    have h1z : VExact p.val (z ^ 3 - 1) 0 := by
      rw [hz, show (x + y) / (x - y) - 1 = 2 * y / (x - y) by field_simp [hb.val.ne]; ring]
      simpa using ((OrderTriple.two_unit hp2).mul h2.val).div hb.val
    exact net_three_unit_pn hw hp3 hzu h1z
  · simp only [hp3, ↓reduceIte]
    exact net_unit_pn hw hp3 hzu

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma localPN_D_away_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {m : ℕ} (hm : 3 ≤ m) (hy : JExact (y ^ 2) 0 0)
    (ht : JExact (x ^ 2 - y ^ 2) m ((m : ℝ) - 1)) :
    LocalPN p w (x + y) (x - y) (if p.val = 3 then -19 / 110 else 0) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h2u : VExact p.val (2 : PadicAlgCl p.val) 0 := OrderTriple.two_unit hp2
  have hfar : ∀ {a b : ℝ}, JExact (x + y) a (a - 1) → JExact (x - y) b (b - 1) →
      min a b = 0 → 3 ≤ |a - b| →
      LocalPN p w (x + y) (x - y) (if p.val = 3 then -19 / 110 else 0) := by
    intro a b ha hb hmin hab
    refine localPN_given ha.val hb.val (r := if p.val = 3 then -19 / 110 else 0) ?_ (by simp [hmin])
    intro z hz
    have hzu : JExact (z ^ 3) (a - b) (a - b - 1) := by rw [hz]; exact ha.div_loss hb
    by_cases hp3 : p.val = 3
    · simp only [hp3, ↓reduceIte]
      have h := net_off_pn (p := p) (m := a - b) (D := 1) (d := -1 / 2) hw hzu
        (fun _ h0 => by rw [h0, abs_zero] at hab; linarith)
        (by simp [Shape.vd, Shape.wild, Shape.n, hp3]; norm_num)
        (by simp [Shape.vd, Shape.wild, Shape.n, hp3]; linarith)
      simpa [show (19 : ℝ) / 55 * (-1 / 2) = -19 / 110 by norm_num] using h
    · simp only [hp3, ↓reduceIte]
      have h := net_off_pn (p := p) (m := a - b) (D := 1) (d := 0) hw hzu
        (fun h => (hp3 h).elim)
        (by simp [Shape.vd, Shape.wild, Shape.n, hp3])
        (by simp [Shape.vd, Shape.wild, Shape.n, hp3]; linarith)
      simpa using h
  rcases ht.peel_sq (OrderTriple.root_square hy) h2u (by linarith) (by linarith) with ⟨hb, ha⟩ | ⟨ha, hb⟩
  · exact hfar (by simpa using ha) (by simpa using hb) (min_eq_left (by linarith))
      (le_trans (by linarith) (neg_le_abs _))
  · exact hfar (by simpa using ha) (by simpa using hb) (min_eq_right (by linarith))
      (le_trans (by linarith) (le_abs_self _))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma base_short_quarter :
    11/9 * 0.124512 ≤ Neighbours.income (Shape.hex.weightLog true) (3933/20000) (5/4) (1/4) := by
  let s := Shape.hex.weightLog true
  have hz : Neighbours.income s 0 (1/2) 0 = 0 := by
    unfold Neighbours.income
    rw [OrderTriple.cut_zero (by norm_num) (by norm_num),
        OrderTriple.cut_zero (by norm_num) (by norm_num),
        OrderTriple.cut_zero (by norm_num) (by norm_num),
        OrderTriple.cut_zero (by norm_num) (by norm_num)]
    norm_num
  have h := Neighbours.income_add s ((1/2)*(3933/10000)) ((1/2)*(3/2)) ((1/2)*(1/2))
    0 (1/2) 0
  rw [Neighbours.income_scale _ _ _ _ _ (by norm_num), hz, add_zero,
      show 1/2 * (3933/10000 : ℝ) + 0 = 3933/20000 by norm_num,
      show 1/2 * (3/2 : ℝ) + 1/2 = 5/4 by norm_num,
      show 1/2 * (1/2 : ℝ) + 0 = 1/4 by norm_num] at h
  have h0 : 11/9 * 0.249024 ≤ Neighbours.income s (3933/10000) (3/2) (1/2) := Neighbours.baseS3
  change 11/9 * 0.124512 ≤ Neighbours.income s (3933/20000) (5/4) (1/4)
  linarith only [h0,h]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma bid_short_quarter {p : Nat.Primes} {c : ℝ} (hc : 5/4 ≤ c) :
    Neighbours.Bid p (Shape.hex.weightLog true) c (c-1) (0.124512 + (c-5/4)*0.310092) := by
  have h := Neighbours.bid_increment (p:=p) (by norm_num) (by norm_num)
    base_short_quarter Neighbours.baseS2 (c - 5/4) (by linarith)
  simpa only [show 5/4 + (c - 5/4) = c by ring,
    show 1/4 + (c - 5/4) = c - 1 by ring] using h

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma bid_short_seven {p : Nat.Primes} {c : ℝ} (hc : 7/2 ≤ c) :
    Neighbours.Bid p (Shape.hex.weightLog true) c (c-1) (0.983047 + (c-7/2)*0.310092) := by
  have h := Neighbours.bid_increment (p:=p) (by norm_num) (by norm_num)
    Neighbours.baseS7 Neighbours.baseS2 (c - 7/2) (by linarith)
  simpa only [show 7/2 + (c - 7/2) = c by ring,
    show 5/2 + (c - 7/2) = c - 1 by ring] using h

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma localPN_D_short_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {n : ℕ} (hn : 7 ≤ n) {m : ℕ} (hmn : n ≤ m) (hx : JExact (x ^ 2) 0 0)
    (hy : JExact (y ^ 2) m ((m : ℝ) - 1)) :
    LocalPN p w (x + y) (x - y) (2 * rC n * m - (if p.val = 3 then 19 / 110 else 0)) := by
  have hm : 7 ≤ m := hn.trans hmn
  have he13 : 13 ≤ n → (13:ℝ) ≤ m := fun h => by exact_mod_cast h.trans hmn
  have he11 : 11 ≤ n → (11:ℝ) ≤ m := fun h => by exact_mod_cast h.trans hmn
  have hmR : (7 : ℝ) ≤ m := by exact_mod_cast hm
  have hvx : VExact p.val x 0 := by simpa using hx.val.of_pow (by decide)
  have hvy : VExact p.val y ((m : ℝ) / 2) := by simpa using hy.val.of_pow (by decide)
  have ha : VExact p.val (x + y) 0 := hvx.add_of_lt hvy.bound (by linarith)
  have hb : VExact p.val (x - y) 0 := hvx.sub_of_lt hvy.bound (by linarith)
  have hr2 : JExact ((y / x) ^ 2) m ((m : ℝ) - 1) := by
    rw [div_pow]; simpa only [sub_zero] using hy.div_loss (hx.mono (by norm_num))
  have hr : JExact (y / x) ((m : ℝ) / 2) ((m : ℝ) / 2 - 1) := by
    simpa using hr2.of_pow (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 0 by
      simpa using OrderTriple.two_unit (p := p.val) hp2)
  have h2r : JBound (2 * (y / x) / (1 - y / x)) ((m : ℝ) / 2) ((m : ℝ) / 2 - 1) := by
    have h2J : JExact (2 : PadicAlgCl p.val) 0 0 := (JBound.natCast 2).exact (OrderTriple.two_unit hp2)
    have hnum : JExact (2 * (y / x)) ((m : ℝ) / 2) ((m : ℝ) / 2 - 1) := by
      simpa using (h2J.mono (by norm_num)).mul_loss hr
    have hden : JExact (1 - y / x) 0 (0 - 1) :=
      (JExact.one.sub_of_lt hr.bound (by linarith)).mono (le_min (by norm_num) (by linarith))
    simpa only [sub_zero] using hnum.bound.div_loss hden
  apply localPN_zeros ha hb
  intro z hz
  have hzb : JBound (z ^ 3 - 1) ((m : ℝ) / 2) ((m : ℝ) / 2 - 1) := by
    rw [hz, show (x + y) / (x - y) - 1 = 2 * (y / x) / (1 - y / x) by
      have h1ne : 1 - y / x ≠ 0 := (VExact.one.sub_of_lt hr.val.bound (by linarith)).ne
      field_simp [hb.ne, hvx.ne, h1ne]; ring]
    exact h2r
  by_cases hp3 : p.val = 3
  · have hch := Neighbours.chart_three hw hp3 (b := true) hzb (by linarith)
    rw [show OrderTriple.contact3 true ((m : ℝ) / 2) = (m : ℝ) / 2 - 3 / 2 by
          norm_num [OrderTriple.contact3, OrderTriple.extra]; ring,
        show OrderTriple.extra true = 1 / 2 by rfl] at hch
    have hbid := bid_short_quarter (p := p) (c := (m : ℝ) / 2 - 3 / 2) (by linarith)
    refine hch.net (by linarith) (by linarith) hbid ?_
    simp only [hp3, ↓reduceIte]
    unfold rC
    split_ifs with hi hj
    · linarith [he13 hi]
    · linarith [he11 hj]
    · linarith
  · have hch := Neighbours.chart_ordinary hw hp3 (b := true) hzb (by linarith)
    by_cases hh : 11 ≤ n
    · have he : (11:ℝ) ≤ m := by exact_mod_cast hh.trans hmn
      have hbid := bid_short_rate (p:=p) (c:=(m:ℝ)/2) (by linarith)
      refine hch.net (by linarith) (by linarith) hbid ?_
      simp only [hp3, ↓reduceIte]
      unfold rC
      split_ifs with hi
      · linarith [he13 hi]
      · linarith
    · have hbid := bid_short_seven (p:=p) (c:=(m:ℝ)/2) (by linarith)
      refine hch.net (by linarith) (by linarith) hbid ?_
      simp only [hp3, ↓reduceIte, rC,hh,show ¬13≤n by omega]
      linarith
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma localPN_D_long_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {k : ℕ} (hk : 7 ≤ k) (hx : JExact (x ^ 2) (k : ℕ) (((k : ℕ) : ℝ) - 1))
    (hy : JExact (y ^ 2) 0 0) :
    LocalPN p w (x + y) (x - y)
      (2 * rB * (k : ℕ) - (if p.val = 3 then 19 / 110 else 0)) := by
  have hkR : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have hvx : VExact p.val x ((k : ℝ) / 2) := by
    simpa using hx.val.of_pow (by decide)
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  have ha : VExact p.val (x + y) 0 := by rw [add_comm]; exact hvy.add_of_lt hvx.bound (by linarith)
  have hb : VExact p.val (x - y) 0 := by
    rw [show x - y = -(y - x) by ring]; exact (hvy.sub_of_lt hvx.bound (by linarith)).neg
  have hr2 : JExact ((x / y) ^ 2) ((k : ℝ)) ((k : ℝ) - 1) := by
    rw [div_pow]
    simpa only [sub_zero] using hx.div_loss (hy.mono (by norm_num))
  have hr : JExact (x / y) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1) := by
    simpa using hr2.of_pow (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 0 by
      simpa using OrderTriple.two_unit (p := p.val) hp2)
  have h2r : JBound (2 * (x / y) / (x / y - 1)) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1) := by
    have h2J : JExact (2 : PadicAlgCl p.val) 0 0 := (JBound.natCast 2).exact (OrderTriple.two_unit hp2)
    have hnum : JExact (2 * (x / y)) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1) := by
      simpa using (h2J.mono (by norm_num)).mul_loss hr
    have hden : JExact (x / y - 1) 0 (0 - 1) := by
      rw [show x / y - 1 = -(1 - x / y) by ring]
      exact ((JExact.one.sub_of_lt hr.bound (by linarith)).mono
        (le_min (by norm_num) (by linarith))).neg
    simpa only [sub_zero] using hnum.bound.div_loss hden
  apply localPN_zeros ha hb
  intro z hz
  have hzb : JBound (z ^ 3 - Shape.ε false) ((k : ℝ) / 2) ((k : ℝ) / 2 - 1) := by
    simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte]
    rw [hz, sub_neg_eq_add,
        show (x + y) / (x - y) + 1 = 2 * (x / y) / (x / y - 1) by
          field_simp [hb.ne, hvy.ne]; ring]
    exact h2r
  by_cases hp3 : p.val = 3
  · have hk1 : k ≠ 1 := by omega
    · simp only [hp3, ↓reduceIte]
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      have hch := Neighbours.chart_three hw hp3 (b := false) hzb (by linarith)
      rw [show OrderTriple.contact3 false ((k : ℝ) / 2) = (k : ℝ) / 2 - 1 / 2 by
            simp [OrderTriple.contact3, OrderTriple.extra],
          show OrderTriple.extra false = 0 by rfl] at hch
      have hbid := bid_long_rate (p := p) (c := (k : ℝ) / 2 - 1 / 2) (by linarith)
      exact hch.net (by linarith) (by linarith) hbid (by unfold rB; linarith)
  · simp only [hp3, ↓reduceIte]
    have hch := Neighbours.chart_ordinary hw hp3 (b := false) hzb (by linarith)
    have hbid := bid_long_rate (p := p) (c := (k : ℝ) / 2) (by linarith)
    exact hch.net (by linarith) (by linarith) hbid (by unfold rB; linarith)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma localPN_D_two_b {p : Nat.Primes} (hp : p.val = 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {j k : ℕ} (hk : 7 ≤ k)
    (hx : JExact (x ^ 2) ((k : ℕ) / 2 : ℝ) ((k : ℕ) / 2 - (if Even j then (1 : ℝ) else 3 / 2)))
    (hy : JExact (y ^ 2) 0 0) :
    LocalPN p w (x + y) (x - y) (rB * (k : ℕ) - 59 / 220) := by
  have hkR : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have hvx : VExact p.val x ((k : ℝ) / 4) := by
    have h := hx.val.of_pow (by decide : 2 ≠ 0)
    rw [Nat.cast_ofNat, div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h
    exact h
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  have ha : VExact p.val (x + y) 0 := by rw [add_comm]; exact hvy.add_of_lt hvx.bound (by linarith)
  have hb : VExact p.val (x - y) 0 := by
    rw [show x - y = -(y - x) by ring]; exact (hvy.sub_of_lt hvx.bound (by linarith)).neg
  let D : ℝ := if Even j then 1 else 3 / 2
  have hr2 : JExact ((x / y) ^ 2) ((k : ℝ) / 2) ((k : ℝ) / 2 - D) := by
    rw [div_pow]
    have hD0 : (0 : ℝ) - D ≤ 0 := by dsimp [D]; split <;> norm_num
    have h := (show JExact (x ^ 2) ((k : ℝ) / 2) ((k : ℝ) / 2 - D) from hx).div_loss (hy.mono hD0)
    rwa [sub_zero] at h
  have hr : JExact (x / y) ((k : ℝ) / 4) ((k : ℝ) / 4 - D - 1) := by
    have h := hr2.of_pow (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 1 by simpa using h2val)
    rw [Nat.cast_ofNat, div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h
    exact h
  have h2J : JExact (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).exact h2val
  have h2r : JExact (2 * (x / y)) ((k : ℝ) / 4 + 1) ((k : ℝ) / 4 - D) := by
    have h := h2J.mul hr
    have h1 : (1 : ℝ) + (k : ℝ) / 4 = (k : ℝ) / 4 + 1 := by ring
    rw [h1] at h
    exact h.mono (le_min (by linarith) (by dsimp [D]; split <;> linarith))
  have hrm1 : JExact (x / y - 1) 0 (min 0 ((k : ℝ) / 4 - D - 1)) := by
    rw [show x / y - 1 = -(1 - x / y) by ring]
    exact (JExact.one.sub_of_lt hr.bound (by linarith)).neg
  have hfrac : JExact (2 * (x / y) / (x / y - 1)) ((k : ℝ) / 4 + 1) ((k : ℝ) / 4 - D) := by
    have h := h2r.div hrm1
    simp only [sub_zero, neg_zero, zero_add] at h
    have hmin : -D - 1 ≤ min (0 : ℝ) ((k : ℝ) / 4 - D - 1) :=
      le_min (by dsimp [D]; split <;> linarith) (by linarith)
    exact h.mono (le_min (by linarith) le_rfl)
  apply localPN_zeros ha hb
  intro z hz
  have hzeq : z ^ 3 + 1 = 2 * (x / y) / (x / y - 1) := by
    rw [hz]; field_simp [hb.ne, hvy.ne]; ring
  by_cases low : k ≤ 9
  · have lo : (k:ℝ) ≤ 9 := by exact_mod_cast low
    have hzu : JExact (z ^ 3) 0 0 := by
      have h1 := JExact.one.neg.add_of_lt hfrac.bound (by linarith)
      rw [show -1 + 2 * (x / y) / (x / y - 1) = z ^ 3 by linear_combination -hzeq] at h1
      exact h1.mono (le_min (by norm_num) (by dsimp [D]; split <;> linarith))
    obtain ⟨s,c,d,r,a,hc,h1,h2,h3,h4⟩ := net_two_unit_pn hw hp hzu le_rfl
    exact ⟨s,c,d,r,a,hc,h1,h2,h3,le_trans (by unfold rB; linarith) h4⟩
  · have hk2 : (10 : ℝ) ≤ k := by exact_mod_cast (show 10 ≤ k by omega)
    let meff : ℝ := (k : ℝ) / 4 - (D - 1)
    have hmeff_ge : 2 ≤ meff := by dsimp [meff, D]; split <;> linarith
    have hzb : JBound (z ^ 3 - Shape.ε false) meff (meff - 1) := by
      simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte]
      rw [sub_neg_eq_add, hzeq]
      exact hfrac.bound.mono (by dsimp [meff, D]; split <;> linarith) (by dsimp [meff]; linarith)
    have hch := Neighbours.chart_ordinary hw (by omega) (b := false) hzb (by linarith)
    have hbid := bid_long4 (p := p) (c := meff) hmeff_ge
    refine hch.net (by linarith) (by linarith) hbid ?_
    unfold rB; dsimp [meff, D]; split_ifs <;> linarith

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma longFive {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {k : ℕ} (hk : 1 ≤ k) (hx : JExact (x ^ 2) (5 * k : ℕ) (((5 * k : ℕ) : ℝ) - 1))
    (hy : JExact (y ^ 2) 0 0) :
    LocalPN p w (x + y) (x - y)
      (2 * rB * (5 * k : ℕ) - (if p.val = 3 ∧ k = 1 then 19 / 110 else 0)) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h5k : ((5 * k : ℕ) : ℝ) = 5 * k := by push_cast; ring
  have hvx : VExact p.val x ((5 * k : ℝ) / 2) := by
    rw [h5k] at hx; simpa using hx.val.of_pow (by decide)
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  have ha : VExact p.val (x + y) 0 := by rw [add_comm]; exact hvy.add_of_lt hvx.bound (by linarith)
  have hb : VExact p.val (x - y) 0 := by
    rw [show x - y = -(y - x) by ring]; exact (hvy.sub_of_lt hvx.bound (by linarith)).neg
  have hr2 : JExact ((x / y) ^ 2) (5 * (k : ℝ)) (5 * (k : ℝ) - 1) := by
    rw [h5k] at hx; rw [div_pow]
    simpa only [sub_zero] using hx.div_loss (hy.mono (by norm_num))
  have hr : JExact (x / y) (5 * (k : ℝ) / 2) (5 * (k : ℝ) / 2 - 1) := by
    simpa using hr2.of_pow (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 0 by
      simpa using OrderTriple.two_unit (p := p.val) hp2)
  have h2r : JBound (2 * (x / y) / (x / y - 1)) (5 * (k : ℝ) / 2) (5 * (k : ℝ) / 2 - 1) := by
    have h2J : JExact (2 : PadicAlgCl p.val) 0 0 := (JBound.natCast 2).exact (OrderTriple.two_unit hp2)
    have hnum : JExact (2 * (x / y)) (5 * (k : ℝ) / 2) (5 * (k : ℝ) / 2 - 1) := by
      simpa using (h2J.mono (by norm_num)).mul_loss hr
    have hden : JExact (x / y - 1) 0 (0 - 1) := by
      rw [show x / y - 1 = -(1 - x / y) by ring]
      exact ((JExact.one.sub_of_lt hr.bound (by linarith)).mono
        (le_min (by norm_num) (by linarith))).neg
    simpa only [sub_zero] using hnum.bound.div_loss hden
  apply localPN_zeros ha hb
  intro z hz
  have hzb : JBound (z ^ 3 - Shape.ε false) (5 * (k : ℝ) / 2) (5 * (k : ℝ) / 2 - 1) := by
    simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte]
    rw [hz, sub_neg_eq_add,
        show (x + y) / (x - y) + 1 = 2 * (x / y) / (x / y - 1) by
          field_simp [hb.ne, hvy.ne]; ring]
    exact h2r
  by_cases hp3 : p.val = 3
  · by_cases hk1 : k = 1
    · subst hk1
      simp only [hp3, and_self, ↓reduceIte]
      have hch := chart_three_two hw hp3 (b := false) hzb (by norm_num)
      rw [show OrderTriple.contact3 false (5 * ((1:ℕ) : ℝ) / 2) = 2 by
            norm_num [OrderTriple.contact3, OrderTriple.extra],
          show OrderTriple.extra false = 0 by rfl] at hch
      exact hch.net (by norm_num) (by norm_num)
        (bid_long4 (p:=p) (c:=2) le_rfl) (by unfold rB; norm_num)
    · simp only [hk1, and_false, ↓reduceIte]
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      have hch := Neighbours.chart_three hw hp3 (b := false) hzb (by linarith)
      rw [show OrderTriple.contact3 false (5 * (k : ℝ) / 2) = 5 * (k : ℝ) / 2 - 1 / 2 by
            simp [OrderTriple.contact3, OrderTriple.extra],
          show OrderTriple.extra false = 0 by rfl] at hch
      have hbid := bid_long9_rate (p := p) (c := 5 * (k : ℝ) / 2 - 1 / 2) (by linarith)
      exact hch.net (by linarith) (by linarith) hbid (by rw [h5k]; unfold rB; linarith)
  · simp only [hp3, false_and, ↓reduceIte]
    have hch := Neighbours.chart_ordinary hw hp3 (b := false) hzb (by linarith)
    have hbid := bid_long_rate (p := p) (c := 5 * (k : ℝ) / 2) (by linarith)
    exact hch.net (by linarith) (by linarith) hbid (by rw [h5k]; unfold rB; linarith)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma twoFive {p : Nat.Primes} (hp : p.val = 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {k : ℕ} (hk : 1 ≤ k)
    (hx : JExact (x ^ 2) ((5 * k : ℕ) / 2 : ℝ) ((5 * k : ℕ) / 2 - (if Even k then (1 : ℝ) else 3 / 2)))
    (hy : JExact (y ^ 2) 0 0) :
    LocalPN p w (x + y) (x - y) (rB * (5 * k : ℕ) - 59 / 220) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h5k : ((5 * k : ℕ) : ℝ) / 2 = 5 * (k : ℝ) / 2 := by push_cast; ring
  rw [h5k] at hx
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have hvx : VExact p.val x (5 * (k : ℝ) / 4) := by
    have h := hx.val.of_pow (by decide : 2 ≠ 0)
    rw [Nat.cast_ofNat, div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h
    exact h
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  have ha : VExact p.val (x + y) 0 := by rw [add_comm]; exact hvy.add_of_lt hvx.bound (by linarith)
  have hb : VExact p.val (x - y) 0 := by
    rw [show x - y = -(y - x) by ring]; exact (hvy.sub_of_lt hvx.bound (by linarith)).neg
  let D : ℝ := if Even k then 1 else 3 / 2
  have hr2 : JExact ((x / y) ^ 2) (5 * (k : ℝ) / 2) (5 * (k : ℝ) / 2 - D) := by
    rw [div_pow]
    have hD0 : (0 : ℝ) - D ≤ 0 := by dsimp [D]; split <;> norm_num
    have h := (show JExact (x ^ 2) (5 * (k : ℝ) / 2) (5 * (k : ℝ) / 2 - D) from hx).div_loss (hy.mono hD0)
    rwa [sub_zero] at h
  have hr : JExact (x / y) (5 * (k : ℝ) / 4) (5 * (k : ℝ) / 4 - D - 1) := by
    have h := hr2.of_pow (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 1 by simpa using h2val)
    rw [Nat.cast_ofNat, div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h
    exact h
  have h2J : JExact (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).exact h2val
  have h2r : JExact (2 * (x / y)) (5 * (k : ℝ) / 4 + 1) (5 * (k : ℝ) / 4 - D) := by
    have h := h2J.mul hr
    have h1 : (1 : ℝ) + 5 * (k : ℝ) / 4 = 5 * (k : ℝ) / 4 + 1 := by ring
    rw [h1] at h
    exact h.mono (le_min (by linarith) (by dsimp [D]; split <;> linarith))
  have hrm1 : JExact (x / y - 1) 0 (min 0 (5 * (k : ℝ) / 4 - D - 1)) := by
    rw [show x / y - 1 = -(1 - x / y) by ring]
    exact (JExact.one.sub_of_lt hr.bound (by linarith)).neg
  have hfrac : JExact (2 * (x / y) / (x / y - 1)) (5 * (k : ℝ) / 4 + 1) (5 * (k : ℝ) / 4 - D) := by
    have h := h2r.div hrm1
    simp only [sub_zero, neg_zero, zero_add] at h
    have hmin : -D - 1 ≤ min (0 : ℝ) (5 * (k : ℝ) / 4 - D - 1) :=
      le_min (by dsimp [D]; split <;> linarith) (by linarith)
    exact h.mono (le_min (by linarith) le_rfl)
  apply localPN_zeros ha hb
  intro z hz
  have hzeq : z ^ 3 + 1 = 2 * (x / y) / (x / y - 1) := by
    rw [hz]; field_simp [hb.ne, hvy.ne]; ring
  by_cases hk1 : k = 1
  · subst hk1
    have hnotE : ¬ Even (1 : ℕ) := by decide
    have hD1 : D = 3 / 2 := by simp [D, hnotE]
    rw [hD1] at hfrac
    have hzu : JExact (z ^ 3) 0 (-1 / 4) := by
      have h1 := JExact.one.neg.add_of_lt hfrac.bound (by norm_num)
      rw [show -1 + 2 * (x / y) / (x / y - 1) = z ^ 3 by linear_combination -hzeq] at h1
      exact h1.mono (by norm_num)
    have hnet := net_two_unit_pn hw hp hzu (by norm_num)
    obtain ⟨s, c, d, r, a, hc, h1, h2, h3, h4⟩ := hnet
    exact ⟨s, c, d, r, a, hc, h1, h2, h3, le_trans (by unfold rB; norm_num) h4⟩
  · have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    let meff : ℝ := 5 * (k : ℝ) / 4 - (D - 1)
    have hmeff_ge : 5 / 2 ≤ meff := by
      dsimp [meff, D]
      split_ifs with hev
      · linarith
      · have hk2_ne : k ≠ 2 := fun h => hev (h ▸ ⟨1, rfl⟩)
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
        linarith
    have hzb : JBound (z ^ 3 - Shape.ε false) meff (meff - 1) := by
      simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte]
      rw [sub_neg_eq_add, hzeq]
      exact hfrac.bound.mono (by dsimp [meff, D]; split <;> linarith) (by dsimp [meff]; linarith)
    have hch := Neighbours.chart_ordinary hw (by omega) (b := false) hzb (by linarith)
    have hbid := bid_long_rate (p := p) (c := meff) hmeff_ge
    refine hch.net (by linarith) (by linarith) hbid ?_
    have h5kN : ((5 * k : ℕ) : ℝ) = 5 * k := by push_cast; ring
    rw [h5kN]; unfold rB; dsimp [meff, D]; split_ifs <;> linarith

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma longAny {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {m k : ℕ} (hm : m = 5 ∨ 7 ≤ m) (hk : 1 ≤ k)
    (hx : JExact (x ^ 2) (m*k : ℕ) (((m*k : ℕ) : ℝ) - 1)) (hy : JExact (y ^ 2) 0 0) :
    LocalPN p w (x + y) (x - y)
      (2 * rB * (m*k : ℕ) - (if p.val = 3 then 19 / 110 else 0)) := by
  rcases hm with rfl|hl
  · refine (longFive hp2 hw hk hx hy).mono ?_
    split_ifs <;> first | linarith | grind
  · exact localPN_D_long_odd hp2 hw (k:=m*k) (by nlinarith) hx hy

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma twoAny {p : Nat.Primes} (hp : p.val = 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {m k : ℕ} (hm : m = 5 ∨ 7 ≤ m) (hk : 1 ≤ k)
    (hx : JExact (x ^ 2) ((m*k : ℕ) / 2 : ℝ) ((m*k : ℕ) / 2 - (if Even k then (1 : ℝ) else 3 / 2)))
    (hy : JExact (y ^ 2) 0 0) :
    LocalPN p w (x + y) (x - y) (rB * (m*k : ℕ) - 59 / 220) := by
  rcases hm with rfl|hl
  · exact twoFive hp hw hk hx hy
  · exact localPN_D_two_b hp hw (j:=k) (k:=m*k) (by nlinarith) hx hy

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma localPN_D_two_a {p : Nat.Primes} (hp : p.val = 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {j k : ℕ} (hk : 5 ≤ k) (hx : JExact (x ^ 2) 0 0) (hy : JExact (y ^ 2) 0 0)
    (hdiff : JExact (x ^ 2 - y ^ 2) ((k : ℕ) / 2 : ℝ)
      ((k : ℕ) / 2 - (if Even j then (1 : ℝ) else 3 / 2))) :
    LocalPN p w (x + y) (x - y) (-59 / 220) := by
  have hkR : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have hvx : VExact p.val x 0 := by simpa using hx.val.of_pow (by decide)
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  let r := x / y
  let D : ℝ := if Even j then 1 else 3 / 2
  have hr2_unit : JExact (r ^ 2) 0 0 := by rw [div_pow]; simpa using hx.div hy
  have hrm1_sq : JExact (r ^ 2 - 1) ((k : ℝ) / 2) ((k : ℝ) / 2 - D) := by
    have heq : r ^ 2 - 1 = (x ^ 2 - y ^ 2) / y ^ 2 := by
      dsimp [r]; rw [div_pow, sub_div, div_self hy.val.ne]
    rw [heq]
    have hD0 : (0 : ℝ) - D ≤ 0 := by dsimp [D]; split <;> norm_num
    have h := (show JExact (x ^ 2 - y ^ 2) ((k : ℝ) / 2) ((k : ℝ) / 2 - D) from hdiff).div_loss (hy.mono hD0)
    rwa [sub_zero] at h
  · have hD_lt : D + 1 ≤ (k:ℝ) / 2 := by dsimp [D]; split <;> linarith
    have hD1 : 1 ≤ D := by dsimp [D]; split <;> norm_num
    have hpeel : (JExact (r - 1) ((k : ℝ) / 2 - 1) ((k : ℝ) / 2 - 1 - D) ∧ JExact (r + 1) 1 0) ∨
        (JExact (r + 1) ((k : ℝ) / 2 - 1) ((k : ℝ) / 2 - 1 - D) ∧ JExact (r - 1) 1 0) := by
      have haux : ∀ t : PadicAlgCl p.val, JExact (t ^ 2 - 1) ((k : ℝ) / 2) ((k : ℝ) / 2 - D) →
          ‖t - 1‖ ≤ ‖t + 1‖ →
          JExact (t - 1) ((k : ℝ) / 2 - 1) ((k : ℝ) / 2 - 1 - D) ∧ JExact (t + 1) 1 0 := by
        intro t ht hle
        have h2le : ‖(2 : PadicAlgCl p.val)‖ ≤ ‖t + 1‖ := by
          rw [show (2 : PadicAlgCl p.val) = (t + 1) + -(t - 1) by ring]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg, max_eq_left hle])
        have hnear : VBound p.val (t - 1) ((k : ℝ) / 2 - 1) := by
          apply h2val.cancel_left; rw [add_sub_cancel]
          apply ht.val.bound.of_norm_le
          rw [show t ^ 2 - 1 = (t + 1) * (t - 1) by ring, norm_mul, norm_mul (t + 1)]
          exact mul_le_mul_of_nonneg_right h2le (norm_nonneg _)
        have htp : VExact p.val (t + 1) 1 := by
          rw [show t + 1 = 2 + (t - 1) by ring]; exact h2val.add_of_lt hnear (by linarith)
        have htm : VExact p.val (t - 1) ((k : ℝ) / 2 - 1) := by
          have h := ht.val.div htp
          rw [show (t ^ 2 - 1) / (t + 1) = t - 1 by have := htp.ne; field_simp; ring] at h
          exact h
        have hjb := (ht.bound.mono (by linarith : (k : ℝ) / 2 - D + 1 ≤ (k : ℝ) / 2)
          (by linarith)).peel_one (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 1 by simpa using h2val)
          le_rfl (hnear.mono (by linarith)) (by linarith)
        have htmJ : JExact (t - 1) ((k : ℝ) / 2 - 1) ((k : ℝ) / 2 - 1 - D) :=
          ((hjb.tighten htm.bound).mono le_rfl (by linarith)).exact htm
        have htpJ : JExact (t + 1) 1 0 := by
          have h2J : JBound (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).tighten h2val.bound
          have hsumJ := h2J.add (htmJ.bound.mono (by linarith) (by linarith))
          rw [show (2 : PadicAlgCl p.val) + (t - 1) = t + 1 by ring] at hsumJ
          exact hsumJ.exact htp
        exact ⟨htmJ, htpJ⟩
      rcases le_total ‖r - 1‖ ‖r + 1‖ with hle | hle
      · exact Or.inl (haux r hrm1_sq hle)
      · right
        have h := haux (-r) (by rwa [neg_sq])
          (by rw [show -r - 1 = -(r + 1) by ring, show -r + 1 = -(r - 1) by ring,
              norm_neg, norm_neg]; exact hle)
        exact ⟨by rw [show r + 1 = -(-r - 1) by ring]; exact h.1.neg,
               by rw [show r - 1 = -(-r + 1) by ring]; exact h.2.neg⟩
    have hfinish : ∀ {a b : ℝ}, JExact (r + 1) a (a - D) → JExact (r - 1) b (b - D) →
        min a b = 1 → |a - b| = (k : ℝ) / 2 - 2 → LocalPN p w (x + y) (x - y) (-59 / 220) := by
      intro a b ha hb hmin hab
      have hxy_p : VExact p.val (x + y) a := by
        rw [show x + y = y * (r + 1) by dsimp [r]; field_simp [hvy.ne]]
        simpa using hvy.mul ha.val
      have hxy_m : VExact p.val (x - y) b := by
        rw [show x - y = y * (r - 1) by dsimp [r]; field_simp [hvy.ne]]
        simpa using hvy.mul hb.val
      refine localPN_given hxy_p hxy_m (r := 19 / 55 * (-3 / 2)) ?_ ?_
      · intro z hz
        have hzu : JExact (z ^ 3) (a - b) (a - b - D) := by
          rw [hz, show (x + y) / (x - y) = (r + 1) / (r - 1) by
            dsimp [r]; field_simp [hvy.ne, hb.val.ne]]
          exact ha.div_loss hb
        refine net_off_pn (p := p) (m := a - b) (D := D) (d := -3 / 2) hw hzu
          (fun h => by omega) ?_ ?_
        · simp [Shape.vd, Shape.wild, Shape.n, hp]; norm_num
        · simp [Shape.vd, Shape.wild, Shape.n, hp, hab]
          dsimp [D]; split <;> linarith
      · rw [hmin]; norm_num
    rcases hpeel with ⟨hm, hp1⟩ | ⟨hp1, hm⟩
    · exact hfinish (hp1.mono (by linarith)) hm (min_eq_left (by linarith))
        (by rw [abs_of_nonpos (by linarith)]; ring)
    · exact hfinish hp1 (hm.mono (by linarith)) (min_eq_right (by linarith))
        (by rw [abs_of_nonneg (by linarith)]; ring)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma localPN_D_two_c {p : Nat.Primes} (hp : p.val = 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {n : ℕ} (hn : 7 ≤ n) {m : ℕ} (hmn : n ≤ m)
    (hx : JExact (x ^ 2) 0 (-1))
    (hy : JExact (y ^ 2) ((m:ℝ) / 2) ((m:ℝ) / 2 - 3/2)) :
    LocalPN p w (x + y) (x - y) (rC n * (m:ℝ) - d2 n) := by
  have hm := hn.trans hmn
  have hmR : (7:ℝ) ≤ m := by exact_mod_cast hm
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have hvx : VExact p.val x 0 := by simpa using hx.val.of_pow (by decide)
  have hvy : VExact p.val y ((m:ℝ) / 4) := by
    have h := hy.val.of_pow (by decide : 2 ≠ 0)
    rwa [Nat.cast_ofNat, div_div, show (2:ℝ)*2 = 4 by norm_num] at h
  have ha : VExact p.val (x + y) 0 := hvx.add_of_lt hvy.bound (by linarith)
  have hb : VExact p.val (x - y) 0 := hvx.sub_of_lt hvy.bound (by linarith)
  have hr2 : JExact ((y / x)^2) ((m:ℝ) / 2) ((m:ℝ) / 2 - 3/2) := by
    rw [div_pow]
    have h := hy.div_loss (hx.mono (show (0:ℝ)-3/2 ≤ -1 by norm_num))
    rwa [sub_zero] at h
  have hr : JExact (y / x) ((m:ℝ) / 4) ((m:ℝ) / 4 - 3/2 - 1) := by
    have h := hr2.of_pow (show VExact p.val ((2:ℕ) : PadicAlgCl p.val) 1 by simpa using h2val)
    rwa [Nat.cast_ofNat, div_div, show (2:ℝ)*2 = 4 by norm_num] at h
  have h2J : JExact (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).exact h2val
  have h2r : JExact (2 * (y / x)) ((m:ℝ) / 4 + 1) ((m:ℝ) / 4 - 3/2) := by
    have h := h2J.mul hr
    rw [show (1:ℝ) + (m:ℝ)/4 = (m:ℝ)/4 + 1 by ring] at h
    exact h.mono (le_min (by linarith) (by linarith))
  have hden : JExact (1 - y / x) 0 (min 0 ((m:ℝ)/4 - 3/2 - 1)) :=
    JExact.one.sub_of_lt hr.bound (by linarith)
  have hfrac : JExact (2 * (y / x) / (1 - y / x)) ((m:ℝ)/4 + 1) ((m:ℝ)/4 - 3/2) := by
    have h := h2r.div hden
    simp only [sub_zero, neg_zero, zero_add] at h
    have hmin : -(3/2:ℝ) - 1 ≤ min 0 ((m:ℝ)/4 - 3/2 - 1) :=
      le_min (by linarith) (by linarith)
    exact h.mono (le_min (by linarith) le_rfl)
  apply localPN_zeros ha hb
  intro z hz
  let t : ℝ := (m:ℝ)/4 - 1/2
  have ht : 5/4 ≤ t := by dsimp [t]; linarith
  have hzb : JBound (z ^ 3 - 1) t (t - 1) := by
    rw [hz, show (x + y) / (x - y) - 1 = 2 * (y / x) / (1 - y / x) by
      have h1ne : 1 - y / x ≠ 0 := hden.val.ne
      field_simp [hb.ne, hvx.ne, h1ne]; ring]
    exact hfrac.bound.mono (by dsimp [t]; linarith) (by dsimp [t]; linarith)
  have hch := Neighbours.chart_ordinary hw (by omega) (b:=true) hzb (by linarith)
  by_cases h13 : 13 ≤ n
  · have he : (13:ℝ) ≤ m := by exact_mod_cast h13.trans hmn
    have hbid := bid_short5 (p:=p) (c:=t) (by dsimp [t]; linarith)
    refine hch.net (by linarith) (by linarith) hbid ?_
    simp only [rC,d2,h13,↓reduceIte]
    dsimp [t]; linarith
  by_cases h11 : 11 ≤ n
  · have he : (11:ℝ) ≤ m := by exact_mod_cast h11.trans hmn
    have hbid := bid_short3 (p:=p) (c:=t) (by dsimp [t]; linarith)
    refine hch.net (by linarith) (by linarith) hbid ?_
    simp only [rC,d2,h13,h11,↓reduceIte]
    dsimp [t]; linarith
  have hbid := bid_short_quarter (p:=p) ht
  refine hch.net (by linarith) (by linarith) hbid ?_
  simp only [rC,d2,h13,h11,↓reduceIte]
  dsimp [t]; linarith

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma not_sq_three_gauss {K : Type*} [Field K] [CharZero K] {i : K} (hi : i ^ 2 = -1)
    {u v : ℚ} (h : ((u : K) + (v : K) * i) ^ 2 = 3) : False := by
  have heq : ((u ^ 2 - v ^ 2 - 3 : ℚ) : K) + ((2 * u * v : ℚ) : K) * i = 0 := by
    push_cast; linear_combination h - (v : K) ^ 2 * hi
  have him : 2 * u * v = 0 := by
    by_contra hne
    have hneK : ((2 * u * v : ℚ) : K) ≠ 0 := Rat.cast_ne_zero.mpr hne
    have hi_rat : i = -(((u ^ 2 - v ^ 2 - 3) / (2 * u * v) : ℚ) : K) := by
      rw [Rat.cast_div, eq_neg_iff_add_eq_zero, add_comm, div_add' _ _ _ hneK,
          div_eq_zero_iff]
      left; linear_combination heq
    have hsq : (((u ^ 2 - v ^ 2 - 3) / (2 * u * v) : ℚ) : K) ^ 2 = -1 := by
      have := congrArg (fun z : K => z ^ 2) hi_rat
      rw [hi, neg_sq] at this
      exact this.symm
    have hq : ((u ^ 2 - v ^ 2 - 3) / (2 * u * v)) ^ 2 = (-1 : ℚ) := by
      apply Rat.cast_injective (α := K)
      rw [Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
      exact hsq
    nlinarith [sq_nonneg ((u ^ 2 - v ^ 2 - 3) / (2 * u * v))]
  have hre : u ^ 2 - v ^ 2 - 3 = 0 := by
    rw [him, Rat.cast_zero, zero_mul, add_zero] at heq
    exact Rat.cast_injective (α := K) (by simpa using heq)
  rcases mul_eq_zero.mp (show u * v = 0 by linarith) with hu | hv
  · subst hu; nlinarith [sq_nonneg v]
  · subst hv
    have hs : IsSquare ((3 : ℕ) : ℚ) := ⟨u, by push_cast; linarith⟩
    exact (irrational_sqrt_natCast_iff.mp Nat.prime_three.irrational_sqrt)
      (Rat.isSquare_natCast_iff.mp hs)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma rat_add_i_eq_zero {K : Type*} [Field K] [CharZero K] {i : K} (hi : i ^ 2 = -1)
    {u v : ℚ} (h : (u : K) + (v : K) * i = 0) : u = 0 ∧ v = 0 := by
  have hv : v = 0 := by
    by_contra hne
    have hneK : (v : K) ≠ 0 := Rat.cast_ne_zero.mpr hne
    have hi_eq : i = -((u / v : ℚ) : K) := by
      rw [Rat.cast_div, eq_neg_iff_add_eq_zero, add_comm, div_add' _ _ _ hneK, div_eq_zero_iff]
      left; linear_combination h
    have hq : (u / v) ^ 2 = (-1 : ℚ) := by
      apply Rat.cast_injective (α := K)
      have := congrArg (fun z : K => z ^ 2) hi_eq
      rw [hi, neg_sq] at this
      rw [Rat.cast_pow, Rat.cast_neg, Rat.cast_one]
      exact this.symm
    nlinarith [sq_nonneg (u / v)]
  subst hv
  rw [Rat.cast_zero, zero_mul, add_zero] at h
  exact ⟨Rat.cast_injective (α := K) (by simpa using h), rfl⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma gauss_div_rat {K : Type*} [Field K] [CharZero K] {i : K} (hi : i ^ 2 = -1)
    (X Y : GaussianInt) (hY : Y ≠ 0) :
    ∃ q₀ q₁ : ℚ, embG i hi X / embG i hi Y = (q₀ : K) + (q₁ : K) * i := by
  let q₀ : ℚ := (X.re * Y.re + X.im * Y.im : ℤ) / (gN Y : ℚ)
  let q₁ : ℚ := (X.im * Y.re - X.re * Y.im : ℤ) / (gN Y : ℚ)
  refine ⟨q₀, q₁, ?_⟩
  have hYne := embG_ne_zero i hi hY
  have hNpos : (0 : ℚ) < gN Y := by exact_mod_cast gN_pos_iff.mpr hY
  have hNne : ((gN Y : ℚ) : K) ≠ 0 := Rat.cast_ne_zero.mpr hNpos.ne'
  have hmul := embG_mul_conj i hi Y
  rw [div_eq_iff hYne]
  dsimp only [q₀, q₁]
  push_cast
  have hNeq : (gN Y : K) = (Y.re : K) ^ 2 + (Y.im : K) ^ 2 := by
    have : ((gN Y : ℤ) : K) = (Y.re : K) ^ 2 + (Y.im : K) ^ 2 := by
      rw [gN_eq_sq]; push_cast; ring
    simpa using this
  field_simp [show (gN Y : K) ≠ 0 by simpa using hNne]
  simp only [embG_apply]
  linear_combination ((X.re : K) * (Y.im : K) ^ 2 - (X.im : K) * (Y.re : K) * (Y.im : K)) * hi +
    ((X.re : K) + (X.im : K) * i) * hNeq

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma pair_split {w i x y u : Qbar} {a b c : GaussianInt} {l m n : ℕ}
    (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (heqn : a ^ l + b ^ m = c ^ n)
    (hno_neg : ¬ ∃ r : ℚ, r < 0 ∧ embG i hi (b ^ m) = (r : Qbar) * embG i hi (c ^ n))
    (hx : x ^ 2 = embG i hi (b ^ m)) (hy : y ^ 2 = embG i hi (c ^ n))
    (hv : u ^ 3 * (x - y) = x + y) :
    Nonrational w u ∧ CanSplit i w (Quadratic.slope w u) := by
  let X := b ^ m
  let Y := c ^ n
  have hX0 : X ≠ 0 := pow_ne_zero m hb0
  have hY0 : Y ≠ 0 := pow_ne_zero n hc0
  have hdiff_eq : X - Y = -(a ^ l) := by dsimp [X, Y]; linear_combination heqn
  have hXY_ne : X - Y ≠ 0 := by rw [hdiff_eq]; exact neg_ne_zero.mpr (pow_ne_zero l ha0)
  have hXY_emb : embG i hi X - embG i hi Y ≠ 0 := by
    rw [← map_sub]; exact embG_ne_zero i hi hXY_ne
  have hxy_ne : x - y ≠ 0 := by
    intro h0
    apply hXY_emb
    rw [← hx, ← hy, sq_sub_sq, h0, mul_zero]
  have hu : u ^ 3 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hv
    have hxy : x = -y := eq_neg_of_add_eq_zero_left hv.symm
    apply hXY_emb
    rw [← hx, ← hy, hxy, neg_sq, sub_self]
  obtain ⟨u₀, u₁, hz_rat⟩ := gauss_div_rat hi X Y hY0
  have hz_ne1 : (u₀ : Qbar) + (u₁ : Qbar) * i ≠ 1 := by
    intro h1
    rw [← hz_rat, div_eq_one_iff_eq (embG_ne_zero i hi hY0)] at h1
    exact hXY_emb (sub_eq_zero.mpr h1)
  have hz_ne0 : (u₀ : Qbar) + (u₁ : Qbar) * i ≠ 0 := by
    rw [← hz_rat]; exact div_ne_zero (embG_ne_zero i hi hX0) (embG_ne_zero i hi hY0)
  have hrel (ρ r : Qbar) (hρ : ρ ^ 2 = -3) (he : (u ^ 3) ^ 2 - 1 = ρ * r * u ^ 3) :
      r ^ 2 = (-16 * embG i hi X * embG i hi Y) / (3 * (embG i hi X - embG i hi Y) ^ 2) := by
    have hv' : ((u ^ 3) ^ 2 - 1) * (x - y) ^ 2 = 4 * x * y := by
      rw [sub_mul, ← mul_pow, hv]; ring
    have ht : 4 * x * y = ρ * r * (embG i hi X - embG i hi Y) := by
      rw [← hv', he, ← hx, ← hy, sq_sub_sq, show (x - y) ^ 2 = (x - y) * (x - y) by ring]
      linear_combination ρ * r * (x - y) * hv
    have hh := congrArg (fun z : Qbar => z ^ 2) ht
    simp only [mul_pow, hx, hy, hρ] at hh
    rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hXY_emb))]
    linear_combination hh
  obtain ⟨q₀, q₁, hq_rat⟩ := gauss_div_rat hi (-16 * X * Y) (3 * (X - Y) ^ 2)
    (mul_ne_zero (by decide) (pow_ne_zero 2 hXY_ne))
  have hq_eq : (-16 * embG i hi X * embG i hi Y) / (3 * (embG i hi X - embG i hi Y) ^ 2) =
      (q₀ : Qbar) + (q₁ : Qbar) * i := by
    simpa [map_mul, map_neg, map_sub, map_pow, map_ofNat] using hq_rat
  by_cases hq1 : q₁ = 0
  · have hnsq : ¬ IsSquare q₀ := by
      have hz_inv : ∃ s : ℚ, ((u₀ : Qbar) + (u₁ : Qbar) * i - 1) ^ 2 /
          ((u₀ : Qbar) + (u₁ : Qbar) * i) = (s : Qbar) := by
        have hq0_ne : q₀ ≠ 0 := by
          intro h0
          rw [h0, hq1, Rat.cast_zero, zero_mul, add_zero] at hq_eq
          have hnum := (div_eq_zero_iff.mp hq_eq).resolve_right
            (mul_ne_zero (by norm_num) (pow_ne_zero 2 hXY_emb))
          exact mul_ne_zero (mul_ne_zero (by norm_num) (embG_ne_zero i hi hX0))
            (embG_ne_zero i hi hY0) hnum
        refine ⟨-16 / (3 * q₀), ?_⟩
        rw [hq1, Rat.cast_zero, zero_mul, add_zero] at hq_eq
        rw [← hz_rat]
        have hY_ne := embG_ne_zero i hi hY0
        have hX_ne := embG_ne_zero i hi hX0
        have hq0K : (q₀ : Qbar) ≠ 0 := Rat.cast_ne_zero.mpr hq0_ne
        push_cast
        rw [eq_div_iff (mul_ne_zero (by norm_num) hq0K)]
        have hq' := (div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hXY_emb))).mp hq_eq
        field_simp [hY_ne, hX_ne]
        linear_combination -hq'
      obtain ⟨s, hs⟩ := hz_inv
      have hnorm_pos : 0 < u₀ ^ 2 + u₁ ^ 2 := by
        by_contra! hle
        have h0 : u₀ = 0 := by nlinarith [sq_nonneg u₀, sq_nonneg u₁]
        have h1 : u₁ = 0 := by nlinarith [sq_nonneg u₀, sq_nonneg u₁]
        apply hz_ne0
        simp [h0, h1]
      have him_eq : u₁ * (u₀ ^ 2 + u₁ ^ 2 - 1) = 0 := by
        have hclear : ((u₀ : Qbar) + (u₁ : Qbar) * i - 1) ^ 2 =
            (s : Qbar) * ((u₀ : Qbar) + (u₁ : Qbar) * i) :=
          (div_eq_iff hz_ne0).mp hs
        have hpair := rat_add_i_eq_zero hi
          (u := u₀ ^ 2 - u₁ ^ 2 - 2 * u₀ + 1 - s * u₀)
          (v := 2 * u₀ * u₁ - 2 * u₁ - s * u₁) (by
            push_cast; linear_combination hclear - (u₁ : Qbar) ^ 2 * hi)
        by_cases hu1 : u₁ = 0
        · simp [hu1]
        · have hs_eq : s = 2 * u₀ - 2 := by
            have := hpair.2
            have : u₁ * (2 * u₀ - 2 - s) = 0 := by linarith
            have := (mul_eq_zero.mp this).resolve_left hu1
            linarith
          rw [hs_eq] at hpair
          have hu01 : u₀ ^ 2 + u₁ ^ 2 - 1 = 0 := by linarith [hpair.1]
          rw [hu01, mul_zero]
      rcases mul_eq_zero.mp him_eq with hu1 | hunit
      · have hu0_pos : 0 < u₀ := by
          have hXeq : embG i hi X = (u₀ : Qbar) * embG i hi Y := by
            rw [hu1, Rat.cast_zero, zero_mul, add_zero] at hz_rat
            exact (div_eq_iff (embG_ne_zero i hi hY0)).mp hz_rat
          have hu0_ne : u₀ ≠ 0 := by
            rintro rfl; rw [Rat.cast_zero, zero_mul] at hXeq
            exact embG_ne_zero i hi hX0 hXeq
          rcases lt_or_gt_of_ne hu0_ne with hlt | hgt
          · exact (hno_neg ⟨u₀, hlt, hXeq⟩).elim
          · exact hgt
        have hq0_eq : q₀ = -16 * u₀ / (3 * (u₀ - 1) ^ 2) := by
          have hXeq : embG i hi X = (u₀ : Qbar) * embG i hi Y := by
            rw [hu1, Rat.cast_zero, zero_mul, add_zero] at hz_rat
            exact (div_eq_iff (embG_ne_zero i hi hY0)).mp hz_rat
          rw [hq1, Rat.cast_zero, zero_mul, add_zero, hXeq] at hq_eq
          have hY_ne := embG_ne_zero i hi hY0
          have hu1_ne : (u₀ : Qbar) - 1 ≠ 0 := by
            intro h0; apply hXY_emb; rw [hXeq]; linear_combination embG i hi Y * h0
          have h1 : (q₀ : Qbar) = ((-16 * u₀ / (3 * (u₀ - 1) ^ 2) : ℚ) : Qbar) := by
            rw [← hq_eq]; push_cast
            field_simp [hY_ne, hu1_ne]
          exact Rat.cast_injective (α := Qbar) h1
        rintro ⟨r, hr⟩
        have hden : 0 < 3 * (u₀ - 1) ^ 2 := by
          have : u₀ ≠ 1 := by
            rintro rfl; apply hz_ne1; simp [hu1]
          positivity
        have hneg : q₀ < 0 := by
          rw [hq0_eq]
          exact div_neg_of_neg_of_pos (by linarith) hden
        nlinarith [sq_nonneg r]
      · have hN_ratio : ((gN X : ℚ) / (gN Y : ℚ)) = u₀ ^ 2 + u₁ ^ 2 := by
          have hXeq : embG i hi X = ((u₀ : Qbar) + (u₁ : Qbar) * i) * embG i hi Y :=
            (div_eq_iff (embG_ne_zero i hi hY0)).mp hz_rat
          let σ : Qbar →+* ℂ := Classical.ofNonempty
          have hσi : (σ i) ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
          have hσ := congrArg (fun z : Qbar => ‖σ z‖ ^ 2) hXeq
          rw [map_mul, norm_mul, mul_pow, embG_map, embG_map,
              embG_complex_norm_sq, embG_complex_norm_sq] at hσ
          have hu_norm : ‖σ ((u₀ : Qbar) + (u₁ : Qbar) * i)‖ ^ 2 = ((u₀ ^ 2 + u₁ ^ 2 : ℚ) : ℝ) := by
            have hi_cases : σ i = Complex.I ∨ σ i = -Complex.I := by
              have h0 : (σ i - Complex.I) * (σ i + Complex.I) = 0 := by
                linear_combination hσi - Complex.I_sq
              rcases mul_eq_zero.mp h0 with h | h
              · left; exact sub_eq_zero.mp h
              · right; exact eq_neg_of_add_eq_zero_left h
            simp only [map_add, map_mul, map_ratCast]
            rcases hi_cases with hc | hc <;> rw [hc, Complex.sq_norm, Complex.normSq_apply] <;>
              simp [sq]
          rw [hu_norm] at hσ
          have hYpos : (0 : ℚ) < gN Y := by exact_mod_cast gN_pos_iff.mpr hY0
          apply Rat.cast_injective (α := ℝ)
          push_cast at hσ ⊢
          rw [div_eq_iff (by exact_mod_cast hYpos.ne')]
          exact hσ
        have hNX_eq_NY : gN X = gN Y := by
          have hYpos : (0 : ℚ) < gN Y := by exact_mod_cast gN_pos_iff.mpr hY0
          have : (gN X : ℚ) = (gN Y : ℚ) := by
            rw [← div_eq_one_iff_eq hYpos.ne', hN_ratio]; linarith
          exact_mod_cast this
        have hNa_ratio : ((gN (X - Y) : ℚ) / (gN Y : ℚ)) = (u₀ - 1) ^ 2 + u₁ ^ 2 := by
          have hsub : embG i hi (X - Y) = (((u₀ - 1 : ℚ) : Qbar) + (u₁ : Qbar) * i) * embG i hi Y := by
            have hXeq := (div_eq_iff (embG_ne_zero i hi hY0)).mp hz_rat
            rw [map_sub, hXeq]; push_cast; ring
          let σ : Qbar →+* ℂ := Classical.ofNonempty
          have hσi : (σ i) ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
          have hσ := congrArg (fun z : Qbar => ‖σ z‖ ^ 2) hsub
          rw [map_mul, norm_mul, mul_pow, embG_map, embG_map,
              embG_complex_norm_sq, embG_complex_norm_sq] at hσ
          have hu_norm : ‖σ (((u₀ - 1 : ℚ) : Qbar) + (u₁ : Qbar) * i)‖ ^ 2 =
              (((u₀ - 1) ^ 2 + u₁ ^ 2 : ℚ) : ℝ) := by
            have hi_cases : σ i = Complex.I ∨ σ i = -Complex.I := by
              have h0 : (σ i - Complex.I) * (σ i + Complex.I) = 0 := by
                linear_combination hσi - Complex.I_sq
              rcases mul_eq_zero.mp h0 with h | h
              · left; exact sub_eq_zero.mp h
              · right; exact eq_neg_of_add_eq_zero_left h
            simp only [map_add, map_mul, map_ratCast]
            rcases hi_cases with hc | hc <;> rw [hc, Complex.sq_norm, Complex.normSq_apply] <;>
              simp [sq]
          rw [hu_norm] at hσ
          have hYpos : (0 : ℚ) < gN Y := by exact_mod_cast gN_pos_iff.mpr hY0
          apply Rat.cast_injective (α := ℝ)
          push_cast at hσ ⊢
          rw [div_eq_iff (by exact_mod_cast hYpos.ne')]
          exact hσ
        have hq0_val : q₀ = 16 * (gN Y : ℚ) / (3 * (gN (X - Y) : ℚ)) := by
          have h1 : ((u₀ : Qbar) + (u₁ : Qbar) * i - 1) ^ 2 / ((u₀ : Qbar) + (u₁ : Qbar) * i) =
              -(((u₀ - 1) ^ 2 + u₁ ^ 2 : ℚ) : Qbar) := by
            rw [div_eq_iff hz_ne0]
            push_cast
            have hunit' : (u₀ : Qbar) ^ 2 + (u₁ : Qbar) ^ 2 - 1 = 0 := by exact_mod_cast hunit
            linear_combination ((u₁ : Qbar) ^ 2) * hi + ((u₀ : Qbar) - 1 + (u₁ : Qbar) * i) * hunit'
          have h2 : (q₀ : Qbar) = ((16 * (gN Y : ℚ) / (3 * (gN (X - Y) : ℚ)) : ℚ) : Qbar) := by
            rw [hq1, Rat.cast_zero, zero_mul, add_zero] at hq_eq
            rw [← hz_rat] at h1
            have hY_ne := embG_ne_zero i hi hY0
            have hX_ne := embG_ne_zero i hi hX0
            have hNa_ne : (gN (X - Y) : Qbar) ≠ 0 := by
              exact_mod_cast (gN_pos_iff.mpr hXY_ne).ne'
            have hNa_eq : (((u₀ - 1) ^ 2 + u₁ ^ 2 : ℚ) : Qbar) = (gN (X - Y) : Qbar) / (gN Y : Qbar) := by
              rw [← hNa_ratio]; push_cast; rfl
            rw [hNa_eq] at h1
            have hYpos' : (gN Y : Qbar) ≠ 0 := by exact_mod_cast (gN_pos_iff.mpr hY0).ne'
            rw [← hq_eq]; push_cast
            field_simp [hY_ne, hX_ne, hXY_emb, hNa_ne, hYpos'] at h1 ⊢
            linear_combination -h1
          exact Rat.cast_injective (α := Qbar) h2
        rintro ⟨r, hr⟩
        rw [← sq] at hr
        have hr_eq : (r.num : ℚ) ^ 2 * (3 * (gN (X - Y) : ℚ)) =
            (r.den : ℚ) ^ 2 * (16 * (gN Y : ℚ)) := by
          have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
          have hna : (gN (X - Y) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (gN_pos_iff.mpr hXY_ne).ne'
          have h1 : (r.num : ℚ) ^ 2 / (r.den : ℚ) ^ 2 = 16 * (gN Y : ℚ) / (3 * (gN (X - Y) : ℚ)) := by
            rw [← div_pow, Rat.num_div_den, ← hr, hq0_val]
          field_simp [hden, hna] at h1
          linarith
        have hnat : r.num.natAbs ^ 2 * (3 * gN (X - Y)) = r.den ^ 2 * (16 * gN Y) := by
          have hint : (r.num ^ 2 : ℤ) * (3 * gN (X - Y) : ℤ) = (r.den ^ 2 : ℤ) * (16 * gN Y : ℤ) := by
            exact_mod_cast hr_eq
          have h := congrArg Int.natAbs hint
          simpa [Int.natAbs_mul, Int.natAbs_pow] using h
        have hr_num_ne : r.num.natAbs ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by decide), zero_mul] at hnat
          have : 0 < r.den ^ 2 * (16 * gN Y) := by
            have := r.pos
            have := gN_pos_iff.mpr hY0
            positivity
          omega
        have hfac := congrArg (fun m : ℕ => m.factorization 3) hnat
        rw [Nat.factorization_mul (pow_ne_zero 2 hr_num_ne) (mul_ne_zero (by decide) (gN_pos_iff.mpr hXY_ne).ne'),
            Nat.factorization_mul (pow_ne_zero 2 r.den_ne_zero) (mul_ne_zero (by decide) (gN_pos_iff.mpr hY0).ne'),
            Nat.factorization_mul (by decide) (gN_pos_iff.mpr hXY_ne).ne',
            Nat.factorization_mul (by decide) (gN_pos_iff.mpr hY0).ne',
            Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
            Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
            smul_eq_mul, smul_eq_mul, Nat.Prime.factorization_self Nat.prime_three,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 16)] at hfac
        obtain ⟨k1, hk1⟩ := three_val_even (X - Y) hXY_ne
        obtain ⟨k2, hk2⟩ := three_val_even Y hY0
        omega
    have havoid : Avoid (u ^ 3) := by
      intro ρ hρ r he
      have hsq := hrel ρ (r : Qbar) hρ he
      rw [hq_eq, hq1, Rat.cast_zero, zero_mul, add_zero] at hsq
      have hrq : r ^ 2 = q₀ := Rat.cast_injective (α := Qbar) (by push_cast; exact hsq)
      exact hnsq ⟨r, by rw [← sq]; exact hrq.symm⟩
    have hnr := OrderTriple.avoid_mark hw havoid
    refine ⟨hnr, Or.inr (Or.inr ?_)⟩
    obtain ⟨hρ, hcode⟩ := Quadratic.key hw hu havoid
    have hsq := hrel (w - w ^ 2) (Quadratic.code (Quadratic.slope w u)) hρ hcode
    rw [hq_eq, hq1, Rat.cast_zero, zero_mul, add_zero] at hsq
    exact ⟨none, q₀, hnsq, hsq⟩
  · have havoid : Avoid (u ^ 3) := by
      intro ρ hρ r he
      have hsq := hrel ρ (r : Qbar) hρ he
      rw [hq_eq] at hsq
      have h0 := rat_add_i_eq_zero hi (u := q₀ - r ^ 2) (v := q₁) (by push_cast; linear_combination -hsq)
      exact hq1 h0.2
    have hnr := OrderTriple.avoid_mark hw havoid
    refine ⟨hnr, Or.inl ?_⟩
    obtain ⟨hρ, hcode⟩ := Quadratic.key hw hu havoid
    let t := Quadratic.slope w u
    have hsq := hrel (w - w ^ 2) (Quadratic.code t) hρ hcode
    rw [hq_eq] at hsq
    intro σ τ hst
    have hcm (η : Qbar →+* ℂ) : η (Quadratic.code t) = Quadratic.code (η t) := by
      simpa [Quadratic.value] using Quadratic.value_map none η t
    have hσ := congrArg σ hsq
    have hτ := congrArg τ hsq
    simp only [map_pow, map_add, map_mul, map_ratCast, hcm] at hσ hτ
    rw [hst] at hσ
    have hdiff : (q₁ : ℂ) * σ i = (q₁ : ℂ) * τ i := by linear_combination hσ.symm.trans hτ
    exact mul_left_cancel₀ (Rat.cast_ne_zero.mpr hq1) hdiff

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma ineq_D {a b c : GaussianInt} {l m n : ℕ} (hl : 5 ≤ l) (hm : m = 5 ∨ 7 ≤ m) (hn : 7 ≤ n)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (_hab : IsCoprime a b) (_hac : IsCoprime a c) (hbc : IsCoprime b c)
    (hreg : Regular c n)
    (heqn : a ^ l + b ^ m = c ^ n)
    (hno_neg : ∀ (i : Qbar) (hi : i ^ 2 = -1),
      ¬ ∃ r : ℚ, r < 0 ∧ embG i hi (b ^ m) = (r : Qbar) * embG i hi (c ^ n)) :
    rC n * log (gN (c ^ n) : ℝ) + rB * log (gN (b ^ m) : ℝ) -
      (d2 n) * log 2 - (19 / 110) * log 3 ≤
      log 2 / 2 + log (Real.sqrt (gN (b ^ m) : ℝ) + Real.sqrt (gN (c ^ n) : ℝ)) / 6 +
        log 3 / 4 - 0.3028927 := by
  obtain ⟨i, hi⟩ := Shape.square.exists_root Qbar
  have hi2 : i ^ 2 = -1 := eq_neg_of_add_eq_zero_left (by simpa [Shape.Root, Shape.e] using hi)
  obtain ⟨w, hw⟩ := Shape.hex.exists_root Qbar
  let iB : Bool → Qbar := fun e => if e then i else -i
  have hiB (e : Bool) : iB e ^ 2 = -1 := by cases e <;> simp [iB, hi2]
  choose x hx using fun e : Bool =>
    IsAlgClosed.exists_pow_nat_eq (embG (iB e) (hiB e) (b ^ m)) (show 0 < 2 by decide)
  choose y hy using fun e : Bool =>
    IsAlgClosed.exists_pow_nat_eq (embG (iB e) (hiB e) (c ^ n)) (show 0 < 2 by decide)
  let A : Bool → Qbar := fun e => x e + y e
  let B : Bool → Qbar := fun e => x e - y e
  have hne : ∀ e : Bool, A e ≠ 0 ∧ B e ≠ 0 := by
    intro e
    have hdiff : x e ^ 2 - y e ^ 2 ≠ 0 := by
      rw [hx e, hy e, ← map_sub, show b ^ m - c ^ n = -(a ^ l) by linear_combination heqn]
      exact embG_ne_zero _ _ (neg_ne_zero.mpr (pow_ne_zero l ha0))
    rw [sq_sub_sq] at hdiff
    exact ⟨left_ne_zero_of_mul hdiff, right_ne_zero_of_mul hdiff⟩
  let H : ℝ := log 2 / 2 + log (Real.sqrt (gN (b ^ m) : ℝ) + Real.sqrt (gN (c ^ n) : ℝ)) / 6
  have hcomp := comparison_PN (ι := Bool) i w A B H (dTargetG b c m n) hi2 hw hne ?_
    (sum_dTargetG b c m n).fin ?_ ?_
  · rwa [(sum_dTargetG b c m n).eq] at hcomp
  · intro e u hu
    have hv : u ^ 3 * (x e - y e) = x e + y e := (eq_div_iff (hne e).2).mp hu
    have hsp := pair_split hw (hiB e) ha0 hb0 hc0 heqn (hno_neg (iB e) (hiB e)) (hx e) (hy e) hv
    refine ⟨hsp.1, ?_⟩
    rcases hsp.2 with hI | hW | hF
    · left
      intro σ τ hst
      have h1 := hI σ τ hst
      cases e
      · simp only [iB, Bool.false_eq_true, ↓reduceIte, map_neg] at h1
        exact neg_inj.mp h1
      · simpa [iB] using h1
    · exact Or.inr (Or.inl hW)
    · exact Or.inr (Or.inr hF)
  · intro σ
    have hcard : (Fintype.card Bool : ℝ) = 2 := by simp
    rw [hcard]
    have hpt (e : Bool) : termInfinity (σ (A e)) (σ (B e)) ≤ H := by
      have hnx : ‖σ (x e)‖ ^ 2 = Real.sqrt (gN (b ^ m) : ℝ) := by
        rw [← norm_pow, ← map_pow, hx e, embG_map, embG_complex_norm]
      have hny : ‖σ (y e)‖ ^ 2 = Real.sqrt (gN (c ^ n) : ℝ) := by
        rw [← norm_pow, ← map_pow, hy e, embG_map, embG_complex_norm]
      have hpos : 0 < ‖σ (x e)‖ ^ 2 + ‖σ (y e)‖ ^ 2 := by
        rw [hnx, hny]
        have hcp : (0 : ℝ) < gN (c ^ n) := by exact_mod_cast gN_pos_iff.mpr (pow_ne_zero n hc0)
        positivity
      have hle := termInfinity_parall (σ (x e)) (σ (y e)) hpos
      simp only [A, B, map_add, map_sub]
      rw [hnx, hny] at hle
      exact hle
    calc ∑ e : Bool, termInfinity (σ (A e)) (σ (B e))
        ≤ ∑ _e : Bool, H := Finset.sum_le_sum fun e _ => hpt e
      _ = 2 * H := by simp [Finset.sum_const]
  · intro p σ
    have hσw : Shape.hex.Root (σ w) := hw.map σ
    have hσi : (σ i) ^ 2 = -1 := by rw [← map_pow, hi2, map_neg, map_one]
    have hσiB (e : Bool) : (σ (iB e)) ^ 2 = -1 := by rw [← map_pow, hiB e, map_neg, map_one]
    have hcard : (Fintype.card Bool : ℝ) = 2 := by simp
    rw [hcard]
    have hx_emb (e : Bool) : (σ (x e)) ^ 2 = embG (σ (iB e)) (hσiB e) (b ^ m) := by
      rw [← map_pow, hx e, embG_map]
    have hy_emb (e : Bool) : (σ (y e)) ^ 2 = embG (σ (iB e)) (hσiB e) (c ^ n) := by
      rw [← map_pow, hy e, embG_map]
    have hpair : (∃ dT dF : ℝ,
        LocalPN p (σ w) (σ (A true)) (σ (B true)) dT ∧
        LocalPN p (σ w) (σ (A false)) (σ (B false)) dF ∧
        2 * dTargetG b c m n p ≤ dT + dF) →
        ∃ d : Bool → ℝ, (∀ e, LocalPN p (σ w) (σ (A e)) (σ (B e)) (d e)) ∧
          2 * dTargetG b c m n p ≤ ∑ e, d e := by
      rintro ⟨dT, dF, hT, hF, hsum⟩
      refine ⟨fun e => if e then dT else dF, fun e => by cases e <;> simp [hT, hF], ?_⟩
      simp; linarith
    apply hpair
    rcases OrderTriple.prime_cases p.val with hp2 | hp3 | hp5
    ·
      rcases hreg with ⟨hc2, hc_re, hc_im⟩ | hc2
      · have hfac_cn : (gN (c ^ n)).factorization p.val = 0 := by
          rw [hp2, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              Nat.factorization_eq_zero_of_not_dvd hc2, mul_zero]
        have hconj : ∀ e : Bool, LocalPN p (σ w) (σ (A e)) (σ (B e)) (dTargetG b c m n p) := by
          intro e
          simp only [A, B, map_add, map_sub]
          have hcnJ : JExact ((σ (y e)) ^ 2) 0 0 := by
            rw [hy_emb e]; exact embG_two_odd_even_im hp2 (hσiB e) hc_re hc_im
          rcases two_div_a_or_b hl (by omega) hc2 heqn with ⟨ha2, hb_nd⟩ | ⟨hb2, _⟩
          · obtain ⟨hbre, hbim⟩ := b5_even_im_of_a_even hl ha2 hc_re hc_im heqn
            have hb5J : JExact ((σ (x e)) ^ 2) 0 0 := by
              rw [hx_emb e]; exact embG_two_odd_even_im hp2 (hσiB e) hbre hbim
            have hdiffJ : JExact ((σ (x e)) ^ 2 - (σ (y e)) ^ 2)
                ((l * (gN a).factorization 2 : ℕ) / 2 : ℝ)
                ((l * (gN a).factorization 2 : ℕ) / 2 -
                  (if Even ((gN a).factorization 2) then (1 : ℝ) else 3 / 2)) := by
              rw [hx_emb e, hy_emb e, ← map_sub,
                  show b ^ m - c ^ n = -(a ^ l) by linear_combination heqn, map_neg]
              exact (embG_two_pow_jet hp2 (hσiB e) a ha0 (by omega) ha2).neg
            have hk_pos : 1 ≤ (gN a).factorization 2 :=
              Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr ha0).ne' ha2
            have hfac_b5 : (gN (b ^ m)).factorization p.val = 0 := by
              rw [hp2, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                  Nat.factorization_eq_zero_of_not_dvd hb_nd, mul_zero]
            have hdT : dTargetG b c m n p = -d2 n := by
              unfold dTargetG
              rw [hfac_cn, hfac_b5]
              simp only [hp2, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]; norm_num
            rw [hdT]
            exact (localPN_D_two_a hp2 hσw (j := (gN a).factorization 2) (k := l * (gN a).factorization 2) (by nlinarith) hb5J hcnJ hdiffJ).mono (by linarith only [d2_lb n])
          · have hb5J : JExact ((σ (x e)) ^ 2) ((m * (gN b).factorization 2 : ℕ) / 2 : ℝ)
                ((m * (gN b).factorization 2 : ℕ) / 2 -
                  (if Even ((gN b).factorization 2) then (1 : ℝ) else 3 / 2)) := by
              rw [hx_emb e]; exact embG_two_pow_jet hp2 (hσiB e) b hb0 (by omega) hb2
            have hk_pos : 1 ≤ (gN b).factorization 2 :=
              Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr hb0).ne' hb2
            have hfac_b5 : (gN (b ^ m)).factorization p.val = m * (gN b).factorization 2 := by
              rw [hp2, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            have hdT : dTargetG b c m n p = rB * (m * (gN b).factorization 2 : ℕ) - d2 n := by
              unfold dTargetG
              rw [hfac_cn, hfac_b5]
              simp only [hp2, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]; ring
            rw [hdT]
            exact (twoAny hp2 hσw hm hk_pos hb5J hcnJ).mono (by linarith only [d2_lb n])
        exact ⟨dTargetG b c m n p, dTargetG b c m n p, hconj true, hconj false, by linarith⟩
      · have hb_nd := not_two_dvd_both hbc.symm hc2
        have hb5nd : ¬2 ∣ gN (b^m) := by
          rw [gN_pow]
          exact fun hd => hb_nd (Nat.prime_two.dvd_of_dvd_pow hd)
        have hk : 1 ≤ (gN c).factorization 2 :=
          Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr hc0).ne' hc2
        have hprod : n ≤ n * (gN c).factorization 2 := by nlinarith
        have hfac_cn : (gN (c ^ n)).factorization p.val = n * (gN c).factorization 2 := by
          rw [hp2, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have hfac_b5 : (gN (b ^ m)).factorization p.val = 0 := by
          rw [hp2, Nat.factorization_eq_zero_of_not_dvd hb5nd]
        have hdT : dTargetG b c m n p = rC n * (n * (gN c).factorization 2 : ℕ) - d2 n := by
          unfold dTargetG
          rw [hfac_cn, hfac_b5]
          simp [hp2]
        have hconj : ∀ e : Bool, LocalPN p (σ w) (σ (A e)) (σ (B e)) (dTargetG b c m n p) := by
          intro e
          simp only [A, B, map_add, map_sub]
          have hcnJ : JExact ((σ (y e)) ^ 2) ((n * (gN c).factorization 2 : ℕ) / 2 : ℝ)
              ((n * (gN c).factorization 2 : ℕ) / 2 - (3:ℝ)/2) := by
            rw [hy_emb e]
            refine (embG_two_pow_jet hp2 (hσiB e) c hc0 (m:=n) (by omega) hc2).mono ?_
            split <;> linarith
          have hb5J : JExact ((σ (x e)) ^ 2) 0 (-1) := by
            rw [hx_emb e]
            exact embG_two_unit_rough hp2 (hσiB e) hb5nd
          rw [hdT]
          exact localPN_D_two_c hp2 hσw hn hprod hb5J hcnJ
        exact ⟨dTargetG b c m n p, dTargetG b c m n p, hconj true, hconj false, by linarith⟩
    ·
      have hconj : ∀ e : Bool, LocalPN p (σ w) (σ (A e)) (σ (B e)) (dTargetG b c m n p) := by
        intro e
        simp only [A, B, map_add, map_sub]
        obtain ⟨ka, _, hkaJ⟩ := embG_three_jet hp3 (hσiB e) a ha0
        obtain ⟨kb, hkb_eq, hkbJ⟩ := embG_three_jet hp3 (hσiB e) b hb0
        obtain ⟨kc, hkc_eq, hkcJ⟩ := embG_three_jet hp3 (hσiB e) c hc0
        have ha3J := embG_pow_jet (m := l) hkaJ
        have hb5J := embG_pow_jet (m := m) hkbJ
        have hcnJ := embG_pow_jet (m := n) hkcJ
        rw [← map_pow] at ha3J hb5J hcnJ
        rw [← hx_emb e] at hb5J
        rw [← hy_emb e] at hcnJ
        have hfac_cn : (gN (c ^ n)).factorization p.val = 2 * (n * kc) := by
          rw [hp3, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ← hkc_eq]; ring
        have hfac_b5 : (gN (b ^ m)).factorization p.val = 2 * (m * kb) := by
          rw [hp3, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ← hkb_eq]; ring
        have hdT : dTargetG b c m n p =
            2 * rC n * (n * kc : ℕ) + 2 * rB * (m * kb : ℕ) - (19 / 110) := by
          unfold dTargetG
          rw [hfac_cn, hfac_b5]
          simp only [hp3, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
          push_cast; ring
        by_cases hkc0 : kc = 0
        · by_cases hkb0 : kb = 0
          · rw [hdT, hkc0, hkb0]
            have hle : 2 * rC n * ((n * 0 : ℕ) : ℝ) + 2 * rB * ((m * 0 : ℕ) : ℝ) - (19 / 110) ≤
                -19 / 110 := by norm_num
            by_cases hka0 : ka = 0
            · have hdiff : VExact p.val ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) 0 := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ m - c ^ n = -(a ^ l) by linear_combination heqn, map_neg]
                simpa [hka0] using ha3J.val.neg
              have h := localPN_D_unit (by omega) hσw (by simpa [hkb0] using hb5J)
                (by simpa [hkc0] using hcnJ) hdiff
              simp only [hp3, ↓reduceIte] at h
              exact h.mono hle
            · have hdiff : JExact ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) (l * ka : ℕ) (((l * ka : ℕ) : ℝ) - 1) := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ m - c ^ n = -(a ^ l) by linear_combination heqn, map_neg]
                simp only [hka0, ↓reduceIte] at ha3J; exact ha3J.neg
              have h := localPN_D_away_odd (by omega) hσw (m := l * ka) (by nlinarith [show 1 ≤ ka by omega])
                (by simpa [hkc0] using hcnJ) hdiff
              simp only [hp3, ↓reduceIte] at h
              exact h.mono hle
          · have hloc := longAny (by omega) hσw hm (k:=kb) (by omega)
              (by simp only [hkb0, ↓reduceIte] at hb5J; exact hb5J) (by simpa [hkc0] using hcnJ)
            refine hloc.mono ?_
            rw [hdT, hkc0]; simp only [mul_zero, Nat.cast_zero, zero_add]
            simp only [hp3, ↓reduceIte]; exact le_rfl
        · have hkb0 : kb = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hbc hkbJ.val hkcJ.val
              ⟨by exact_mod_cast (show 0 < kb by omega), by exact_mod_cast (show 0 < kc by omega)⟩
          have hloc := localPN_D_short_odd (by omega) hσw hn (m := n * kc) (by nlinarith [show 1 ≤ kc by omega])
            (by simpa [hkb0] using hb5J) (by simp only [hkc0, ↓reduceIte] at hcnJ; exact hcnJ)
          refine hloc.mono ?_
          rw [hdT, hkb0]; unfold rB; norm_num [hp3] <;> linarith
      exact ⟨dTargetG b c m n p, dTargetG b c m n p, hconj true, hconj false, by linarith⟩
    ·
      have hp2 : p.val ≠ 2 := by omega
      have hp3 : p.val ≠ 3 := by omega
      obtain ⟨ka1, ka2, _, hka1, hka2⟩ := odd_p_embG_jets hp2 hσi a ha0
      obtain ⟨kb1, kb2, hkb_sum, hkb1, hkb2⟩ := odd_p_embG_jets hp2 hσi b hb0
      obtain ⟨kc1, kc2, hkc_sum, hkc1, hkc2⟩ := odd_p_embG_jets hp2 hσi c hc0
      have hconj : ∀ (e : Bool) (ka kb kc : ℕ),
          JExact (embG (σ (iB e)) (hσiB e) a) ka (if ka = 0 then 0 else (ka : ℝ) - 1) →
          JExact (embG (σ (iB e)) (hσiB e) b) kb (if kb = 0 then 0 else (kb : ℝ) - 1) →
          JExact (embG (σ (iB e)) (hσiB e) c) kc (if kc = 0 then 0 else (kc : ℝ) - 1) →
          LocalPN p (σ w) (σ (A e)) (σ (B e)) (2 * rC n * (n * kc : ℕ) + 2 * rB * (m * kb : ℕ)) := by
        intro e ka kb kc hkaJ hkbJ hkcJ
        simp only [A, B, map_add, map_sub]
        have ha3J := embG_pow_jet (m := l) hkaJ
        have hb5J := embG_pow_jet (m := m) hkbJ
        have hcnJ := embG_pow_jet (m := n) hkcJ
        rw [← map_pow] at ha3J hb5J hcnJ
        rw [← hx_emb e] at hb5J
        rw [← hy_emb e] at hcnJ
        by_cases hkc0 : kc = 0
        · by_cases hkb0 : kb = 0
          · simp only [hkc0, hkb0, mul_zero, Nat.cast_zero, add_zero]
            by_cases hka0 : ka = 0
            · have hdiff : VExact p.val ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) 0 := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ m - c ^ n = -(a ^ l) by linear_combination heqn, map_neg]
                simpa [hka0] using ha3J.val.neg
              have h := localPN_D_unit hp2 hσw (by simpa [hkb0] using hb5J)
                (by simpa [hkc0] using hcnJ) hdiff
              simpa [hp3] using h
            · have hdiff : JExact ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) (l * ka : ℕ) (((l * ka : ℕ) : ℝ) - 1) := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ m - c ^ n = -(a ^ l) by linear_combination heqn, map_neg]
                simp only [hka0, ↓reduceIte] at ha3J; exact ha3J.neg
              have h := localPN_D_away_odd hp2 hσw (m := l * ka) (by nlinarith [show 1 ≤ ka by omega])
                (by simpa [hkc0] using hcnJ) hdiff
              simpa [hp3] using h
          · simp only [hkc0, mul_zero, Nat.cast_zero, zero_add]
            have h := longAny hp2 hσw hm (k:=kb) (by omega)
              (by simp only [hkb0, ↓reduceIte] at hb5J; exact hb5J) (by simpa [hkc0] using hcnJ)
            simpa [hp3] using h
        · have hkb0 : kb = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hbc hkbJ.val hkcJ.val
              ⟨by exact_mod_cast (show 0 < kb by omega), by exact_mod_cast (show 0 < kc by omega)⟩
          simp only [hkb0, mul_zero, Nat.cast_zero, add_zero]
          have hloc := localPN_D_short_odd hp2 hσw hn (m := n * kc) (by nlinarith [show 1 ≤ kc by omega])
            (by simpa [hkb0] using hb5J) (by simp only [hkc0, ↓reduceIte] at hcnJ; exact hcnJ)
          simpa only [hp3, ↓reduceIte, sub_zero] using hloc
      have hT := hconj true ka1 kb1 kc1 (by simpa [iB] using hka1)
        (by simpa [iB] using hkb1) (by simpa [iB] using hkc1)
      have hF := hconj false ka2 kb2 kc2 (by simpa [iB] using hka2)
        (by simpa [iB] using hkb2) (by simpa [iB] using hkc2)
      refine ⟨_, _, hT, hF, ?_⟩
      unfold dTargetG
      simp only [hp2, hp3, ↓reduceIte, sub_zero]
      rw [gN_pow, gN_pow, Nat.factorization_pow, Nat.factorization_pow,
          Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
          ← hkc_sum, ← hkb_sum]
      push_cast; ring_nf; exact le_rfl

end SeptSharp
end
