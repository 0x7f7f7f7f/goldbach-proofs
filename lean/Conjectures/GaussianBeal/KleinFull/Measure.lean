import Conjectures.GaussianBeal.KleinFull.MeasureCharges

/- Adapted from GaussianBeal.CubeFiveFive.Measure and Neighbours.Charts.
   In the quartic direction the square of the base is already rational over
   the Gaussian integers. In particular its dyadic unit jet does not need a
   preliminary change of units of the fifth-power base. -/
noncomputable section

namespace G345D
open SeventeenThreeHighMaster

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical
open PairN

open GaussDSharp (pair_split Estimate)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma two_div_a_or_b4 {a b c : GaussianInt} {m n : ℕ} (hm : 4 ≤ m)
    (hc2 : ¬ 2 ∣ gN c) (heqn : a ^ 3 + b ^ m = c ^ n) :
    (2 ∣ gN a ∧ ¬ 2 ∣ gN b) ∨ (2 ∣ gN b ∧ ¬ 2 ∣ gN a) := by
  have h1i_not_c : ¬ (⟨1, 1⟩ : GaussianInt) ∣ c := mt one_add_i_dvd_iff.mp hc2
  have hodd_pow (z : GaussianInt) (m : ℕ) (h : ¬ 2 ∣ gN z) : ¬ 2 ∣ gN (z ^ m) := by
    rw [gN_pow]
    exact fun hd => h (Nat.prime_two.dvd_of_dvd_pow hd)
  have hc_odd : ¬ 2 ∣ gN (c ^ n) := hodd_pow c n hc2
  by_cases ha2 : 2 ∣ gN a
  · left; refine ⟨ha2, ?_⟩
    intro hb2
    apply hc_odd
    rw [← heqn]
    have h1 := one_add_i_dvd_iff.mpr ha2
    have h2 := one_add_i_dvd_iff.mpr hb2
    exact one_add_i_dvd_iff.mp (dvd_add (dvd_pow h1 (by decide)) (dvd_pow h2 (by omega)))
  · right; refine ⟨?_, ha2⟩
    by_contra hb2
    have hpar (z : GaussianInt) (h : ¬ 2 ∣ gN z) : (z.re - z.im) % 2 = 1 := by
      have hnd : ¬ (2 : ℤ) ∣ (z.re - z.im) := mt two_dvd_gN_iff.mpr h
      omega
    have h1 := hpar (a ^ 3) (hodd_pow a 3 ha2)
    have h2 := hpar (b ^ m) (hodd_pow b m hb2)
    have h3 := hpar (c ^ n) hc_odd
    have hre : (c ^ n).re = (a ^ 3).re + (b ^ m).re := by rw [← heqn]; rfl
    have him : (c ^ n).im = (a ^ 3).im + (b ^ m).im := by rw [← heqn]; rfl
    omega

def rB : ℝ := 0.02484
def rC (_n : ℕ) : ℝ := 0.0628922
def d2 (_n : ℕ) : ℝ := 0
def d3 : ℝ := 9/110

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def dTargetG (b c : GaussianInt) (m n : ℕ) (p : Nat.Primes) : ℝ :=
  rC n * ((gN (c ^ n)).factorization p.val : ℝ) +
  rB * ((gN (b ^ m)).factorization p.val : ℝ) -
    (if p.val = 2 then d2 n else 0) -
    (if p.val = 3 then d3 else 0)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma sum_dTargetG (b c : GaussianInt) (m n : ℕ) :
    HasPrimeSum (dTargetG b c m n)
      (rC n * log (gN (c ^ n) : ℝ) + rB * log (gN (b ^ m) : ℝ) -
        (d2 n) * log 2 - (d3) * log 3) := by
  have h := ((((HasPrimeSum.factorization (gN (c ^ n))).const_mul (rC n)).add
    ((HasPrimeSum.factorization (gN (b ^ m))).const_mul rB)).sub
    (HasPrimeSum.two.const_mul (d2 n))).sub
    (HasPrimeSum.three.const_mul (d3))
  refine h.congr fun p => ?_
  simp [dTargetG, mul_ite]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma localPN_D_unit {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    (hx : JExact (x ^ 2) 0 0) (hy : JExact (y ^ 2) 0 0) (ht : VExact p.val (x ^ 2 - y ^ 2) 0) :
    LocalPN p w (x + y) (x - y) (if p.val = 3 then -9 / 110 else 0) := by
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
    exact GaussCross.cross_three hw hp3 hzu h1z
  · simp only [hp3, ↓reduceIte]
    exact net_unit_pn hw hp3 hzu

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma localPN_D_away_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {m : ℕ} (hm : 3 ≤ m) (hy : JExact (y ^ 2) 0 0)
    (ht : JExact (x ^ 2 - y ^ 2) m ((m : ℝ) - 1)) :
    LocalPN p w (x + y) (x - y) (if p.val = 3 then -9 / 110 else 0) := by
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h2u : VExact p.val (2 : PadicAlgCl p.val) 0 := OrderTriple.two_unit hp2
  have hfar : ∀ {a b : ℝ}, JExact (x + y) a (a - 1) → JExact (x - y) b (b - 1) →
      min a b = 0 → 3 ≤ |a - b| →
      LocalPN p w (x + y) (x - y) (if p.val = 3 then -9 / 110 else 0) := by
    intro a b ha hb hmin hab
    refine localPN_given ha.val hb.val (r := if p.val = 3 then -9 / 110 else 0) ?_ (by simp [hmin])
    intro z hz
    have hzu : JExact (z ^ 3) (a - b) (a - b - 1) := by rw [hz]; exact ha.div_loss hb
    by_cases hp3 : p.val = 3
    · simp only [hp3, ↓reduceIte]
      exact GaussCross.cross_away hw hp3 hzu hab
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
private lemma localPN_D_short_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {n : ℕ} (hn : 5 ≤ n) {m : ℕ} (hmn : n ≤ m) (hx : JExact (x ^ 2) 0 0)
    (hy : JExact (y ^ 2) m ((m : ℝ) - 1)) :
    LocalPN p w (x + y) (x - y) (2 * rC n * m - (if p.val = 3 then d3 else 0)) := by
  have hm : 5 ≤ m := hn.trans hmn
  have hmR : (5 : ℝ) ≤ m := by exact_mod_cast hm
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
  · have hch := GaussDSharp.chart_three_two hw hp3 (b := true) hzb (by linarith)
    rw [show OrderTriple.contact3 true ((m : ℝ) / 2) = (m : ℝ) / 2 - 3 / 2 by
          norm_num [OrderTriple.contact3, OrderTriple.extra]; ring,
        show OrderTriple.extra true = 1 / 2 by rfl] at hch

    simp only [hp3, ↓reduceIte]
    by_cases h : m = 5
    · subst m
      norm_num at hch
      exact hch.net (by norm_num) (by norm_num) (bid_three_one hp3 _) (by norm_num [rC,d3])
    · have h6 : (6:ℝ) ≤ m := by exact_mod_cast (show 6 ≤ m by omega)
      have hbid := bid_short3 (p:=p) (c:=(m:ℝ)/2 - 3/2) (by linarith)
      exact hch.net (by linarith) (by linarith) hbid (by unfold rC d3; linarith)
  · have hch := Neighbours.chart_ordinary hw hp3 (b:=true) hzb (by linarith)
    have hbid := bid_short5 (p:=p) (c:=(m:ℝ)/2) (by linarith)
    simp only [hp3, ↓reduceIte]
    exact hch.net (by linarith) (by linarith) hbid (by unfold rC; linarith)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma localPN_D_long_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {k : ℕ} (hk : 4 ≤ k) (hx : JExact (x ^ 2) (k : ℕ) (((k : ℕ) : ℝ) - 1))
    (hy : JExact (y ^ 2) 0 0) :
    LocalPN p w (x + y) (x - y)
      (2 * rB * (k : ℕ) - (if p.val = 3 then d3 else 0)) := by
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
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
  · simp only [hp3, ↓reduceIte]
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    have hch := GaussDSharp.chart_three_two hw hp3 (b := false) hzb (by linarith)
    rw [show OrderTriple.contact3 false ((k : ℝ) / 2) = (k : ℝ) / 2 - 1 / 2 by
          simp [OrderTriple.contact3, OrderTriple.extra],
        show OrderTriple.extra false = 0 by rfl] at hch
    by_cases hl : k = 4
    · subst k
      norm_num at hch
      exact hch.net (by norm_num) (by norm_num) (bid_three_long hp3 _) (by norm_num [rB,d3])
    have he : (5 : ℝ) ≤ k := by exact_mod_cast (show 5 ≤ k by omega)
    have hbid := bid_long4 (p := p) (c := (k : ℝ) / 2 - 1 / 2) (by linarith)
    exact hch.net (by linarith) (by linarith) hbid (by unfold rB d3; linarith)
  · simp only [hp3, ↓reduceIte]
    have hch := Neighbours.chart_ordinary hw hp3 (b := false) hzb (by linarith)
    have hbid := bid_long4 (p := p) (c := (k : ℝ) / 2) (by linarith)
    exact hch.net (by linarith) (by linarith) hbid (by unfold rB; linarith)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma localPN_D_two_b {p : Nat.Primes} (hp : p.val = 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {j k : ℕ} (hk : 4 ≤ k)
    (hx : JExact (x ^ 2) ((k : ℕ) / 2 : ℝ) ((k : ℕ) / 2 - (if Even j then (1 : ℝ) else 3 / 2)))
    (hy : JExact (y ^ 2) 0 (-1)) :
    LocalPN p w (x + y) (x - y) (rB * (k : ℕ) - 0) := by
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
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
    have hD0 : (0 : ℝ) - D ≤ -1 := by dsimp [D]; split <;> norm_num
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

  by_cases hlo : k ≤ 7
  · have hi : (k : ℝ) ≤ 7 := by exact_mod_cast hlo
    have hzb : JBound (z ^ 3 - 1) 1 (-1/2) := by
      rw [show z^3-1 = (z^3+1)-2 by ring, hzeq]
      exact (hfrac.bound.mono (by linarith : (1:ℝ) ≤ (k:ℝ)/4+1)
          (by dsimp [D]; split <;> linarith : -1/2 ≤ (k:ℝ)/4-D)).sub
        (h2J.bound.mono le_rfl (by norm_num))
    have hc := Neighbours.chart_shallow hw (by omega) hzb (by norm_num) (by norm_num)
    exact hc.net (by norm_num) (by norm_num) (Neighbours.bid2_half hp) (by unfold rB; linarith)
  by_cases hlo' : k ≤ 11
  · have hi : (k : ℝ) ≤ 11 := by exact_mod_cast hlo'
    have hk8 : (8 : ℝ) ≤ k := by exact_mod_cast (show 8 ≤ k by omega)
    have hzb : JBound (z ^ 3 - 1) 1 (0) := by
      rw [show z^3-1 = (z^3+1)-2 by ring, hzeq]
      exact (hfrac.bound.mono (by linarith : (1:ℝ) ≤ (k:ℝ)/4+1)
          (by dsimp [D]; split <;> linarith : 0 ≤ (k:ℝ)/4-D)).sub
        (h2J.bound.mono le_rfl (by norm_num))
    have hc := Neighbours.chart_shallow hw (by omega) hzb (by norm_num) (by norm_num)
    exact hc.net (by norm_num) (by norm_num) (Neighbours.bid2_unit hp) (by unfold rB; linarith)
  by_cases hlo'' : k ≤ 14
  · have hi : (k : ℝ) ≤ 14 := by exact_mod_cast hlo''
    have hk12 : (12 : ℝ) ≤ k := by exact_mod_cast (show 12 ≤ k by omega)
    have hzb : JBound (z ^ 3 - Shape.ε false) 2 (2 - 1) := by
      simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte]
      rw [sub_neg_eq_add, hzeq]
      exact hfrac.bound.mono (by linarith) (by dsimp [D]; split <;> linarith)
    have hc := Neighbours.chart_ordinary hw (by omega) (b:=false) hzb (by norm_num)
    rw [show (2:ℝ)-1=1 by norm_num] at hc
    exact hc.net (by norm_num) (by norm_num) (Neighbours.bid2_long6 hp) (by unfold rB; linarith)
  · have hk2 : (15 : ℝ) ≤ k := by exact_mod_cast (show 15 ≤ k by omega)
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
private lemma localPN_D_two_a {p : Nat.Primes} (hp : p.val = 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {k : ℕ} (hk : 1 ≤ k) (hx : JExact (x ^ 2) 0 0) (hy : JExact (y ^ 2) 0 0)
    (hdiff : JExact (x ^ 2 - y ^ 2) ((3 * k : ℕ) / 2 : ℝ)
      ((3 * k : ℕ) / 2 - (if Even k then (1 : ℝ) else 3 / 2))) :
    LocalPN p w (x + y) (x - y) (-0) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h3k : ((3 * k : ℕ) : ℝ) / 2 = 3 * (k : ℝ) / 2 := by push_cast; ring
  rw [h3k] at hdiff
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have hvx : VExact p.val x 0 := by simpa using hx.val.of_pow (by decide)
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  let r := x / y
  let D : ℝ := if Even k then 1 else 3 / 2
  have hr2_unit : JExact (r ^ 2) 0 0 := by rw [div_pow]; simpa using hx.div hy
  have hrm1_sq : JExact (r ^ 2 - 1) (3 * (k : ℝ) / 2) (3 * (k : ℝ) / 2 - D) := by
    have heq : r ^ 2 - 1 = (x ^ 2 - y ^ 2) / y ^ 2 := by
      dsimp [r]; rw [div_pow, sub_div, div_self hy.val.ne]
    rw [heq]
    have hD0 : (0 : ℝ) - D ≤ 0 := by dsimp [D]; split <;> norm_num
    have h := (show JExact (x ^ 2 - y ^ 2) (3 * (k : ℝ) / 2) (3 * (k : ℝ) / 2 - D) from hdiff).div_loss (hy.mono hD0)
    rwa [sub_zero] at h
  by_cases hk1 : k = 1
  · subst hk1
    have hnotE : ¬ Even (1 : ℕ) := by decide
    have hD1 : D = 3 / 2 := by simp [D, hnotE]
    rw [hD1] at hrm1_sq
    norm_num at hrm1_sq
    have h34 : VExact p.val (r - 1) (3 / 4) ∧ VExact p.val (r + 1) (3 / 4) := by
      have hprod : VExact p.val ((r - 1) * (r + 1)) (3 / 2) := by
        rw [show (r - 1) * (r + 1) = r ^ 2 - 1 by ring]; exact hrm1_sq.val
      obtain ⟨v, hv⟩ := VExact.exists (p := p.val) (left_ne_zero_of_mul hprod.ne)
      have hv_lt : v < 1 := by
        by_contra! hge
        have hb2 : VBound p.val (r + 1) 1 := by
          rw [show r + 1 = (r - 1) + 2 by ring]; exact (hv.bound.mono hge).add h2val.bound
        have := hprod.bound_iff.mp ((hv.bound.mono hge).mul hb2)
        linarith
      have hv2 : VExact p.val (r + 1) v := by
        rw [show r + 1 = (r - 1) + 2 by ring]; exact hv.add_of_lt h2val.bound hv_lt
      have heq := (hv.mul hv2).unique hprod
      have hv34 : v = 3 / 4 := by linarith
      subst hv34; exact ⟨hv, hv2⟩
    have hxy_p : VExact p.val (x + y) (3 / 4) := by
      rw [show x + y = y * (r + 1) by dsimp [r]; field_simp [hvy.ne]]
      simpa using hvy.mul h34.2
    have hxy_m : VExact p.val (x - y) (3 / 4) := by
      rw [show x - y = y * (r - 1) by dsimp [r]; field_simp [hvy.ne]]
      simpa using hvy.mul h34.1

    refine localPN_given hxy_p hxy_m (r := GaussCross.two (-3/2)) ?_ (by
      norm_num [GaussCross.two, GaussCross.w2, GaussCross.r2, GaussCross.f2, GaussCross.j2])
    intro z hz
    have hrJ : JExact r 0 (-1) := by simpa using OrderTriple.root_square hr2_unit
    have h2J : JExact (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).exact h2val
    have hrm1J : JExact (r - 1) (3 / 4) (-1) :=
      (hrJ.bound.sub (JExact.one.bound.mono le_rfl (by norm_num))).exact h34.1
    have hq : JExact (2 / (r - 1)) (1 / 4) (-3 / 2) := by
      have h := h2J.div hrm1J
      rw [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num] at h
      exact h.mono (le_min (by norm_num) (by norm_num))
    have hzu : JExact (z ^ 3) 0 (-3 / 2) := by
      rw [hz, show (x + y) / (x - y) = 1 + 2 / (r - 1) by
        dsimp [r]; field_simp [hxy_m.ne, hvy.ne, h34.1.ne]; ring]
      exact (JExact.one.add_of_lt hq.bound (by norm_num)).mono (by norm_num)
    exact GaussCross.cross_two hw hp hzu (by norm_num)
  · have hk2 : 2 ≤ k := by omega
    have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hD_lt : D + 1 < 3 * (k : ℝ) / 2 := by
      dsimp [D]
      split_ifs with hev
      · linarith
      · have hk2_ne : k ≠ 2 := fun h => hev (h ▸ ⟨1, rfl⟩)
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
        linarith
    have hD1 : 1 ≤ D := by dsimp [D]; split <;> norm_num
    have hpeel : (JExact (r - 1) (3 * (k : ℝ) / 2 - 1) (3 * (k : ℝ) / 2 - 1 - D) ∧ JExact (r + 1) 1 0) ∨
        (JExact (r + 1) (3 * (k : ℝ) / 2 - 1) (3 * (k : ℝ) / 2 - 1 - D) ∧ JExact (r - 1) 1 0) := by
      have haux : ∀ t : PadicAlgCl p.val, JExact (t ^ 2 - 1) (3 * (k : ℝ) / 2) (3 * (k : ℝ) / 2 - D) →
          ‖t - 1‖ ≤ ‖t + 1‖ →
          JExact (t - 1) (3 * (k : ℝ) / 2 - 1) (3 * (k : ℝ) / 2 - 1 - D) ∧ JExact (t + 1) 1 0 := by
        intro t ht hle
        have h2le : ‖(2 : PadicAlgCl p.val)‖ ≤ ‖t + 1‖ := by
          rw [show (2 : PadicAlgCl p.val) = (t + 1) + -(t - 1) by ring]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg, max_eq_left hle])
        have hnear : VBound p.val (t - 1) (3 * (k : ℝ) / 2 - 1) := by
          apply h2val.cancel_left; rw [add_sub_cancel]
          apply ht.val.bound.of_norm_le
          rw [show t ^ 2 - 1 = (t + 1) * (t - 1) by ring, norm_mul, norm_mul (t + 1)]
          exact mul_le_mul_of_nonneg_right h2le (norm_nonneg _)
        have htp : VExact p.val (t + 1) 1 := by
          rw [show t + 1 = 2 + (t - 1) by ring]; exact h2val.add_of_lt hnear (by linarith)
        have htm : VExact p.val (t - 1) (3 * (k : ℝ) / 2 - 1) := by
          have h := ht.val.div htp
          rw [show (t ^ 2 - 1) / (t + 1) = t - 1 by have := htp.ne; field_simp; ring] at h
          exact h
        have hjb := (ht.bound.mono (by linarith : 3 * (k : ℝ) / 2 - D + 1 ≤ 3 * (k : ℝ) / 2)
          (by linarith)).peel_one (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 1 by simpa using h2val)
          le_rfl (hnear.mono (by linarith)) (by linarith)
        have htmJ : JExact (t - 1) (3 * (k : ℝ) / 2 - 1) (3 * (k : ℝ) / 2 - 1 - D) :=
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
        min a b = 1 → |a - b| = 3 * (k : ℝ) / 2 - 2 → LocalPN p w (x + y) (x - y) (-0) := by
      intro a b ha hb hmin hab
      have hxy_p : VExact p.val (x + y) a := by
        rw [show x + y = y * (r + 1) by dsimp [r]; field_simp [hvy.ne]]
        simpa using hvy.mul ha.val
      have hxy_m : VExact p.val (x - y) b := by
        rw [show x - y = y * (r - 1) by dsimp [r]; field_simp [hvy.ne]]
        simpa using hvy.mul hb.val
      refine localPN_given hxy_p hxy_m (r := 19 / 55 * (-2 / 3)) ?_ ?_
      · intro z hz
        have hzu : JExact (z ^ 3) (a - b) (a - b - D) := by
          rw [hz, show (x + y) / (x - y) = (r + 1) / (r - 1) by
            dsimp [r]; field_simp [hvy.ne, hb.val.ne]]
          exact ha.div_loss hb
        refine net_off_pn (p := p) (m := a - b) (D := D) (d := -2 / 3) hw hzu
          (fun h => by omega) ?_ ?_
        · simp [Shape.vd, Shape.wild, Shape.n, hp]; norm_num
        · simp [Shape.vd, Shape.wild, Shape.n, hp, hab]
          dsimp [D]; split_ifs with hev
          · linarith
          · have hk2_ne : k ≠ 2 := fun h => hev (h ▸ ⟨1, rfl⟩)
            have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
            linarith
      · rw [hmin]; norm_num
    rcases hpeel with ⟨hm, hp1⟩ | ⟨hp1, hm⟩
    · exact hfinish (hp1.mono (by linarith)) hm (min_eq_left (by linarith))
        (by rw [abs_of_nonpos (by linarith)]; ring)
    · exact hfinish hp1 (hm.mono (by linarith)) (min_eq_right (by linarith))
        (by rw [abs_of_nonneg (by linarith)]; ring)


section
open OAI.NumberTheory.Beal.Cyclic.Shape OAI.NumberTheory.Beal.Spectral

/- Keep the full valuation from the near root even when the derivative
   estimate only permits peeling at depth 13/4. -/
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma chart19 {p : ℕ} [Fact p.Prime] {w z : PadicAlgCl p}
    (hw : hex.Root w) (hp : p = 2)
    (hz : JBound (z ^ 3 - 1) (19/4) (9/4)) :
    Chart w z (hex.weightLog true) (19/4) (9/4) 0 := by
  have h3 : p ≠ 3 := by omega
  have hu := VExact.one.add_of_lt hz.val (by norm_num)
  rw [add_sub_cancel] at hu
  have huv : VExact p z 0 := by simpa using hu.of_pow (by decide)
  obtain ⟨x,F,M,h,hnear⟩ := Neighbours.near_short hw h3 huv hz.val
  have hwild : hex.wild p = 0 := by simp [wild,n,h3]
  have ht : hex.vd p < 13/4 - hex.wild p := by norm_num [vd,wild,n,h3]
  have hpow : JBound (z^hex.n - x^hex.n) (13/4) (13/4-1) := by
    rw [h.pow]
    change JBound (z^3-1) (13/4) (13/4-1)
    exact hz.mono (by norm_num) (by norm_num)
  have hx := hpow.peel (exact_target h.pow) (hex.val_n p) (hex.wild_le p)
    (hnear.mono (by rw [hwild]; norm_num)) (by rw [hwild]; norm_num)
  have hme : VExact p M 0 := by simpa [vf,vd,wild,n,h3] using h.content.jet.val
  have he := h.pivot_err hw hx
  have hpiv := hme.add_of_lt he.val (by rw [hwild]; norm_num)
  rw [add_sub_cancel] at hpiv
  have hcross : VBound p (F.cross (hex.row w z)) (19/4) := by
    apply hme.cancel_left
    rw [zero_add,h.cross_eq]
    exact (hw.val_det.bound.mul hnear).mono (by simp [vd,wild,n,h3])
  have hs := h.slope hw hx ht
  have hval : VBound p (F.slope (hex.row w z)) (19/4) := by
    rw [Flag.slope]
    simpa using hcross.div hpiv
  rw [← h.penalty]
  apply Neighbours.chart huv le_rfl (by norm_num) hpiv
  exact (hs.tighten hval).mono le_rfl (by norm_num [depth,vf,vd,wild,n,h3])
end

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma localPN_D_two_c {p : Nat.Primes} (hp : p.val = 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {n : ℕ} (hn : n = 5) {m : ℕ} (hmn : m = 5 ∨ m = 10 ∨ m = 15 ∨ 20 ≤ m)
    {D : ℝ} (hD : 1 ≤ D) (hDu : D ≤ 3/2) (h10 : m = 10 → D = 1)
    (hx : JExact (x ^ 2) 0 (-1))
    (hy : JExact (y ^ 2) ((m:ℝ) / 2) ((m:ℝ) / 2 - D)) :
    LocalPN p w (x + y) (x - y) (rC n * (m:ℝ) - d2 n) := by
  have hm : 5 ≤ m := by omega
  have hmR : (5:ℝ) ≤ m := by exact_mod_cast hm
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have hvx : VExact p.val x 0 := by simpa using hx.val.of_pow (by decide)
  have hvy : VExact p.val y ((m:ℝ) / 4) := by
    have h := hy.val.of_pow (by decide : 2 ≠ 0)
    rwa [Nat.cast_ofNat, div_div, show (2:ℝ)*2 = 4 by norm_num] at h
  have ha : VExact p.val (x + y) 0 := hvx.add_of_lt hvy.bound (by linarith)
  have hb : VExact p.val (x - y) 0 := hvx.sub_of_lt hvy.bound (by linarith)
  have hr2 : JExact ((y / x)^2) ((m:ℝ) / 2) ((m:ℝ) / 2 - D) := by
    rw [div_pow]
    have h := hy.div_loss (hx.mono (show (0:ℝ)-D ≤ -1 by linarith))
    rwa [sub_zero] at h
  have hr : JExact (y / x) ((m:ℝ) / 4) ((m:ℝ) / 4 - D - 1) := by
    have h := hr2.of_pow (show VExact p.val ((2:ℕ) : PadicAlgCl p.val) 1 by simpa using h2val)
    rwa [Nat.cast_ofNat, div_div, show (2:ℝ)*2 = 4 by norm_num] at h
  have h2J : JExact (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).exact h2val
  have h2r : JExact (2 * (y / x)) ((m:ℝ) / 4 + 1) ((m:ℝ) / 4 - D) := by
    have h := h2J.mul hr
    rw [show (1:ℝ) + (m:ℝ)/4 = (m:ℝ)/4 + 1 by ring] at h
    exact h.mono (le_min (by linarith) (by linarith))
  have hden : JExact (1 - y / x) 0 (min 0 ((m:ℝ)/4 - D - 1)) :=
    JExact.one.sub_of_lt hr.bound (by linarith)
  have hfrac : JExact (2 * (y / x) / (1 - y / x)) ((m:ℝ)/4 + 1) ((m:ℝ)/4 - D) := by
    have h := h2r.div hden
    simp only [sub_zero, neg_zero, zero_add] at h
    have hmin : -D - 1 ≤ min 0 ((m:ℝ)/4 - D - 1) :=
      le_min (by linarith) (by linarith)
    exact h.mono (le_min (by linarith) le_rfl)
  apply localPN_zeros ha hb
  intro z hz

  have he : z ^ 3 - 1 = 2 * (y / x) / (1 - y / x) := by
    rw [hz]
    have h1ne : 1 - y / x ≠ 0 := hden.val.ne
    field_simp [hb.ne, hvx.ne, h1ne]; ring
  rcases hmn with hm5 | hm10 | hm15 | hm20
  · have h5 : (m:ℝ) = 5 := by exact_mod_cast hm5
    have hzb : JBound (z ^ 3 - 1) (9/4) (-1/4) := by
      rw [he]
      exact hfrac.bound.mono (by linarith) (by linarith)
    have hc := Neighbours.chart_shallow hw (by omega) hzb (by norm_num) (by norm_num)
    exact hc.net (by norm_num) (by norm_num) (bid2_k5 hp)
      (by unfold rC d2; linarith)
  · have hd := h10 hm10
    have h10R : (m:ℝ) = 10 := by exact_mod_cast hm10
    have hzb : JBound (z ^ 3 - 1) (5/2) (5/2-1) := by
      rw [he]
      exact hfrac.bound.mono (by linarith) (by linarith)
    have hc := Neighbours.chart_ordinary hw (by omega) (b:=true) hzb (by norm_num)
    exact hc.net (by norm_num) (by norm_num) (bid_short5 le_rfl)
      (by unfold rC d2; linarith)
  · have h15 : (m:ℝ) = 15 := by exact_mod_cast hm15
    have hzb : JBound (z ^ 3 - 1) (19/4) (9/4) := by
      rw [he]
      exact hfrac.bound.mono (by linarith) (by linarith)
    have hc := chart19 hw hp hzb
    exact hc.net (by norm_num) (by norm_num) bid_short19 (by unfold rC d2; linarith)
  · have h20 : (20:ℝ) ≤ m := by exact_mod_cast hm20
    let t := (m:ℝ)/4 - 1/2
    have hzb : JBound (z ^ 3 - 1) t (t - 1) := by
      rw [he]
      exact hfrac.bound.mono (by dsimp [t]; linarith) (by dsimp [t]; linarith)
    have hc := Neighbours.chart_ordinary hw (by omega) (b:=true) hzb (by dsimp [t]; linarith)
    have ht : 4 ≤ t := by dsimp [t]; linarith
    exact hc.net (by linarith) (by linarith) (bid_short8 ht)
      (by unfold rC d2; dsimp [t]; linarith)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma ineq_D {a b c : GaussianInt} {m n : ℕ} (em : m = 4) (en : n = 5)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (_hab : IsCoprime a b) (_hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a ^ 3 + b ^ m = c ^ n)
    (hno_neg : ∀ (i : Qbar) (hi : i ^ 2 = -1),
      ¬ ∃ r : ℚ, r < 0 ∧ embG i hi (b ^ m) = (r : Qbar) * embG i hi (c ^ n)) :
    rC n * log (gN (c ^ n) : ℝ) + rB * log (gN (b ^ m) : ℝ) -
      (d2 n) * log 2 - d3 * log 3 ≤
      log 2 / 2 + log (Real.sqrt (gN (b ^ m) : ℝ) + Real.sqrt (gN (c ^ n) : ℝ)) / 6 +
        log 3 / 4 - 0.3028927 := by
  have hm : 4 ≤ m := em.ge
  have hn : 5 ≤ n := en.ge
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
      rw [hx e, hy e, ← map_sub, show b ^ m - c ^ n = -(a ^ 3) by linear_combination heqn]
      exact embG_ne_zero _ _ (neg_ne_zero.mpr (pow_ne_zero 3 ha0))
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
      by_cases hc2 : ¬ 2 ∣ gN c
      · have hfac_cn : (gN (c ^ n)).factorization p.val = 0 := by
          rw [hp2, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              Nat.factorization_eq_zero_of_not_dvd hc2, mul_zero]
        have hconj : ∀ e : Bool, LocalPN p (σ w) (σ (A e)) (σ (B e)) (dTargetG b c m n p) := by
          intro e
          simp only [A, B, map_add, map_sub]
          rcases two_div_a_or_b4 hm hc2 heqn with ⟨ha2, hb_nd⟩ | ⟨hb2, _⟩
          · have hbmJ : JExact ((σ (x e)) ^ 2) 0 0 := by
              rw [hx_emb e, em, show b^4 = (b^2)^2 by ring]
              apply embG_two_unit_sq hp2 (hσiB e)
              rw [gN_pow]
              exact fun h => hb_nd (Nat.prime_two.dvd_of_dvd_pow h)
            have hdiffJ : JExact ((σ (x e)) ^ 2 - (σ (y e)) ^ 2)
                ((3 * (gN a).factorization 2 : ℕ) / 2 : ℝ)
                ((3 * (gN a).factorization 2 : ℕ) / 2 -
                  (if Even ((gN a).factorization 2) then (1 : ℝ) else 3 / 2)) := by
              rw [hx_emb e, hy_emb e, ← map_sub,
                  show b ^ m - c ^ n = -(a ^ 3) by linear_combination heqn, map_neg]
              exact (embG_two_pow_jet hp2 (hσiB e) a ha0 (by decide) ha2).neg
            have hk_pos : 1 ≤ (gN a).factorization 2 :=
              Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr ha0).ne' ha2
            have h3 : (3:ℝ)/2 ≤ ((3 * (gN a).factorization 2 : ℕ) : ℝ)/2 := by
              have hh : (3:ℝ) ≤ ((3 * (gN a).factorization 2 : ℕ) : ℝ) := by
                exact_mod_cast (show 3 ≤ 3 * (gN a).factorization 2 by omega)
              linarith
            have hcnJ : JExact ((σ (y e)) ^ 2) 0 0 := by
              have ht := hbmJ.sub_of_lt hdiffJ.bound (by linarith)
              rw [sub_sub_cancel] at ht
              exact ht.mono (le_min le_rfl (by split <;> linarith))
            have hfac_bm : (gN (b ^ m)).factorization p.val = 0 := by
              rw [hp2, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                  Nat.factorization_eq_zero_of_not_dvd hb_nd, mul_zero]
            have hdT : dTargetG b c m n p = -d2 n := by
              unfold dTargetG
              rw [hfac_cn, hfac_bm]
              simp only [hp2, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]; norm_num
            rw [hdT]
            exact localPN_D_two_a hp2 hσw hk_pos hbmJ hcnJ hdiffJ
          · have hbmJ : JExact ((σ (x e)) ^ 2) ((m * (gN b).factorization 2 : ℕ) / 2 : ℝ)
                ((m * (gN b).factorization 2 : ℕ) / 2 -
                  (if Even ((gN b).factorization 2) then (1 : ℝ) else 3 / 2)) := by
              rw [hx_emb e]; exact embG_two_pow_jet hp2 (hσiB e) b hb0 (by omega) hb2
            have hk_pos : 1 ≤ (gN b).factorization 2 :=
              Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr hb0).ne' hb2
            have hfac_bm : (gN (b ^ m)).factorization p.val = m * (gN b).factorization 2 := by
              rw [hp2, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            have hdT : dTargetG b c m n p = rB * (m * (gN b).factorization 2 : ℕ) - d2 n := by
              unfold dTargetG
              rw [hfac_cn, hfac_bm]
              simp only [hp2, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]; ring
            rw [hdT]
            have hcnJ : JExact ((σ (y e)) ^ 2) 0 (-1) := by
              rw [hy_emb e]
              apply embG_two_unit_rough hp2 (hσiB e)
              rw [gN_pow]
              exact fun h => hc2 (Nat.prime_two.dvd_of_dvd_pow h)
            exact localPN_D_two_b hp2 hσw (j := (gN b).factorization 2) (k := m * (gN b).factorization 2) (by nlinarith) hbmJ hcnJ
        exact ⟨dTargetG b c m n p, dTargetG b c m n p, hconj true, hconj false, by linarith⟩
      · have hc2 : 2 ∣ gN c := not_not.mp hc2
        have hb_nd := not_two_dvd_both hbc.symm hc2
        have hbmnd : ¬2 ∣ gN (b^m) := by
          rw [gN_pow]
          exact fun hd => hb_nd (Nat.prime_two.dvd_of_dvd_pow hd)
        have hk : 1 ≤ (gN c).factorization 2 :=
          Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr hc0).ne' hc2
        have hprod : n * (gN c).factorization 2 = 5 ∨ n * (gN c).factorization 2 = 10 ∨ n * (gN c).factorization 2 = 15 ∨ 20 ≤ n * (gN c).factorization 2 := by rw [en]; omega
        have hfac_cn : (gN (c ^ n)).factorization p.val = n * (gN c).factorization 2 := by
          rw [hp2, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have hfac_bm : (gN (b ^ m)).factorization p.val = 0 := by
          rw [hp2, Nat.factorization_eq_zero_of_not_dvd hbmnd]
        have hdT : dTargetG b c m n p = rC n * (n * (gN c).factorization 2 : ℕ) - d2 n := by
          unfold dTargetG
          rw [hfac_cn, hfac_bm]
          simp [hp2]
        have hconj : ∀ e : Bool, LocalPN p (σ w) (σ (A e)) (σ (B e)) (dTargetG b c m n p) := by
          intro e
          simp only [A, B, map_add, map_sub]
          let D : ℝ := if Even ((gN c).factorization 2) then 1 else 3/2
          have hD1 : 1 ≤ D := by unfold D; split <;> norm_num
          have hDu : D ≤ 3/2 := by unfold D; split <;> norm_num
          have hD10 : n * (gN c).factorization 2 = 10 → D = 1 := by
            intro H
            rw [en] at H
            have hh : (gN c).factorization 2 = 2 := by omega
            unfold D; rw [hh, if_pos (show Even (2:ℕ) from ⟨1,rfl⟩)]
          have hcnJ : JExact ((σ (y e)) ^ 2) ((n * (gN c).factorization 2 : ℕ) / 2 : ℝ)
              ((n * (gN c).factorization 2 : ℕ) / 2 - D) := by
            rw [hy_emb e]
            exact embG_two_pow_jet hp2 (hσiB e) c hc0 (m:=n) (by omega) hc2
          have hbmJ : JExact ((σ (x e)) ^ 2) 0 (-1) := by
            rw [hx_emb e]
            exact embG_two_unit_rough hp2 (hσiB e) hbmnd
          rw [hdT]
          exact localPN_D_two_c hp2 hσw en hprod hD1 hDu hD10 hbmJ hcnJ
        exact ⟨dTargetG b c m n p, dTargetG b c m n p, hconj true, hconj false, by linarith⟩
    ·
      have hconj : ∀ e : Bool, LocalPN p (σ w) (σ (A e)) (σ (B e)) (dTargetG b c m n p) := by
        intro e
        simp only [A, B, map_add, map_sub]
        obtain ⟨ka, _, hkaJ⟩ := embG_three_jet hp3 (hσiB e) a ha0
        obtain ⟨kb, hkb_eq, hkbJ⟩ := embG_three_jet hp3 (hσiB e) b hb0
        obtain ⟨kc, hkc_eq, hkcJ⟩ := embG_three_jet hp3 (hσiB e) c hc0
        have ha3J := embG_pow_jet (m := 3) hkaJ
        have hbmJ := embG_pow_jet (m := m) hkbJ
        have hcnJ := embG_pow_jet (m := n) hkcJ
        rw [← map_pow] at ha3J hbmJ hcnJ
        rw [← hx_emb e] at hbmJ
        rw [← hy_emb e] at hcnJ
        have hfac_cn : (gN (c ^ n)).factorization p.val = 2 * (n * kc) := by
          rw [hp3, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ← hkc_eq]; ring
        have hfac_bm : (gN (b ^ m)).factorization p.val = 2 * (m * kb) := by
          rw [hp3, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ← hkb_eq]; ring
        have hdT : dTargetG b c m n p =
            2 * rC n * (n * kc : ℕ) + 2 * rB * (m * kb : ℕ) - d3 := by
          unfold dTargetG
          rw [hfac_cn, hfac_bm]
          simp only [hp3, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
          push_cast; ring
        by_cases hkc0 : kc = 0
        · by_cases hkb0 : kb = 0
          · rw [hdT, hkc0, hkb0]
            have hle : 2 * rC n * ((n * 0 : ℕ) : ℝ) + 2 * rB * ((m * 0 : ℕ) : ℝ) - d3 ≤
                -9 / 110 := by norm_num [d3]
            by_cases hka0 : ka = 0
            · have hdiff : VExact p.val ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) 0 := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ m - c ^ n = -(a ^ 3) by linear_combination heqn, map_neg]
                simpa [hka0] using ha3J.val.neg
              have h := localPN_D_unit (by omega) hσw (by simpa [hkb0] using hbmJ)
                (by simpa [hkc0] using hcnJ) hdiff
              simp only [hp3, ↓reduceIte] at h
              exact h.mono hle
            · have hdiff : JExact ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) (3 * ka : ℕ) (((3 * ka : ℕ) : ℝ) - 1) := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ m - c ^ n = -(a ^ 3) by linear_combination heqn, map_neg]
                simp only [hka0, ↓reduceIte] at ha3J; exact ha3J.neg
              have h := localPN_D_away_odd (by omega) hσw (m := 3 * ka) (by omega)
                (by simpa [hkc0] using hcnJ) hdiff
              simp only [hp3, ↓reduceIte] at h
              exact h.mono hle
          · have hloc := localPN_D_long_odd (by omega) hσw (k := m * kb) (by nlinarith [show 1 ≤ kb by omega])
              (by simp only [hkb0, ↓reduceIte] at hbmJ; exact hbmJ) (by simpa [hkc0] using hcnJ)
            refine hloc.mono ?_
            rw [hdT, hkc0]; simp only [mul_zero, Nat.cast_zero, zero_add]
            simp only [hp3, ↓reduceIte] <;> linarith
        · have hkb0 : kb = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hbc hkbJ.val hkcJ.val
              ⟨by exact_mod_cast (show 0 < kb by omega), by exact_mod_cast (show 0 < kc by omega)⟩
          have hloc := localPN_D_short_odd (by omega) hσw hn (m := n * kc) (by nlinarith [show 1 ≤ kc by omega])
            (by simpa [hkb0] using hbmJ) (by simp only [hkc0, ↓reduceIte] at hcnJ; exact hcnJ)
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
        have ha3J := embG_pow_jet (m := 3) hkaJ
        have hbmJ := embG_pow_jet (m := m) hkbJ
        have hcnJ := embG_pow_jet (m := n) hkcJ
        rw [← map_pow] at ha3J hbmJ hcnJ
        rw [← hx_emb e] at hbmJ
        rw [← hy_emb e] at hcnJ
        by_cases hkc0 : kc = 0
        · by_cases hkb0 : kb = 0
          · simp only [hkc0, hkb0, mul_zero, Nat.cast_zero, add_zero]
            by_cases hka0 : ka = 0
            · have hdiff : VExact p.val ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) 0 := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ m - c ^ n = -(a ^ 3) by linear_combination heqn, map_neg]
                simpa [hka0] using ha3J.val.neg
              have h := localPN_D_unit hp2 hσw (by simpa [hkb0] using hbmJ)
                (by simpa [hkc0] using hcnJ) hdiff
              simpa [hp3] using h
            · have hdiff : JExact ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) (3 * ka : ℕ) (((3 * ka : ℕ) : ℝ) - 1) := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ m - c ^ n = -(a ^ 3) by linear_combination heqn, map_neg]
                simp only [hka0, ↓reduceIte] at ha3J; exact ha3J.neg
              have h := localPN_D_away_odd hp2 hσw (m := 3 * ka) (by omega)
                (by simpa [hkc0] using hcnJ) hdiff
              simpa [hp3] using h
          · simp only [hkc0, mul_zero, Nat.cast_zero, zero_add]
            have h := localPN_D_long_odd hp2 hσw (k := m * kb) (by nlinarith [show 1 ≤ kb by omega])
              (by simp only [hkb0, ↓reduceIte] at hbmJ; exact hbmJ) (by simpa [hkc0] using hcnJ)
            simpa [hp3] using h
        · have hkb0 : kb = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hbc hkbJ.val hkcJ.val
              ⟨by exact_mod_cast (show 0 < kb by omega), by exact_mod_cast (show 0 < kc by omega)⟩
          simp only [hkb0, mul_zero, Nat.cast_zero, add_zero]
          have hloc := localPN_D_short_odd hp2 hσw hn (m := n * kc) (by nlinarith [show 1 ≤ kc by omega])
            (by simpa [hkb0] using hbmJ) (by simp only [hkc0, ↓reduceIte] at hcnJ; exact hcnJ)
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

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem measured (a b c : GaussianInt) (m n : ℕ) (em : m = 4) (en : n = 5)
    (ha : 2 ≤ gN a) (hb : 2 ≤ gN b) (hc : 2 ≤ gN c)
    (hab : IsCoprime a b) (hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a ^ 3 + b ^ m = c ^ n)
    (hno_neg : ∀ (i : Qbar) (hi : i ^ 2 = -1),
      ¬ ∃ r : ℚ, r < 0 ∧ embG i hi (b ^ m) = (r : Qbar) * embG i hi (c ^ n)) :
    Estimate rB (rC n) (d2 n) d3 (↑(gN b ^ m : ℕ)) (↑(gN c ^ n : ℕ)) := by
  have ha0 : a ≠ 0 := gN_pos_iff.mp (by omega)
  have hb0 : b ≠ 0 := gN_pos_iff.mp (by omega)
  have hc0 : c ≠ 0 := gN_pos_iff.mp (by omega)
  have h := ineq_D em en ha0 hb0 hc0 hab hac hbc heqn hno_neg
  unfold Estimate
  rw [gN_pow, gN_pow] at h
  exact h

end G345D
end
