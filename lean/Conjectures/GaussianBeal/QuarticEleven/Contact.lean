import Conjectures.GaussianBeal.QuarticSevenHigh.DEven

-- Adapted to exponent eleven from rtchou67, GaussianBeal.QuarticSevenHigh.DOdd.

/- Odd places of the two quadratic comparisons. At three the cubic
   endpoint has full long contact, since the content of its pivot is zero. -/
noncomputable section

namespace G347D
open SeventeenThreeHighMaster

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical
open PairN

open GaussDSharp (pair_split Estimate)

def rCEleven (_n : ℕ) : ℝ := 0.07286
def d2Eleven (c : GaussianInt) : ℝ := if 2 ∣ gN c then 0.18 else -0.036


set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def dTargetGEleven (b c : GaussianInt) (m n : ℕ) (p : Nat.Primes) : ℝ :=
  rCEleven n * ((gN (c ^ n)).factorization p.val : ℝ) +
  rB m * ((gN (b ^ m)).factorization p.val : ℝ) -
    (if p.val = 2 then d2Eleven c else 0) -
    (if p.val = 3 then d3 else 0)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma sum_dTargetGEleven (b c : GaussianInt) (m n : ℕ) :
    HasPrimeSum (dTargetGEleven b c m n)
      (rCEleven n * log (gN (c ^ n) : ℝ) + rB m * log (gN (b ^ m) : ℝ) -
        (d2Eleven c) * log 2 - (d3) * log 3) := by
  have h := ((((HasPrimeSum.factorization (gN (c ^ n))).const_mul (rCEleven n)).add
    ((HasPrimeSum.factorization (gN (b ^ m))).const_mul (rB m))).sub
    (HasPrimeSum.two.const_mul (d2Eleven c))).sub
    (HasPrimeSum.three.const_mul (d3))
  refine h.congr fun p => ?_
  simp [dTargetGEleven, mul_ite]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma localPN_D_short_oddEleven {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {n : ℕ} (hn : 11 ≤ n) {m : ℕ} (hmn : n ≤ m) (hx : JExact (x ^ 2) 0 0)
    (hy : JExact (y ^ 2) m ((m : ℝ) - 1)) :
    LocalPN p w (x + y) (x - y) (2 * rCEleven n * m - (if p.val = 3 then d3 else 0)) := by
  have hm : 11 ≤ m := hn.trans hmn
  have hmR : (11 : ℝ) ≤ m := by exact_mod_cast hm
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
    have hbid := bid_short3 (p:=p) (c:=(m:ℝ)/2 - 3/2) (by linarith)
    exact hch.net (by linarith) (by linarith) hbid (by unfold rCEleven d3; linarith)
  · have hch := Neighbours.chart_ordinary hw hp3 (b:=true) hzb (by linarith)
    have hbid := bid_short_seven (p:=p) (c:=(m:ℝ)/2) (by linarith)
    simp only [hp3, ↓reduceIte]
    exact hch.net (by linarith) (by linarith) hbid (by unfold rCEleven; linarith)


end G347D
end
