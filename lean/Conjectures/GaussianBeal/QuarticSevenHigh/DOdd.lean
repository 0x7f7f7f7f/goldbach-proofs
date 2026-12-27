import Conjectures.GaussianBeal.QuarticSevenHigh.DCharges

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

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma two_div_one {a b c : GaussianInt} {l m n : ℕ} (hl : 3 ≤ l) (hm : 3 ≤ m)
    (hc2 : ¬ 2 ∣ gN c) (heqn : a ^ l + b ^ m = c ^ n) :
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
    exact one_add_i_dvd_iff.mp (dvd_add (dvd_pow h1 (by omega)) (dvd_pow h2 (by omega)))
  · right; refine ⟨?_, ha2⟩
    by_contra hb2
    have hpar (z : GaussianInt) (h : ¬ 2 ∣ gN z) : (z.re - z.im) % 2 = 1 := by
      have hnd : ¬ (2 : ℤ) ∣ (z.re - z.im) := mt two_dvd_gN_iff.mpr h
      omega
    have h1 := hpar (a ^ l) (hodd_pow a l ha2)
    have h2 := hpar (b ^ m) (hodd_pow b m hb2)
    have h3 := hpar (c ^ n) hc_odd
    have hre : (c ^ n).re = (a ^ l).re + (b ^ m).re := by rw [← heqn]; rfl
    have him : (c ^ n).im = (a ^ l).im + (b ^ m).im := by rw [← heqn]; rfl
    omega

def rB (m : ℕ) : ℝ := if m = 3 then 0.01718 else 0.02484
def rC (_n : ℕ) : ℝ := 0.0702175
def d2 (_n : ℕ) : ℝ := -0.036
def d3 : ℝ := 9/110

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def dTargetG (b c : GaussianInt) (m n : ℕ) (p : Nat.Primes) : ℝ :=
  rC n * ((gN (c ^ n)).factorization p.val : ℝ) +
  rB m * ((gN (b ^ m)).factorization p.val : ℝ) -
    (if p.val = 2 then d2 n else 0) -
    (if p.val = 3 then d3 else 0)
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma sum_dTargetG (b c : GaussianInt) (m n : ℕ) :
    HasPrimeSum (dTargetG b c m n)
      (rC n * log (gN (c ^ n) : ℝ) + rB m * log (gN (b ^ m) : ℝ) -
        (d2 n) * log 2 - (d3) * log 3) := by
  have h := ((((HasPrimeSum.factorization (gN (c ^ n))).const_mul (rC n)).add
    ((HasPrimeSum.factorization (gN (b ^ m))).const_mul (rB m))).sub
    (HasPrimeSum.two.const_mul (d2 n))).sub
    (HasPrimeSum.three.const_mul (d3))
  refine h.congr fun p => ?_
  simp [dTargetG, mul_ite]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma localPN_D_unit {p : Nat.Primes} (hp2 : p.val ≠ 2)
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
lemma localPN_D_away_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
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
lemma localPN_D_short_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {n : ℕ} (hn : 7 ≤ n) {m : ℕ} (hmn : n ≤ m) (hx : JExact (x ^ 2) 0 0)
    (hy : JExact (y ^ 2) m ((m : ℝ) - 1)) :
    LocalPN p w (x + y) (x - y) (2 * rC n * m - (if p.val = 3 then d3 else 0)) := by
  have hm : 7 ≤ m := hn.trans hmn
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
  · have hch := GaussDSharp.chart_three_two hw hp3 (b := true) hzb (by linarith)
    rw [show OrderTriple.contact3 true ((m : ℝ) / 2) = (m : ℝ) / 2 - 3 / 2 by
          norm_num [OrderTriple.contact3, OrderTriple.extra]; ring,
        show OrderTriple.extra true = 1 / 2 by rfl] at hch

    simp only [hp3, ↓reduceIte]
    have hbid := bid_short3 (p:=p) (c:=(m:ℝ)/2 - 3/2) (by linarith)
    exact hch.net (by linarith) (by linarith) hbid (by unfold rC d3; linarith)
  · have hch := Neighbours.chart_ordinary hw hp3 (b:=true) hzb (by linarith)
    have hbid := bid_short_seven (p:=p) (c:=(m:ℝ)/2) (by linarith)
    simp only [hp3, ↓reduceIte]
    exact hch.net (by linarith) (by linarith) hbid (by unfold rC; linarith)

section
open OAI.NumberTheory.Beal.Cyclic.Shape OAI.NumberTheory.Beal.Spectral

/- At the long endpoint the comparison of the depth with vd need
   only be weak, because vf is strictly smaller than vd. -/
set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma chart_long_endpoint {p : ℕ} [Fact p.Prime] {w z : PadicAlgCl p}
    (hw : hex.Root w) (hp : p = 3)
    (hz : JBound (z ^ 3 - ε false) (3/2) (3/2-1)) :
    Chart w z (hex.weightLog false) 1 0 0 := by
  obtain ⟨x,F,M,h,hx⟩ := exists_near_target hw (b:=false) hz
    (by norm_num [wild,n,hp])
  have hδ : hex.vd p ≤ 3/2 - hex.wild p := by norm_num [vd,wild,n,hp]
  have ht : hex.vf p false < 3/2 - hex.wild p := by
    norm_num [vf,vd,wild,n,hp]
  have hpos : 0 < 3/2 - hex.wild p := by norm_num [wild,n,hp]
  have he := h.pivot_err hw hx
  have hm := h.content
  have hpiv := hm.jet.val.add_of_lt he.val ht
  have hu := (exact_target h.pow).val.add_of_lt hx.val hpos
  rw [add_sub_cancel] at hpiv hu
  have hd : JExact (M * F.pivot (hex.row w z)) (2*hex.vf p false) (2*hex.vf p false-1) := by
    rw [show M * F.pivot (hex.row w z) =
        M^2 + M * (F.pivot (hex.row w z) - M) by ring]
    exact (hm.sq.add_of_lt (hm.jet.bound.mul he) (by linarith)).mono
      (le_min le_rfl (le_min (by linarith) (by linarith)))
  have hs : JBound (F.slope (hex.row w z)) (hex.depth p false (3/2))
      (hex.depth p false (3/2)-1) := by
    rw [Flag.slope, ← mul_div_mul_left _ _ hm.jet.val.ne, h.cross_eq, mul_comm (hex.det w)]
    exact (hx.mul_loss hw.jet_det.bound).div_loss hd
  rw [← h.penalty]
  have hc := Neighbours.chart hu le_rfl
    (by norm_num [depth,vf,vd,wild,n,hp] : 0 ≤ hex.depth p false (3/2)) hpiv hs
  norm_num [depth,vf,vd,wild,n,hp] at hc
  exact hc
end

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma localPN_D_long_odd {p : Nat.Primes} (hp2 : p.val ≠ 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {m k : ℕ} (hm : 3 ≤ m) (hk : m ≤ k) (hx : JExact (x ^ 2) (k : ℕ) (((k : ℕ) : ℝ) - 1))
    (hy : JExact (y ^ 2) 0 0) :
    LocalPN p w (x + y) (x - y)
      (2 * rB m * (k : ℕ) - (if p.val = 3 then d3 else 0)) := by
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hm.trans hk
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
  by_cases low : k = 3
  · have hm3 : m = 3 := by omega
    subst k
    norm_num at hzb
    by_cases hp3 : p.val = 3
    · have hch := chart_long_endpoint hw hp3
        (hzb.mono le_rfl (by norm_num : (3:ℝ)/2-1 ≤ 1/2))
      exact hch.net (by norm_num) (by norm_num) (bid_three_one hp3 _)
        (by norm_num [hp3, hm3, rB, d3])
    · have hzt : JBound (z ^ 3 - Shape.ε false) (3/2) (3/2-1) :=
        hzb.mono le_rfl (by norm_num)
      have hch := Neighbours.chart_ordinary hw hp3 (b:=false) hzt (by norm_num)
      norm_num at hch
      exact hch.net (by norm_num) (by norm_num) bid_long3 (by norm_num [hp3, hm3, rB])
  have h4 : (4:ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
  have hrate : 2*rB m*(k:ℝ) ≤ 2*0.02484*(k:ℝ) := by
    unfold rB; split <;> linarith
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
      exact hch.net (by norm_num) (by norm_num) (bid_three_long hp3 _) (by norm_num [d3]; norm_num at hrate; linarith)
    have he : (5 : ℝ) ≤ k := by exact_mod_cast (show 5 ≤ k by omega)
    have hbid := bid_long4 (p := p) (c := (k : ℝ) / 2 - 1 / 2) (by linarith)
    exact hch.net (by linarith) (by linarith) hbid (by unfold d3; linarith)
  · simp only [hp3, ↓reduceIte]
    have hch := Neighbours.chart_ordinary hw hp3 (b := false) hzb (by linarith)
    have hbid := bid_long4 (p := p) (c := (k : ℝ) / 2) (by linarith)
    exact hch.net (by linarith) (by linarith) hbid (by linarith)

end G347D
end
