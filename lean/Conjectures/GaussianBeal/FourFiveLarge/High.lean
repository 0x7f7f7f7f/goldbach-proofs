import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.DyadicPayments
import Conjectures.GaussianBeal.FourFiveLarge.Common

/-
Dyadic terms of order k at least eight allow two successive
square-root steps. The rotated charts have effective order k/2 - 5/2.
Below k = 15 we use the dyadic estimate at 3/2, and above that
threshold we use the linear estimate valid from order five.
-/

noncomputable section

namespace G45Large
open GaussCross (cross_two cross_three cross_away two w2 j2 f2 r2)
open SeventeenThreeHighMaster

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma orbitHigh {p : Nat.Primes} (hp : p.val = 2)
    {w i r : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    {k : ℕ} (hk : 8 ≤ k) (h1mr4 : JExact (r ^ 4 - 1) ((k : ℝ) / 2) ((k : ℝ) / 2 - 3/2)) :
    orbitPN (p := p) w i r (4 * (0.0534 * k - 17/44)) := by
  let D : ℝ := 3 / 2
  have hkR : (8 : ℝ) ≤ k := by exact_mod_cast hk
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have hpeel : ∀ {s : PadicAlgCl p.val} {m : ℝ},
      JExact (s ^ 2 - 1) m (m - D) → D + 1 < m →
      (JExact (s - 1) (m - 1) (m - 1 - D) ∧ JExact (s + 1) 1 0) ∨
      (JExact (s + 1) (m - 1) (m - 1 - D) ∧ JExact (s - 1) 1 0) := by
    intro s m hs hm
    have hD1 : 1 ≤ D := by dsimp [D]; norm_num
    have haux : ∀ t : PadicAlgCl p.val, JExact (t ^ 2 - 1) m (m - D) →
        ‖t - 1‖ ≤ ‖t + 1‖ → JExact (t - 1) (m - 1) (m - 1 - D) ∧ JExact (t + 1) 1 0 := by
      intro t ht hle
      have h2le : ‖(2 : PadicAlgCl p.val)‖ ≤ ‖t + 1‖ := by
        rw [show (2 : PadicAlgCl p.val) = (t + 1) + -(t - 1) by ring]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (by rw [norm_neg, max_eq_left hle])
      have hnear : VBound p.val (t - 1) (m - 1) := by
        apply h2val.cancel_left
        rw [add_sub_cancel]
        apply ht.val.bound.of_norm_le
        rw [show t ^ 2 - 1 = (t + 1) * (t - 1) by ring, norm_mul, norm_mul (t + 1)]
        exact mul_le_mul_of_nonneg_right h2le (norm_nonneg _)
      have htp : VExact p.val (t + 1) 1 := by
        rw [show t + 1 = 2 + (t - 1) by ring]
        exact h2val.add_of_lt hnear (by linarith)
      have htm : VExact p.val (t - 1) (m - 1) := by
        have h := ht.val.div htp
        rw [show (t ^ 2 - 1) / (t + 1) = t - 1 by
          have := htp.ne; field_simp; ring] at h
        exact h
      have hjb : JBound (t - 1) (m - D) (m - D - 1) := by
        have h1 := (ht.bound.mono (by linarith : m - D + 1 ≤ m) (by linarith)).peel_one
          (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 1 by simpa using h2val)
          le_rfl (hnear.mono (by linarith)) (by linarith)
        simpa only [add_sub_cancel_right] using h1
      have htmJ : JExact (t - 1) (m - 1) (m - 1 - D) :=
        ((hjb.tighten htm.bound).mono le_rfl (by linarith)).exact htm
      have htpJ : JExact (t + 1) 1 0 := by
        have h2J : JBound (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).tighten h2val.bound
        have hsumJ := h2J.add (htmJ.bound.mono (by linarith) (by linarith))
        rw [show (2 : PadicAlgCl p.val) + (t - 1) = t + 1 by ring] at hsumJ
        exact hsumJ.exact htp
      exact ⟨htmJ, htpJ⟩
    rcases le_total ‖s - 1‖ ‖s + 1‖ with hle | hle
    · exact Or.inl (haux s hs hle)
    · right
      have h := haux (-s) (by rwa [neg_sq])
        (by rw [show -s - 1 = -(s + 1) by ring, show -s + 1 = -(s - 1) by ring,
            norm_neg, norm_neg]; exact hle)
      exact ⟨by rw [show s + 1 = -(-s - 1) by ring]; exact h.1.neg,
             by rw [show s - 1 = -(-s + 1) by ring]; exact h.2.neg⟩
  have hchosen : ∀ {s : PadicAlgCl p.val},
      JExact (s - 1) ((k : ℝ) / 2 - 2) ((k : ℝ) / 2 - 2 - D) →
      JExact (s + 1) 1 0 →
      orbitPN (p := p) w i s (4 * (0.0534 * k - 17/44)) := by
    intro s hs1 hsp1
    have hD1 : 1 ≤ D := by dsimp [D]; norm_num
    have h1ms : JExact (1 - s) ((k : ℝ) / 2 - 2) ((k : ℝ) / 2 - 2 - D) := by
      rw [← neg_sub]; exact hs1.neg
    have h1ps : JExact (1 + s) 1 (1 - D) := (add_comm s 1 ▸ hsp1).mono (by linarith)
    have hfar : ∀ {t : PadicAlgCl p.val} {a b : ℝ},
        JExact (1 + t) a (a - D) → JExact (1 - t) b (b - D) →
        min a b = 1 → |a - b| = (k : ℝ) / 2 - 3 →
        LocalPN p w (i * (1 + t)) (1 - t) (1 / 3 + 19 / 55 * min 0 (-D + ((k : ℝ) / 2 - 3) / 3)) := by
      intro t a b ha hb hmin hab
      have hiJ : JExact i 0 (0 - D) :=
        (OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)).mono (by linarith)
      have hia : JExact (i * (1 + t)) a (a - D) := by simpa only [zero_add] using hiJ.mul_loss ha
      refine localPN_given hia.val hb.val (r := 19 / 55 * min 0 (-D + ((k : ℝ) / 2 - 3) / 3)) ?_ (by rw [hmin]; linarith)
      intro z hz
      have hzu : JExact (z ^ 3) (a - b) (a - b - D) := by rw [hz]; exact hia.div_loss hb
      refine net_off_pn (p := p) (m := a - b) (D := D)
        (d := min 0 (-D + ((k : ℝ) / 2 - 3) / 3)) hw hzu (fun h => by omega)
        (le_trans (min_le_left _ _) (by simp [Shape.vd, Shape.wild, Shape.n, hp]))
        (le_trans (min_le_right _ _) (by simp [Shape.vd, Shape.wild, Shape.n, hp, hab]))
    have hfar0 := hfar h1ps h1ms (min_eq_left (by linarith)) (by
      rw [abs_of_nonpos (by linarith)]; ring)
    have hfar2 : LocalPN p w (i * (1 + -s)) (1 - -s)
        (1 / 3 + 19 / 55 * min 0 (-D + ((k : ℝ) / 2 - 3) / 3)) :=
      hfar (t := -s) (a := (k : ℝ) / 2 - 2) (b := 1)
        (by rw [← sub_eq_add_neg]; exact h1ms) (by rw [sub_neg_eq_add]; exact h1ps)
        (min_eq_right (by linarith)) (by rw [abs_of_nonneg (by linarith)]; ring)
    let meff : ℝ := (k : ℝ) / 2 - 2 - (D - 1)
    have hmeff_ge2 : 3/2 ≤ meff := by dsimp [meff, D]; linarith
    have hmeff_le : meff ≤ (k : ℝ) / 2 - 2 := by dsimp [meff, D]; linarith
    have hs1_bd : JBound (s - 1) meff (meff - 1) :=
      hs1.bound.mono hmeff_le (by dsimp [meff]; linarith)
    have hturn : ∀ j : Bool,
        VExact p.val (i * (1 + -Shape.ε j * i * s)) (1 / 2) ∧
        VExact p.val (1 - -Shape.ε j * i * s) (1 / 2) ∧
        JBound (i * (1 + -Shape.ε j * i * s) / (1 - -Shape.ε j * i * s) - Shape.ε j)
          meff (meff - 1) := by
      intro j
      have he : (Shape.ε j : PadicAlgCl p.val) ^ 2 = 1 := by cases j <;> simp [Shape.ε]
      have h1 : VExact p.val (1 + -Shape.ε j * i * s) (1 / 2) :=
        OrderTriple.turn_val (by rw [mul_pow, neg_sq, he, hi, one_mul]) h2val hs1.val
          (by linarith)
      have h2 : VExact p.val (1 - -Shape.ε j * i * s) (1 / 2) := by
        rw [sub_eq_add_neg, ← neg_mul]
        exact OrderTriple.turn_val (by rw [neg_sq, mul_pow, neg_sq, he, hi, one_mul])
          h2val hs1.val (by linarith)
      refine ⟨by simpa using (OrderTriple.i_val hi).mul h1, h2, ?_⟩
      let q := (s - 1) / 2
      have heq : s = 1 + 2 * q := by unfold q; ring
      have hq := hs1_bd.div_loss (JExact.two_of h2val)
      have hq0 : JBound q 0 (0 - 1) := hq.mono (by linarith) (by linarith)
      have h1q : JBound (1 + q) 0 (0 - 1) := (JExact.one.bound.mono le_rfl (by norm_num)).add hq0
      have h2q : JBound (2 * q) meff (meff - 1) := by
        rw [show 2 * q = s - 1 by unfold q; ring]; exact hs1_bd
      have h4 : JBound (2 * q * (1 + q)) meff (meff - 1) := by
        simpa only [add_zero] using h2q.mul_loss h1q
      have hd : JExact (1 + 2 * q * (1 + q)) 0 (0 - 1) :=
        (JExact.one.add_of_lt h4 (by linarith)).mono (le_min (by norm_num) (by linarith))
      have hi' : JBound i 0 (0 - 1) :=
        (OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)).bound
      have heJ : JBound (Shape.ε j : PadicAlgCl p.val) 0 (0 - 1) := by
        cases j
        · simpa [Shape.ε] using JExact.one.neg.bound.mono le_rfl (by norm_num)
        · simpa [Shape.ε] using JExact.one.bound.mono le_rfl (by norm_num)
      have h5 : JBound (i * (1 + q) + Shape.ε j * q) 0 (0 - 1) := by
        simpa only [add_zero] using (hi'.mul_loss h1q).add (heJ.mul_loss hq0)
      have hne_t : 1 - -Shape.ε j * i * (1 + 2 * q) ≠ 0 := by rw [← heq]; exact h2.ne
      rw [heq, OrderTriple.turn_formula hi he hd.val.ne hne_t]
      simpa only [add_zero, sub_zero] using (h2q.neg.mul_loss h5).div_loss hd
    obtain ⟨haT, hbT, hcT⟩ := hturn true
    obtain ⟨haF, hbF, hcF⟩ := hturn false
    simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul, neg_neg] at haT hbT hcT haF hbF hcF
    have hloc_active : ∃ aS aL : ℝ,
        LocalPN p w (i * (1 + -(i * s))) (1 - -(i * s)) (aS + 1 / 6) ∧
        LocalPN p w (i * (1 + i * s)) (1 - i * s) (aL + 1 / 6) ∧
        (if (k : ℝ) < 15 then 0.4182178 + 27/88 else 2.13706 + 0.45182 * (meff - 5)) ≤ aS + aL := by
      by_cases ht : (k : ℝ) < 15
      · obtain ⟨aS, aL, hbS, hbL, hsum⟩ := Neighbours.lease_dy5 hp
        refine ⟨aS, aL, ?_, ?_, by rw [if_pos ht]; exact hsum⟩
        · refine localPN_given haT hbT (r := aS) ?_ (by norm_num)
          intro z hz
          have hzb : JBound (z ^ 3 - Shape.ε true) (3 / 2) (3 / 2 - 1) := by
            simp only [Shape.ε, ↓reduceIte, hz]
            exact hcT.mono (by linarith) (by linarith)
          have hch := Neighbours.chart_ordinary hw (by omega) (b := true) hzb (by norm_num)
          exact hch.net (by norm_num) (by norm_num) hbS (by norm_num)
        · refine localPN_given haF hbF (r := aL) ?_ (by norm_num)
          intro z hz
          have hzb : JBound (z ^ 3 - Shape.ε false) (3 / 2) (3 / 2 - 1) := by
            simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte, hz]
            exact hcF.mono (by linarith) (by linarith)
          have hch := Neighbours.chart_ordinary hw (by omega) (b := false) hzb (by norm_num)
          exact hch.net (by norm_num) (by norm_num) hbL (by norm_num)
      · have hme5 : 5 ≤ meff := by dsimp [meff, D]; linarith
        obtain ⟨aS, aL, hbS, hbL, hsum⟩ :=
          Neighbours.lease_five (p := p) hme5 (g := 2.13706 + 0.45182 * (meff - 5)) le_rfl
        refine ⟨aS, aL, ?_, ?_, by rw [if_neg ht]; exact hsum⟩
        · refine localPN_given haT hbT (r := aS) ?_ (by norm_num)
          intro z hz
          have hch := Neighbours.chart_ordinary hw (by omega) (b := true)
            (by rwa [hz]) (by linarith)
          exact hch.net (by linarith) (by linarith) hbS (by norm_num)
        · refine localPN_given haF hbF (r := aL) ?_ (by norm_num)
          intro z hz
          have hch := Neighbours.chart_ordinary hw (by omega) (b := false)
            (by simpa [Shape.ε] using (by rwa [hz] : JBound (z ^ 3 - (-1)) meff (meff - 1)))
            (by linarith)
          exact hch.net (by linarith) (by linarith) hbL (by norm_num)
    obtain ⟨aS, aL, hloc3, hloc1, hact⟩ := hloc_active
    refine ⟨1 / 3 + 19 / 55 * min 0 (-D + ((k : ℝ) / 2 - 3) / 3), aL + 1 / 6,
      1 / 3 + 19 / 55 * min 0 (-D + ((k : ℝ) / 2 - 3) / 3), aS + 1 / 6,
      hfar0, hloc1, hfar2, hloc3, ?_⟩
    by_cases ht : (k : ℝ) < 15
    · rw [if_pos ht] at hact
      rw [min_eq_right (by dsimp [D]; linarith : -D + ((k:ℝ) / 2 - 3) / 3 ≤ 0)]
      dsimp [D]; linarith only [ht, hact]
    · rw [if_neg ht] at hact
      rw [min_eq_left (by dsimp [D]; linarith : 0 ≤ -D + ((k:ℝ) / 2 - 3) / 3)]
      dsimp [meff, D] at hact
      linarith only [ht, hact]
  have hsq_step : ∀ {s : PadicAlgCl p.val},
      JExact (s ^ 2 - 1) ((k : ℝ) / 2 - 1) ((k : ℝ) / 2 - 1 - D) →
      orbitPN (p := p) w i s (4 * (0.0534 * k - 17/44)) := by
    intro s hs2
    rcases hpeel hs2 (by dsimp [D]; linarith) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact hchosen (by simpa [show (k : ℝ) / 2 - 1 - 1 = (k : ℝ) / 2 - 2 by ring] using ha) hb
    · apply orbitPN_neg
      exact hchosen
        (by rw [show -s - 1 = -(s + 1) by ring]
            simpa [show (k : ℝ) / 2 - 1 - 1 = (k : ℝ) / 2 - 2 by ring] using ha.neg)
        (by rw [show -s + 1 = -(s - 1) by ring]; exact hb.neg)
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul] at h1mr4
  rcases hpeel h1mr4 (by dsimp [D]; linarith) with ⟨ha, _⟩ | ⟨ha, _⟩
  · exact hsq_step ha
  · apply orbitPN_i hi
    apply hsq_step
    rw [mul_pow, hi, neg_one_mul, show -r ^ 2 - 1 = -(r ^ 2 + 1) by ring]
    exact ha.neg

end G45Large
end
