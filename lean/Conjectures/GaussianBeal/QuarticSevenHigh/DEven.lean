import Conjectures.GaussianBeal.QuarticSevenHigh.DOdd

/- The contribution at two is a gain in both comparisons. At small
   contacts one must retain the parity of the valuation factor and keep
   separate lower bounds on the order and its derivative. -/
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
lemma localPN_D_two_b {p : Nat.Primes} (hp : p.val = 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {m j k : ℕ} (hm : m = 3 ∨ m = 4) (hj : 1 ≤ j) (he : k = m*j)
    (hx : JExact (x ^ 2) ((k : ℕ) / 2 : ℝ) ((k : ℕ) / 2 - (if Even j then (1 : ℝ) else 3 / 2)))
    (hy : JExact (y ^ 2) 0 (-1)) :
    LocalPN p w (x + y) (x - y) (rB m * (k : ℕ) - (-0.036)) := by
  have hk : 3 ≤ k := by rcases hm with h|h <;> rw [h] at he <;> omega
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hrate : rB m*(k:ℝ) ≤ 0.02484*(k:ℝ) := by unfold rB; split <;> linarith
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

  by_cases hk3 : k = 3
  · have hm3 : m = 3 := by
      rcases hm with h|h
      · exact h
      · rw [h] at he; omega
    have hzb : JBound (z ^ 3 - 1) 1 (-3/4) := by
      rw [show z^3-1 = (z^3+1)-2 by ring, hzeq]
      exact (hfrac.bound.mono (by linarith : (1:ℝ) ≤ (k:ℝ)/4+1)
          (by dsimp [D]; split <;> linarith : -3/4 ≤ (k:ℝ)/4-D)).sub
        (h2J.bound.mono le_rfl (by norm_num))
    have hc := Neighbours.chart_shallow hw (by omega) hzb (by norm_num) (by norm_num)
    exact hc.net (by norm_num) (by norm_num) (bid2_k3 hp) (by norm_num [rB,hm3,hk3])
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast (show 4 ≤ k by omega)
  by_cases hlo : k ≤ 5
  · have hi : (k : ℝ) ≤ 5 := by exact_mod_cast hlo
    have hzb : JBound (z ^ 3 - 1) 1 (-1/2) := by
      rw [show z^3-1 = (z^3+1)-2 by ring, hzeq]
      exact (hfrac.bound.mono (by linarith : (1:ℝ) ≤ (k:ℝ)/4+1)
          (by dsimp [D]; split <;> linarith : -1/2 ≤ (k:ℝ)/4-D)).sub
        (h2J.bound.mono le_rfl (by norm_num))
    have hc := Neighbours.chart_shallow hw (by omega) hzb (by norm_num) (by norm_num)
    exact hc.net (by norm_num) (by norm_num) (Neighbours.bid2_half hp) (by linarith)
  by_cases hlo' : k ≤ 9
  · have hi : (k : ℝ) ≤ 9 := by exact_mod_cast hlo'
    have hk8 : (6 : ℝ) ≤ k := by exact_mod_cast (show 6 ≤ k by omega)
    have hzb : JBound (z ^ 3 - 1) 1 (0) := by
      rw [show z^3-1 = (z^3+1)-2 by ring, hzeq]
      exact (hfrac.bound.mono (by linarith : (1:ℝ) ≤ (k:ℝ)/4+1)
          (by dsimp [D]; split <;> linarith : 0 ≤ (k:ℝ)/4-D)).sub
        (h2J.bound.mono le_rfl (by norm_num))
    have hc := Neighbours.chart_shallow hw (by omega) hzb (by norm_num) (by norm_num)
    exact hc.net (by norm_num) (by norm_num) (Neighbours.bid2_unit hp) (by linarith)
  by_cases hlo'' : k ≤ 13
  · have hi : (k : ℝ) ≤ 13 := by exact_mod_cast hlo''
    have hk12 : (10 : ℝ) ≤ k := by exact_mod_cast (show 10 ≤ k by omega)
    have hzb : JBound (z ^ 3 - Shape.ε false) 2 (2 - 1) := by
      simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte]
      rw [sub_neg_eq_add, hzeq]
      exact hfrac.bound.mono (by linarith) (by dsimp [D]; split <;> linarith)
    have hc := Neighbours.chart_ordinary hw (by omega) (b:=false) hzb (by norm_num)
    rw [show (2:ℝ)-1=1 by norm_num] at hc
    exact hc.net (by norm_num) (by norm_num) (Neighbours.bid2_long6 hp) (by linarith)
  · have hk2 : (14 : ℝ) ≤ k := by exact_mod_cast (show 14 ≤ k by omega)
    let meff : ℝ := (k : ℝ) / 4 - (D - 1)
    have hmeff_ge : 2 ≤ meff := by dsimp [meff, D]; split <;> linarith
    have hzb : JBound (z ^ 3 - Shape.ε false) meff (meff - 1) := by
      simp only [Shape.ε, Bool.false_eq_true, ↓reduceIte]
      rw [sub_neg_eq_add, hzeq]
      exact hfrac.bound.mono (by dsimp [meff, D]; split <;> linarith) (by dsimp [meff]; linarith)
    have hch := Neighbours.chart_ordinary hw (by omega) (b := false) hzb (by linarith)
    have hbid := bid_long4 (p := p) (c := meff) hmeff_ge
    refine hch.net (by linarith) (by linarith) hbid ?_
    rcases hm with hm3|hm4
    · simp only [rB, hm3, ↓reduceIte]
      dsimp [meff,D]; split <;> linarith
    · rw [hm4] at he
      by_cases hj4 : j = 4
      · have heven : Even j := by rw [hj4]; decide
        dsimp [meff,D]
        rw [if_pos heven]
        linarith
      · have hk20 : (20:ℝ) ≤ k := by exact_mod_cast (show 20 ≤ k by omega)
        dsimp [meff,D]; split <;> linarith

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma localPN_D_two_a {p : Nat.Primes} (hp : p.val = 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {l k : ℕ} (hl : l = 3 ∨ l = 4) (hk : 1 ≤ k)
    (hx : JExact (x ^ 2) 0 (-1)) (hy : JExact (y ^ 2) 0 (-1))
    (hdiff : JExact (x ^ 2 - y ^ 2) ((l * k : ℕ) / 2 : ℝ)
      ((l * k : ℕ) / 2 - (if Even k then (1 : ℝ) else 3 / 2))) :
    LocalPN p w (x + y) (x - y) (-(-0.036)) := by
  let q := ((l * k : ℕ) : ℝ) / 2
  have hq : (3:ℝ)/2 ≤ q := by
    have H : (3:ℝ) ≤ ((l * k : ℕ) : ℝ) := by
      exact_mod_cast (show 3 ≤ l*k by rcases hl with h|h <;> rw [h] <;> omega)
    unfold q; linarith
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have hvx : VExact p.val x 0 := by simpa using hx.val.of_pow (by decide)
  have hvy : VExact p.val y 0 := by simpa using hy.val.of_pow (by decide)
  let r := x / y
  let D : ℝ := if Even k then 1 else 3 / 2
  have hrm1_sq : JExact (r ^ 2 - 1) (q) (q - D) := by
    have heq : r ^ 2 - 1 = (x ^ 2 - y ^ 2) / y ^ 2 := by
      dsimp [r]; rw [div_pow, sub_div, div_self hy.val.ne]
    rw [heq]
    have hD0 : (0 : ℝ) - D ≤ -1 := by dsimp [D]; split <;> norm_num
    have h := (show JExact (x ^ 2 - y ^ 2) (q) (q - D) from hdiff).div_loss (hy.mono hD0)
    rwa [sub_zero] at h
  have hD1 : 1 ≤ D := by dsimp [D]; split <;> norm_num
  have hD2 : D ≤ 3/2 := by dsimp [D]; split <;> norm_num
  by_cases hlow : l*k = 3
  · have hq3 : q = 3/2 := by norm_num [q,hlow]
    have hr2_unit : JExact (r ^ 2) 0 0 := by
      have h := JExact.one.add_of_lt hrm1_sq.bound (by linarith)
      rw [add_sub_cancel] at h
      exact h.mono (le_min le_rfl (by linarith))
    rw [hq3] at hrm1_sq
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
  by_cases hlow4 : l*k = 4
  · have hq4 : q = 2 := by norm_num [q,hlow4]
    rw [hq4] at hrm1_sq
    have hprod : VExact p.val ((r - 1)*(r + 1)) 2 := by
      rw [show (r-1)*(r+1) = r^2-1 by ring]
      exact hrm1_sq.val
    obtain ⟨v,hv⟩ := VExact.exists (p:=p.val) (left_ne_zero_of_mul hprod.ne)
    obtain ⟨v',hv'⟩ := VExact.exists (p:=p.val) (right_ne_zero_of_mul hprod.ne)
    have hs := (hv.mul hv').unique hprod
    have hv1 : 1 ≤ v := by
      by_contra! hvlt
      have h : VExact p.val (r+1) v := by
        rw [show r+1 = (r-1)+2 by ring]
        exact hv.add_of_lt h2val.bound hvlt
      linarith [h.unique hv']
    have hv2 : 1 ≤ v' := by
      apply hv'.bound_iff.mp
      rw [show r+1 = (r-1)+2 by ring]
      exact (hv.bound.mono hv1).add h2val.bound
    have hvp : VExact p.val (r+1) 1 := by simpa only [show v'=(1:ℝ) by linarith] using hv'
    have hvm : VExact p.val (r-1) 1 := by simpa only [show v=(1:ℝ) by linarith] using hv
    have hxy_p : VExact p.val (x+y) 1 := by
      rw [show x+y = y*(r+1) by dsimp [r]; field_simp [hvy.ne]]
      simpa using hvy.mul hvp
    have hxy_m : VExact p.val (x-y) 1 := by
      rw [show x-y = y*(r-1) by dsimp [r]; field_simp [hvy.ne]]
      simpa using hvy.mul hvm
    refine localPN_given hxy_p hxy_m (r := GaussCross.two (-3/2)) ?_ (by
      norm_num [GaussCross.two, GaussCross.w2, GaussCross.r2, GaussCross.f2, GaussCross.j2])
    intro z hz
    have hjb := (hrm1_sq.bound.mono (by norm_num : (3:ℝ)/2 ≤ 2)
        (by linarith : (3:ℝ)/2-1 ≤ 2-D)).peel_one
      (show VExact p.val ((2:ℕ) : PadicAlgCl p.val) 1 by simpa using h2val)
      le_rfl (hvm.bound.mono (by norm_num)) (by norm_num)
    have hrm1J : JExact (r-1) 1 (-1/2) :=
      ((hjb.tighten hvm.bound).mono le_rfl (by norm_num)).exact hvm
    have h2J : JExact (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).exact h2val
    have frac : JExact (2/(r-1)) 0 (-3/2) := by
      have h := h2J.div hrm1J
      rw [sub_self] at h
      exact h.mono (le_min (by norm_num) (by norm_num))
    have hzu : VExact p.val (z^3) 0 := by rw [hz]; simpa using hxy_p.div hxy_m
    refine GaussCross.cross_two hw hp (d:=-3/2) ?_ (by norm_num)
    refine JBound.exact (a := 0) ?_ hzu
    rw [hz,show (x+y)/(x-y) = 1+2/(r-1) by
        dsimp [r]; field_simp [hxy_m.ne,hvy.ne,hvm.ne]; ring]
    exact (JExact.one.bound.mono le_rfl (by norm_num)).add frac.bound
  · have hq6 : 3 ≤ q := by
      have H : (6:ℝ) ≤ ((l * k : ℕ) : ℝ) := by
        exact_mod_cast (show 6 ≤ l*k by rcases hl with rfl|rfl <;> omega)
      unfold q; linarith
    have hD_lt : D + 1 < q := by linarith
    have hDq : 3*D ≤ q := by
      dsimp [D]
      split_ifs with hev
      · linarith
      · have hk2_ne : k ≠ 2 := fun h => hev (h ▸ ⟨1, rfl⟩)
        have H : (9:ℝ) ≤ ((l * k : ℕ) : ℝ) := by
          exact_mod_cast (show 9 ≤ l*k by rcases hl with rfl|rfl <;> omega)
        unfold q; linarith
    have hpeel : (JExact (r - 1) (q - 1) (q - 1 - D) ∧ JExact (r + 1) 1 0) ∨
        (JExact (r + 1) (q - 1) (q - 1 - D) ∧ JExact (r - 1) 1 0) := by
      have haux : ∀ t : PadicAlgCl p.val, JExact (t ^ 2 - 1) (q) (q - D) →
          ‖t - 1‖ ≤ ‖t + 1‖ →
          JExact (t - 1) (q - 1) (q - 1 - D) ∧ JExact (t + 1) 1 0 := by
        intro t ht hle
        have h2le : ‖(2 : PadicAlgCl p.val)‖ ≤ ‖t + 1‖ := by
          rw [show (2 : PadicAlgCl p.val) = (t + 1) + -(t - 1) by ring]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg, max_eq_left hle])
        have hnear : VBound p.val (t - 1) (q - 1) := by
          apply h2val.cancel_left; rw [add_sub_cancel]
          apply ht.val.bound.of_norm_le
          rw [show t ^ 2 - 1 = (t + 1) * (t - 1) by ring, norm_mul, norm_mul (t + 1)]
          exact mul_le_mul_of_nonneg_right h2le (norm_nonneg _)
        have htp : VExact p.val (t + 1) 1 := by
          rw [show t + 1 = 2 + (t - 1) by ring]; exact h2val.add_of_lt hnear (by linarith)
        have htm : VExact p.val (t - 1) (q - 1) := by
          have h := ht.val.div htp
          rw [show (t ^ 2 - 1) / (t + 1) = t - 1 by have := htp.ne; field_simp; ring] at h
          exact h
        have hjb := (ht.bound.mono (by linarith : q - D + 1 ≤ q)
          (by linarith)).peel_one (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 1 by simpa using h2val)
          le_rfl (hnear.mono (by linarith)) (by linarith)
        have htmJ : JExact (t - 1) (q - 1) (q - 1 - D) :=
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
        min a b = 1 → |a - b| = q - 2 → LocalPN p w (x + y) (x - y) (-(-0.036)) := by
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
          linarith
      · rw [hmin]; norm_num
    rcases hpeel with ⟨hm, hp1⟩ | ⟨hp1, hm⟩
    · exact hfinish (hp1.mono (by linarith)) hm (min_eq_left (by linarith))
        (by rw [abs_of_nonpos (by linarith)]; ring)
    · exact hfinish hp1 (hm.mono (by linarith)) (min_eq_right (by linarith))
        (by rw [abs_of_nonneg (by linarith)]; ring)

section
open OAI.NumberTheory.Beal.Cyclic.Shape OAI.NumberTheory.Beal.Spectral

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma chart_sharp {p : ℕ} [Fact p.Prime] {w z : PadicAlgCl p}
    (hw : hex.Root w) (hp : p = 2) {c d : ℝ} (hd : 0 ≤ d) (hdc : d+1 ≤ c)
    (hz : JBound (z ^ 3 - 1) c d) :
    Chart w z (hex.weightLog true) c d 0 := by
  have h3 : p ≠ 3 := by omega
  have hu := VExact.one.add_of_lt hz.val (by linarith)
  rw [add_sub_cancel] at hu
  have huv : VExact p z 0 := by simpa using hu.of_pow (by decide)
  obtain ⟨x,F,M,h,hnear⟩ := Neighbours.near_short hw h3 huv hz.val
  have hwild : hex.wild p = 0 := by simp [wild,n,h3]
  have ht : hex.vd p < d+1 - hex.wild p := by
    rw [hwild,show hex.vd p = 0 by simp [vd,wild,n,h3]]
    linarith
  have hpow : JBound (z^hex.n - x^hex.n) (d+1) (d+1-1) := by
    rw [h.pow]
    change JBound (z^3-1) (d+1) (d+1-1)
    exact hz.mono hdc (by linarith)
  have hx := hpow.peel (exact_target h.pow) (hex.val_n p) (hex.wild_le p)
    (hnear.mono (by rw [hwild]; linarith)) (by rw [hwild]; linarith)
  have hme : VExact p M 0 := by simpa [vf,vd,wild,n,h3] using h.content.jet.val
  have he := h.pivot_err hw hx
  have hpiv := hme.add_of_lt he.val (by rw [hwild]; linarith)
  rw [add_sub_cancel] at hpiv
  have hcross : VBound p (F.cross (hex.row w z)) c := by
    apply hme.cancel_left
    rw [zero_add,h.cross_eq]
    exact (hw.val_det.bound.mul hnear).mono (by simp [vd,wild,n,h3])
  have hs := h.slope hw hx ht
  have hval : VBound p (F.slope (hex.row w z)) c := by
    rw [Flag.slope]
    simpa using hcross.div hpiv
  rw [← h.penalty]
  apply Neighbours.chart huv le_rfl (by linarith) hpiv
  exact (hs.tighten hval).mono le_rfl (by simp [depth,vf,vd,wild,n,h3])
end

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma localPN_D_two_c {p : Nat.Primes} (hp : p.val = 2)
    {w x y : PadicAlgCl p.val} (hw : Shape.hex.Root w)
    {n : ℕ} (hn : n = 7) {m : ℕ} (hmn : m = 7 ∨ m = 14 ∨ 21 ≤ m)
    {D : ℝ} (hD : 1 ≤ D) (hDu : D ≤ 3/2) (h14 : m = 14 → D = 1)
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
  rcases hmn with hm7 | hm14 | hm21
  · have h7 : (m:ℝ) = 7 := by exact_mod_cast hm7
    have hzb : JBound (z ^ 3 - 1) (11/4) (1/4) := by
      rw [he]
      exact hfrac.bound.mono (by linarith) (by linarith)
    have hc := chart_sharp hw hp (by norm_num) (by norm_num) hzb
    exact hc.net (by norm_num) (by norm_num) (bid2_k7 hp)
      (by unfold rC d2; linarith)
  · have hd := h14 hm14
    have h14R : (m:ℝ) = 14 := by exact_mod_cast hm14
    have hzb : JBound (z ^ 3 - 1) (9/2) (5/2) := by
      rw [he]
      exact hfrac.bound.mono (by linarith) (by linarith)
    have hc := chart_sharp hw hp (by norm_num) (by norm_num) hzb
    exact hc.net (by norm_num) (by norm_num) bid_short14
      (by unfold rC d2; linarith)
  · have h21 : (21:ℝ) ≤ m := by exact_mod_cast hm21
    let t := (m:ℝ)/4 + 1
    have hzb : JBound (z ^ 3 - 1) t (t - 5/2) := by
      rw [he]
      exact hfrac.bound.mono le_rfl (by dsimp [t]; linarith)
    have ht : 25/4 ≤ t := by dsimp [t]; linarith
    have hc := chart_sharp hw hp (by linarith) (by linarith) hzb
    exact hc.net (by linarith) (by linarith) (bid_short_large ht)
      (by unfold rC d2; dsimp [t]; linarith)

end G347D
end
