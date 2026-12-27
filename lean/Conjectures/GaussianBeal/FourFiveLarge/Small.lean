import Conjectures.GaussianBeal.FourFiveLarge.Common

/-! Dyadic fourth-root orbits with valuation 5/2 or 7/2.
Adapted from the even valuation argument in CubeLargePair.PairX. -/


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
private lemma peel {p : Nat.Primes} (h2val : VExact p.val (2 : PadicAlgCl p.val) 1)
    {s : PadicAlgCl p.val} {m : ℝ}
    (hs : JExact (s ^ 2 - 1) m (m - 3/2)) (hm : 5/2 ≤ m) :
    (JExact (s - 1) (m - 1) (m - 1 - 3/2) ∧ JExact (s + 1) 1 0) ∨
    (JExact (s + 1) (m - 1) (m - 1 - 3/2) ∧ JExact (s - 1) 1 0) := by
  have haux : ∀ t : PadicAlgCl p.val, JExact (t ^ 2 - 1) m (m - 3/2) →
      ‖t - 1‖ ≤ ‖t + 1‖ → JExact (t - 1) (m - 1) (m - 1 - 3/2) ∧ JExact (t + 1) 1 0 := by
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
    have hjb : JBound (t - 1) (m - 3/2) (m - 3/2 - 1) := by
      have h1 := (ht.bound.mono (by linarith : m - 3/2 + 1 ≤ m) (by linarith)).peel_one
        (show VExact p.val ((2 : ℕ) : PadicAlgCl p.val) 1 by simpa using h2val)
        le_rfl (hnear.mono (by linarith)) (by linarith)
      simpa only [add_sub_cancel_right] using h1
    have htmJ : JExact (t - 1) (m - 1) (m - 1 - 3/2) :=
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

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma fiveSquare {p : Nat.Primes} (hp : p.val = 2)
    {w i s : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    (hs2 : JExact (s ^ 2 - 1) (3/2) 0) :
    orbitPN (p := p) w i s (4 * (0.0534 * 5 - 17/44)) := by
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have h1i : VExact p.val (1 + i) (1 / 2) := OrderTriple.val_one_i hi h2val
  have h1ni : VExact p.val (1 - i) (1 / 2) := by
    have := OrderTriple.val_one_i (i := -i) (by rw [neg_sq]; exact hi) h2val
    simpa [sub_eq_add_neg] using this
  have hv1 : VExact p.val (1 - s) (3/4) ∧ VExact p.val (1 + s) (3/4) := by
    have hprod : VExact p.val ((1 - s) * (1 + s)) (3/2) := by
      rw [show (1 - s) * (1 + s) = -(s ^ 2 - 1) by ring]; exact hs2.val.neg
    obtain ⟨v, hv⟩ := VExact.exists (p := p.val) (left_ne_zero_of_mul hprod.ne)
    have hveq : v = 3/4 := by
      by_cases hlt : v < 1
      · have hv2 : VExact p.val (1 + s) v := by
          rw [show 1 + s = -(1 - s) + 2 by ring]; exact hv.neg.add_of_lt h2val.bound hlt
        have := (hv.mul hv2).unique hprod
        linarith
      · have hv2 := hprod.div hv
        rw [mul_div_cancel_left₀ _ hv.ne] at hv2
        have hv3 : VExact p.val (1 - s) (3/2-v) := by
          rw [show 1 - s = -(1 + s) + 2 by ring]
          exact hv2.neg.add_of_lt h2val.bound (by linarith)
        have := hv3.unique hv
        linarith
    subst v
    refine ⟨hv, ?_⟩
    have hv2 := hprod.div hv
    rw [mul_div_cancel_left₀ _ hv.ne] at hv2
    rwa [show (3:ℝ)/2 - 3/4 = 3/4 by norm_num] at hv2
  have hs2J : JExact (s ^ 2) 0 0 := by
    have h := JExact.one.add_of_lt hs2.bound (by norm_num : (0 : ℝ) < 3/2)
    rw [add_sub_cancel] at h
    exact h.mono (by norm_num)
  have hsJ : JExact s 0 (-1) := by simpa using OrderTriple.root_square hs2J
  have hiJ : JExact i 0 (-1) := by
    simpa using OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)
  have hisJ : JExact (i * s) 0 (-1) := by
    simpa using (show JExact i 0 (0 - 1) by simpa using hiJ).mul_loss
      (show JExact s 0 (0 - 1) by simpa using hsJ)
  have h2J : JExact (2 : PadicAlgCl p.val) 1 0 := (JBound.natCast 2).exact h2val
  have hfar_k2 : ∀ t : PadicAlgCl p.val, VExact p.val (1 - t) (3/4) → VExact p.val (1 + t) (3/4) →
      JExact t 0 (-1) → LocalPN p w (i * (1 + t)) (1 - t) (1 / 4 - 17 / 44) := by
    intro t h1mt h1pt htJ
    have hia : VExact p.val (i * (1 + t)) (3/4) := by simpa using (OrderTriple.i_val hi).mul h1pt
    refine localPN_given hia h1mt (r := -17 / 44) ?_ (by norm_num)
    intro z hz
    have h2t : JExact (2 * t) 1 0 := by
      have h := h2J.mul htJ; rw [add_zero] at h
      exact h.mono (le_min (by norm_num) (by norm_num))
    have h1mtJ : JExact (1 - t) (3/4) (-1) :=
      ((JExact.one.bound.mono le_rfl (by norm_num)).sub htJ.bound).exact h1mt
    have hq : JExact (2 * t / (1 - t)) (1/4) (-2) := by
      have h := h2t.div h1mtJ
      rw [show (1 : ℝ) - 3/4 = 1/4 by norm_num] at h
      exact h.mono (le_min (by norm_num) (by norm_num))
    have h1q : JExact (1 + 2 * t / (1 - t)) 0 (-2) := by
      exact (JExact.one.add_of_lt hq.bound (by norm_num)).mono (by norm_num)
    have hzu : JExact (z ^ 3) 0 (-2) := by
      rw [hz, show i * (1 + t) / (1 - t) = i * (1 + 2 * t / (1 - t)) by
        field_simp [h1mt.ne]; ring]
      simpa using (hiJ.mul h1q).mono (by norm_num)
    have hnet := cross_two hw hp hzu (by norm_num)
    convert hnet using 1; norm_num [GaussCross.two,GaussCross.w2,GaussCross.r2,GaussCross.j2,GaussCross.f2]
  have hmid_k2 : ∀ t : PadicAlgCl p.val, VExact p.val (1 - t) (1 / 2) →
      VExact p.val (1 + t) (1 / 2) → JExact t 0 (-1) →
      LocalPN p w (i * (1 + t)) (1 - t) (1 / 6 - 9 / 110) := by
    intro t h1mt h1pt htJ
    have hia : VExact p.val (i * (1 + t)) (1 / 2) := by
      simpa using (OrderTriple.i_val hi).mul h1pt
    refine localPN_given hia h1mt (r := -9 / 110) ?_ (by norm_num)
    intro z hz
    have h2t : JExact (2 * t) 1 0 := by
      have h := h2J.mul htJ; rw [add_zero] at h
      exact h.mono (le_min (by norm_num) (by norm_num))
    have h1mtJ : JExact (1 - t) (1 / 2) (-1) :=
      ((JExact.one.bound.mono le_rfl (by norm_num)).sub htJ.bound).exact h1mt
    have hq : JExact (2 * t / (1 - t)) (1 / 2) (-1) := by
      have h := h2t.div h1mtJ; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
      exact h.mono (le_min (by norm_num) (by norm_num))
    have h1q : JExact (1 + 2 * t / (1 - t)) 0 (-1) :=
      (JExact.one.add_of_lt hq.bound (by norm_num)).mono (by norm_num)
    have hzu : JExact (z ^ 3) 0 (-1) := by
      rw [hz, show i * (1 + t) / (1 - t) = i * (1 + 2 * t / (1 - t)) by
        field_simp [h1mt.ne]; ring]
      simpa using (hiJ.mul h1q).mono (by norm_num)
    have hnet := cross_two hw hp hzu (by norm_num)
    convert hnet using 1; norm_num [GaussCross.two,GaussCross.w2,GaussCross.r2,GaussCross.j2,GaussCross.f2]
  have h1m_is : VExact p.val (1 - i * s) (1 / 2) := by
    rw [show 1 - i * s = (1 - i) + i * (1 - s) by ring]
    exact h1ni.add_of_lt (by simpa using (OrderTriple.i_val hi).bound.mul hv1.1.bound) (by norm_num)
  have h1p_is : VExact p.val (1 + i * s) (1 / 2) := by
    rw [show 1 + i * s = (1 + i) - i * (1 - s) by ring]
    exact h1i.sub_of_lt (by simpa using (OrderTriple.i_val hi).bound.mul hv1.1.bound) (by norm_num)
  refine ⟨1 / 4 - 17 / 44, 1 / 6 - 9 / 110, 1 / 4 - 17 / 44, 1 / 6 - 9 / 110,
    hfar_k2 s hv1.1 hv1.2 hsJ,
    hmid_k2 (i * s) h1m_is h1p_is hisJ,
    hfar_k2 (-s) (by simpa [sub_neg_eq_add] using hv1.2)
      (by simpa [← sub_eq_add_neg] using hv1.1) hsJ.neg,
    hmid_k2 (-(i * s)) (by simpa [sub_neg_eq_add] using h1p_is)
      (by simpa [← sub_eq_add_neg] using h1m_is) hisJ.neg,
    ?_⟩
  norm_num

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private lemma sevenNear {p : Nat.Primes} (hp : p.val = 2)
    {w i s : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    (hs1 : JExact (s - 1) (7 / 2 - 2) (7 / 2 - 2 - 3/2)) (hsp1 : JExact (s + 1) 1 0) :
    orbitPN (p := p) w i s (4 * (0.0534 * 7 - 17/44)) := by
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have h1ms : JExact (1 - s) (7 / 2 - 2) (7 / 2 - 2 - 3/2) := by
    rw [← neg_sub]; exact hs1.neg
  have h1ps : JExact (1 + s) 1 (1 - 3/2) := (add_comm s 1 ▸ hsp1).mono (by linarith)
  have hfar : ∀ {t : PadicAlgCl p.val} {a b : ℝ},
      JExact (1 + t) a (a - 3/2) → JExact (1 - t) b (b - 3/2) →
      min a b = 1 → |a - b| = 7 / 2 - 3 →
      LocalPN p w (i * (1 + t)) (1 - t) (1 / 3 + 19 / 55 * min 0 (-(3/2) + (7 / 2 - 3) / 3)) := by
    intro t a b ha hb hmin hab
    have hiJ : JExact i 0 (0 - 3/2) :=
      (OrderTriple.root_square (by rw [hi]; exact JExact.one.neg)).mono (by linarith)
    have hia : JExact (i * (1 + t)) a (a - 3/2) := by simpa only [zero_add] using hiJ.mul_loss ha
    refine localPN_given hia.val hb.val (r := 19 / 55 * min 0 (-(3/2) + (7 / 2 - 3) / 3)) ?_ (by rw [hmin]; linarith)
    intro z hz
    have hzu : JExact (z ^ 3) (a - b) (a - b - 3/2) := by rw [hz]; exact hia.div_loss hb
    refine net_off_pn (p := p) (m := a - b) (D := 3/2)
      (d := min 0 (-(3/2) + (7 / 2 - 3) / 3)) hw hzu (fun h => by omega)
      (le_trans (min_le_left _ _) (by simp [Shape.vd, Shape.wild, Shape.n, hp]))
      (le_trans (min_le_right _ _) (by simp [Shape.vd, Shape.wild, Shape.n, hp, hab]))
  have hfar0 := hfar h1ps h1ms (min_eq_left (by linarith)) (by
    rw [abs_of_nonpos (by linarith)]; ring)
  have hfar2 : LocalPN p w (i * (1 + -s)) (1 - -s)
      (1 / 3 + 19 / 55 * min 0 (-(3/2) + (7 / 2 - 3) / 3)) :=
    hfar (t := -s) (a := 7 / 2 - 2) (b := 1)
      (by rw [← sub_eq_add_neg]; exact h1ms) (by rw [sub_neg_eq_add]; exact h1ps)
      (min_eq_right (by linarith)) (by rw [abs_of_nonneg (by linarith)]; ring)
  let meff : ℝ := 7 / 2 - 2 - (3/2 - 1)
  have hmeff_ge2 : 1 ≤ meff := by norm_num [meff]
  have hmeff_le : meff ≤ 7 / 2 - 2 := by norm_num [meff]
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
  have hloc3 : LocalPN p w (i * (1 + -(i * s))) (1 - -(i * s)) (1/6) := by
    refine localPN_given haT hbT (r := 0) ?_ (by norm_num)
    intro z hz
    have hzb : JBound (z ^ 3 - 1) meff (meff - 1) := by rwa [hz]
    have hu := JExact.one.add_of_lt hzb (by linarith)
    rw [add_sub_cancel] at hu
    have hzu : JExact (z ^ 3) 0 0 := hu.mono (le_min (by norm_num) (by linarith))
    have hnet := cross_two hw hp hzu (by norm_num)
    convert hnet using 1; norm_num [GaussCross.two,GaussCross.w2,GaussCross.r2,GaussCross.j2,GaussCross.f2]
  have hloc1 : LocalPN p w (i * (1 + i * s)) (1 - i * s) (1/6) := by
    refine localPN_given haF hbF (r := 0) ?_ (by norm_num)
    intro z hz
    have hzb : JBound (z ^ 3 - (-1)) meff (meff - 1) := by rwa [hz]
    have hu := JExact.one.neg.add_of_lt hzb (by linarith)
    rw [add_sub_cancel] at hu
    have hzu : JExact (z ^ 3) 0 0 := hu.mono (le_min (by norm_num) (by linarith))
    have hnet := cross_two hw hp hzu (by norm_num)
    convert hnet using 1; norm_num [GaussCross.two,GaussCross.w2,GaussCross.r2,GaussCross.j2,GaussCross.f2]
  refine ⟨1 / 3 + 19 / 55 * min 0 (-(3/2) + (7 / 2 - 3) / 3), 1/6, 1 / 3 + 19 / 55 * min 0 (-(3/2) + (7 / 2 - 3) / 3), 1/6, hfar0, hloc1, hfar2, hloc3, ?_⟩
  norm_num

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma orbitSmall {p : Nat.Primes} (hp : p.val = 2)
    {w i r : PadicAlgCl p.val} (hw : Shape.hex.Root w) (hi : i ^ 2 = -1)
    {k : ℕ} (hk : k = 5 ∨ k = 7)
    (h : JExact (r ^ 4 - 1) ((k : ℝ) / 2) ((k : ℝ) / 2 - 3/2)) :
    orbitPN (p := p) w i r (4 * (0.0534 * k - 17/44)) := by
  have h2val : VExact p.val (2 : PadicAlgCl p.val) 1 := by simpa [hp] using (VExact.two (p := p.val))
  have hsq_step : ∀ {s : PadicAlgCl p.val},
      JExact (s ^ 2 - 1) ((k : ℝ) / 2 - 1) ((k : ℝ) / 2 - 1 - 3/2) →
      orbitPN (p := p) w i s (4 * (0.0534 * k - 17/44)) := by
    intro s hs2
    rcases hk with rfl | rfl
    · rw [Nat.cast_ofNat] at hs2 ⊢
      apply fiveSquare hp hw hi
      norm_num at hs2 ⊢
      exact hs2
    · rw [Nat.cast_ofNat] at hs2 ⊢
      rcases peel (p := p) h2val hs2 (by norm_num) with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · refine sevenNear hp hw hi ?_ hb
        norm_num at ha ⊢
        exact ha
      · apply orbitPN_neg
        apply sevenNear hp hw hi
        · rw [show -s - 1 = -(s + 1) by ring]
          rw [show (7 : ℝ) / 2 - 1 - 1 = 7 / 2 - 2 by ring] at ha
          exact ha.neg
        · rw [show -s + 1 = -(s - 1) by ring]; exact hb.neg
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul] at h
  have hk' : 5/2 ≤ (k:ℝ)/2 := by rcases hk with rfl | rfl <;> norm_num
  rcases peel (p := p) h2val h hk' with ⟨ha, _⟩ | ⟨ha, _⟩
  · exact hsq_step ha
  · apply orbitPN_i hi
    apply hsq_step
    rw [mul_pow, hi, neg_one_mul, show -r ^ 2 - 1 = -(r ^ 2 + 1) by ring]
    exact ha.neg

end G45Large
end
