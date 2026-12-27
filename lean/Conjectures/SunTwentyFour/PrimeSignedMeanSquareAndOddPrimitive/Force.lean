import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Criteria
import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Box
import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Chart

/- With allezgavin's S24.heads_low and MT.level_spec, compare the full
   chart to its common-prime rectangles using four valuation slices. -/
open Finset S24
open scoped Classical
namespace OP

private lemma force_small (hsmall : SmallEst) {T P L Y n r x y : ℕ} {u H : ℝ}
    (hT : 1000000 ≤ T) (hdef : L = MT.level T) (hL : 1 ≤ L)
    (hP : 1 ≤ P) (h3 : Y^3 ≤ P) (hf : Free n)
    (hr : 1 ≤ r) (hr' : r ≤ 4) (hrL : r ∣ L) (hu : 0 < u) (hH : 0 ≤ H)
    (hz : ∀ z ∈ rect L x y P P, goodHead P L n r z)
    (hdens : ∀ p : ℕ, p.Prime → T < p → ∀ D : ℕ, P ≤ D → D ≤ Qmax P →
      |MT.mainSum (L*p) n D| ≤ 64*u)
    (he : ∀ a b p j : ℕ, a < L*Y → b < L*Y → 1 ≤ p → p ≤ Y → j < 4 →
      |(err P L r n a b p j).re| < H)
    (p : ℕ) (hp : p ∈ (Ioc T Y).filter Nat.Prime) :
    (∑ z ∈ divBox (rect L x y P P) p, amount r n z) ≤
      512*u * ((divBox (rect L x y P P) p).card:ℝ) + 4*H := by
  obtain ⟨hi,hpr⟩ := mem_filter.mp hp
  obtain ⟨ht,hy⟩ := mem_Ioc.mp hi
  have hco : p.Coprime L := by
    rw [hdef]
    exact (MT.level_spec (by omega) hpr).mpr ht
  have hp3 := (Nat.pow_le_pow_left hy 3).trans h3
  let B := divBox (rect L x y P P) p
  let E := fun (j : ℕ) (z : Head) => if p^j ∣ n then
    (dilErr P L (L*p) r (p^j) n z).re else 0
  have hpoint (z : Head) (h : z ∈ B) :
      amount r n z ≤ 512*u + ∑ j ∈ range 4, E j z := by
    obtain ⟨hb,hd,hd'⟩ := mem_filter.mp h
    exact hsmall hP hr hr' hrL hf hpr hco hp3 hd hd' (hz z hb) hu (hdens p hpr ht)
  obtain ⟨a,b,ha,hb,heq⟩ := divBox_rect hco hpr.pos hL P x y
  have hLp := Nat.mul_le_mul_left L hy
  have hs (j : ℕ) (hj : j ∈ range 4) : (∑ z ∈ B, E j z) ≤ H := by
    by_cases h : p^j ∣ n
    · have hw := (abs_lt.mp (he a b p j (ha.trans_le hLp) (hb.trans_le hLp)
        hpr.pos hy (mem_range.mp hj))).2
      simpa only [B,E,ite_eq_left h,heq,err,Complex.re_sum] using hw.le
    · simpa only [E,ite_eq_right h,sum_const_zero] using hH
  calc
    _ ≤ ∑ z ∈ B, (512*u + ∑ j ∈ range 4, E j z) := sum_le_sum hpoint
    _ = 512*u * (B.card:ℝ) + ∑ j ∈ range 4, ∑ z ∈ B, E j z := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_comm (B.card:ℝ), sum_comm]
    _ ≤ 512*u * (B.card:ℝ) + ∑ _j ∈ range 4, H := add_le_add le_rfl (sum_le_sum hs)
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; norm_num [B]

private lemma force_total {T P L Y x y r n : ℕ} {u H : ℝ}
    (hT : 1000000 ≤ T) (hdef : L = MT.level T) (hL : 1 ≤ L)
    (hly : L*Y ≤ P) (hl : L ≤ P) (hu : 0 < u) (hH : 0 ≤ H)
    (hs : ∀ p ∈ (Ioc T Y).filter Nat.Prime,
      (∑ z ∈ divBox (rect L x y P P) p, amount r n z) ≤
      512*u * ((divBox (rect L x y P P) p).card:ℝ) + 4*H) :
    (∑ p ∈ (Ioc T Y).filter Nat.Prime, ∑ z ∈ divBox (rect L x y P P) p, amount r n z) ≤
      u * ((rect L x y P P).card:ℝ) / 2 + 4*Y*H := by
  let S := (Ioc T Y).filter Nat.Prime
  have hsc : S.card ≤ Y := by
    have h := card_filter_le (Ioc T Y) Nat.Prime
    rw [Nat.card_Ioc] at h
    exact h.trans (Nat.sub_le _ _)
  refine (sum_le_sum hs).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  apply add_le_add
  · linarith only [mul_le_mul_of_nonneg_left (small_card hT hdef hly hL hl x y) hu.le]
  · have hsc' : (S.card:ℝ) ≤ Y := by exact_mod_cast hsc
    exact (mul_le_mul_of_nonneg_right hsc' (by positivity : 0 ≤ 4*H)).trans_eq (by ring)

theorem force (hbase : BaseEst) (hsmall : SmallEst)
    (hcover : ∀ {P L T Y n r x y : ℕ} {u : ℝ}
    (_hL : 1 ≤ L) (_hY : 1 ≤ Y) (_hly : L*Y ≤ P) (_htop : n ≤ top P) (_hu : 0 < u)
    (_hτ : ∀ m : ℕ, 0 < m → m ≤ top P → (m.divisors.card:ℝ) ≤ u * Y / (64 * (L:ℝ)^2))
    (_hchart : ∀ z ∈ rect L x y P P, goodHead P L n r z ∧ 0 ≤ amount r n z ∧
      (0 < amount r n z → ∃ p : ℕ, p.Prime ∧ T < p ∧ p ≤ P ∧ p ∣ z.1 ∧ p ∣ z.2)),
    (∑ z ∈ rect L x y P P, amount r n z) ≤
    (∑ p ∈ (Ioc T Y).filter Nat.Prime, ∑ z ∈ divBox (rect L x y P P) p, amount r n z)
     + (u * ((rect L x y P P).card:ℝ)) / 4) : ForceEst := by
  intro T L P Y n u hT hdef hL hP hY hly h3 hn hf hrep hu hτ hd hd'
  have hlY : L ≤ L*Y := Nat.le_mul_of_pos_right L hY
  have hl := hlY.trans hly
  have hc := chooseChart hT hP hn hf hrep
  dsimp only at hc
  rw [← hdef] at hc
  obtain ⟨x,y,r,hx,hy,hr,hr',hrL,hchart⟩ := hc
  have hcov := hcover hL hY hly hn.2 hu hτ hchart
  let B := rect L x y P P
  let H := (P:ℝ)^2 * (u/(64*(L:ℝ)^2*Y))
  have hL0 : 0 < (L:ℝ) := by exact_mod_cast hL
  have hY0 : 0 < (Y:ℝ) := by exact_mod_cast hY
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  by_contra hnw
  have he (a b p j : ℕ) (ha : a < L*Y) (hb : b < L*Y)
      (hp : 1 ≤ p) (hp' : p ≤ Y) (hj : j < 4) :
      |(err P L r n a b p j).re| < H :=
    lt_of_not_ge fun hw => hnw ⟨a,b,r,p,j,ha,hb,hr,hr',hp,hp',hj,hw⟩
  have hs := force_small hsmall hT hdef hL hP h3 hf hr hr' hrL hu hH
    (x := x) (y := y) (fun z hz => (hchart z hz).1) hd' he
  have htot := force_total hT hdef hL hly hl hu hH hs
  have hunit : -H < ∑ z ∈ B, (dilErr P L L r 1 n z).re := by
    have h := (abs_lt.mp (he x y 1 0 (hx.trans_le hlY) (hy.trans_le hlY)
      le_rfl hY (by decide))).1
    simpa only [err, mul_one, pow_zero, Complex.re_sum, B] using h
  have hbot : 2*u*(B.card:ℝ) - H < ∑ z ∈ B, amount r n z := by
    have hb (z : Head) (hz : z ∈ B) :
        2*u + (dilErr P L L r 1 n z).re ≤ amount r n z :=
      hbase hP hr hr' hrL (hchart z hz).1 hd
    refine lt_of_lt_of_le ?_ (sum_le_sum hb)
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    linarith only [hunit]
  have hbudget : 16*Y*H ≤ u*(B.card:ℝ) := by
    calc
      _ = (P:ℝ)^2 * (u/(4*(L:ℝ)^2)) := by
        dsimp only [H]
        field_simp
        ring
      _ ≤ (2*(L:ℝ))^2 * (B.card:ℝ) * (u/(4*(L:ℝ)^2)) :=
        mul_le_mul_of_nonneg_right (heads_low hL hl x y) (by positivity)
      _ = _ := by field_simp; ring
  have hYH := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ Y by exact_mod_cast hY) hH
  dsimp only [B] at hbudget hbot
  linarith only [hH,hYH,hbudget,hbot,htot,hcov]

end OP
