import Conjectures.Cuts.Refute9d23e16de781e80561548adf.GroupIntegralRelative

namespace P61.Base
noncomputable section

variable (B : Base) {n : ℕ} {k u : ℤ}

private theorem one_le_abs_int {z : ℤ} (hz : z ≠ 0) : 1 ≤ |(z : ℝ)| := by
  have h : (1 : ℤ) ≤ |z| := Int.add_one_le_of_lt (abs_pos.mpr hz)
  exact_mod_cast h

private theorem upper_height (hn : 0 < n) : 100 ≤ |(-B.α) ^ n| := by
  rw [abs_pow, abs_neg, abs_of_pos B.alpha_pos]
  have ht := pow_le_pow_right₀ (by linarith [B.alpha_ge] : 1 ≤ B.α) (Nat.succ_le_of_lt hn)
  rw [pow_one] at ht
  exact B.alpha_ge.trans ht

private theorem upper_norm (hn : 0 < n) (hu : u ≠ 0)
    (hle : |(u : ℝ)| ≤ |(k : ℝ)|) :
    1 ≤ |(k : ℝ) - u * (-B.α) ^ n| * |(k : ℝ) - u * B.q ^ n| := by
  have h₁ : (k : ℝ) - u * (-B.α) ^ n ≠ 0 := by
    intro he
    apply (B.irrational_neg_alpha_pow hn).ne_rational k u
    rw [eq_div_iff (by exact_mod_cast hu : (u : ℝ) ≠ 0), mul_comm]
    exact (sub_eq_zero.mp he).symm
  have h₂ : (k : ℝ) - u * B.q ^ n ≠ 0 := by
    have ht : |(u : ℝ) * B.q ^ n| < |(k : ℝ)| := by
      rw [abs_mul, abs_of_pos (pow_pos B.q_pos _)]
      exact lt_of_lt_of_le (mul_lt_of_lt_one_right
        (zero_lt_one.trans_le (one_le_abs_int hu)) (pow_lt_one₀ B.q_pos.le B.q_lt_one hn.ne')) hle
    intro he
    exact ht.ne (congrArg abs (sub_eq_zero.mp he).symm)
  let z : ℤ := k ^ 2 - k * u * B.freqTrace n + u ^ 2 * (-(B.b : ℤ)) ^ n
  have hz : (z : ℝ) = ((k : ℝ) - u * (-B.α) ^ n) * (k - u * B.q ^ n) := by
    have ht : (-(B.b : ℝ)) ^ n = (-B.α) ^ n * B.q ^ n := by
      rw [← mul_pow, neg_mul, B.hmul]
    unfold z
    push_cast
    rw [B.freqTrace_eq, ht]
    ring
  have hnz : z ≠ 0 := by
    intro he
    rw [he, Int.cast_zero] at hz
    exact mul_ne_zero h₁ h₂ hz.symm
  rw [← abs_mul, ← hz]
  exact one_le_abs_int hnz

private theorem upper_distance (hn : 0 < n) (hk : k ≠ 0)
    (hnear : |(-B.α) ^ n| ≤ 8 * |(k : ℝ)|)
    (hd : |(k : ℝ) / (-B.α) ^ n - u| ≤ 1 / 2) :
    1 ≤ 4 * |(k : ℝ) / (-B.α) ^ n - u| * |(k : ℝ)| ^ 2 := by
  let Y := (-B.α) ^ n
  let x := (k : ℝ) / Y
  have hY : 100 ≤ |Y| := B.upper_height hn
  have hy : 0 < |Y| := by linarith
  have hx : |x| * |Y| = |(k : ℝ)| := by
    rw [← abs_mul, show x * Y = (k : ℝ) by exact div_mul_cancel₀ _ (abs_pos.mp hy)]
  change |x - u| ≤ 1 / 2 at hd
  change 1 ≤ 4 * |x - u| * |(k : ℝ)| ^ 2
  change |Y| ≤ 8 * |(k : ℝ)| at hnear
  by_cases hu : u = 0
  · rw [hu, Int.cast_zero, sub_zero]
    have hlow : 1 / 8 ≤ |x| := by
      apply le_of_mul_le_mul_right _ hy
      rw [hx]
      linarith
    have hk2 : 2 ≤ |(k : ℝ)| ^ 2 := by nlinarith [show 2 ≤ |(k : ℝ)| by linarith]
    nlinarith only [mul_le_mul_of_nonneg_left hk2 (abs_nonneg x), hlow]
  have hk1 := one_le_abs_int hk
  have hu1 := one_le_abs_int hu
  have hdiff : |(u : ℝ)| - |x| ≤ 1 / 2 := by
    rw [abs_sub_comm] at hd
    exact (abs_sub_abs_le_abs_sub _ _).trans hd
  have hle : |(u : ℝ)| ≤ |(k : ℝ)| := by
    have hx2 : |x| * 2 ≤ |(k : ℝ)| :=
      (mul_le_mul_of_nonneg_left (by linarith : 2 ≤ |Y|) (abs_nonneg _)).trans_eq hx
    linarith
  have hb : |Y| ≤ 2 * |(k : ℝ)| := by
    have hlow := mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ |x|) hy.le
    linarith
  have hconj : |(k : ℝ) - u * B.q ^ n| ≤ 2 * |(k : ℝ)| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (pow_pos B.q_pos _)]
    have hm := mul_le_of_le_one_right (abs_nonneg (u : ℝ))
      (pow_le_one₀ B.q_pos.le B.q_lt_one.le (n := n))
    linarith
  have hnorm := B.upper_norm hn hu hle
  have he : |(k : ℝ) - u * Y| = |x - u| * |Y| := by
    rw [← abs_mul, sub_mul, show x * Y = (k : ℝ) from div_mul_cancel₀ _ (abs_pos.mp hy)]
  change 1 ≤ |(k : ℝ) - u * Y| * _ at hnorm
  rw [he, mul_assoc] at hnorm
  refine hnorm.trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hb hconj (abs_nonneg _) (by positivity)) (abs_nonneg _)) ?_
  exact le_of_eq (by ring)

theorem shiftUpperChord {i : ℕ × ℤ} {ℓ : ℕ} (hi : i.2 ≠ 0) (hj : i.1 < ℓ)
    (hl : B.α ^ ℓ ≤ 8 * B.mass i) :
    (B.mass i ^ 2)⁻¹ ≤ ‖1 - e (B.lam i / B.α ^ ℓ)‖ := by
  let k : ℤ := (-1) ^ ℓ * i.2
  let n := ℓ - i.1
  have hn : 0 < n := Nat.sub_pos_of_lt hj
  have hk : k ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hi
  have habs : |(k : ℝ)| = |(i.2 : ℝ)| := by
    unfold k
    push_cast
    rw [abs_mul, abs_neg_one_pow, one_mul]
  have he : i.1 + n = ℓ := Nat.add_sub_of_le hj.le
  have ha := B.alpha_pos
  have hpow : B.α ^ i.1 * B.α ^ n = B.α ^ ℓ := by rw [← pow_add, he]
  have hnear : |(-B.α) ^ n| ≤ 8 * |(k : ℝ)| := by
    rw [abs_pow, abs_neg, abs_of_pos ha, habs]
    apply le_of_mul_le_mul_left _ (pow_pos ha i.1)
    rw [hpow, mul_left_comm, ← B.mass_eq]
    exact hl
  have hx : B.lam i / B.α ^ ℓ = (k : ℝ) / (-B.α) ^ n := by
    rw [div_eq_div_iff (pow_ne_zero _ ha.ne') (pow_ne_zero _ (neg_ne_zero.mpr ha.ne')),
      lam, mul_right_comm, ← pow_add, he, neg_pow]
    unfold k
    push_cast
    ring
  let x := B.lam i / B.α ^ ℓ
  let z := round x
  have hd : |x - z| ≤ 1 / 2 := abs_sub_round x
  have ht : 1 ≤ 4 * |x - z| * |(k : ℝ)| ^ 2 := by
    change |B.lam i / B.α ^ ℓ - z| ≤ 1 / 2 at hd
    unfold x
    rw [hx] at hd ⊢
    exact B.upper_distance hn hk hnear hd
  have hu : e (x - z) = e x := by
    calc
      _ = e (x - z) * e z := by rw [e_int, mul_one]
      _ = e x := by rw [← e_add, sub_add_cancel]
  have hch := small_chord_lower hd
  rw [hu] at hch
  have hm : |(k : ℝ)| ≤ B.mass i := by
    rw [habs, B.mass_eq]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by linarith [B.alpha_ge]))
  have hp : 0 < B.mass i := zero_lt_one.trans_le ((one_le_abs_int hk).trans hm)
  rw [inv_le_iff_one_le_mul₀ (pow_pos hp 2)]
  exact ht.trans (mul_le_mul hch (pow_le_pow_left₀ (abs_nonneg _) hm 2)
    (sq_nonneg _) (norm_nonneg _))

end
end P61.Base
