import Mathlib

/- Four ranges for the ratio y.  On the central ranges we absorb the
logarithmic terms by polynomial majorants, avoiding a fine subdivision. -/
noncomputable section
namespace CubesFive
open Real

private lemma outside_price : log (9/5) ≤ 0.588 := by
  rw [show (9:ℝ)/5 = 3^2/5 by norm_num, log_div (by norm_num) (by norm_num),
      log_pow, Nat.cast_ofNat]
  linarith only [log_three_lt_d9, log_five_gt_d9]

private lemma central_price : log (24/5) ≤ 1.569 := by
  rw [show (24:ℝ)/5 = (2^3*3)/5 by norm_num, log_div (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num), log_pow, Nat.cast_ofNat]
  linarith only [log_two_lt_d9, log_three_lt_d9, log_five_gt_d9]

private lemma decade_price : log 10 ≤ 2.303 := by
  rw [show (10:ℝ) = 2*5 by norm_num, log_mul (by norm_num) (by norm_num)]
  linarith only [log_two_lt_d9, log_five_lt_d9]

private lemma lower_tail {y : ℝ} (hy : 0 < y) (hu : y ≤ 1/10) :
    log (y+1+√y*√(√(y^2+4)+2)) ≤ 0.588 := by
  have hr : √(y^2+4) ≤ 2.01 := sqrt_le_iff.mpr ⟨by norm_num, by linarith only [pow_le_pow_left₀ hy.le hu 2]⟩
  have hs : √(√(y^2+4)+2) ≤ 2.01 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have ht : √y ≤ 0.32 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  apply le_trans _ outside_price
  apply log_le_log (by positivity)
  linarith only [hu, mul_le_mul ht hs (sqrt_nonneg _) (by norm_num)]

private lemma upper_tail {y : ℝ} (hl : 7/2 ≤ y) :
    log (√(y^2+4)+2) ≤ 0.588 + log y := by
  have hy : 0 < y := by linarith
  have hr : √(y^2+4) ≤ (9/5)*y-2 := by
    refine sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith only [mul_nonneg hy.le (sub_nonneg.mpr hl)]
  have h := log_le_log (by positivity : 0 < √(y^2+4)+2)
    (show √(y^2+4)+2 ≤ (9/5)*y by linarith)
  rw [log_mul (by norm_num) hy.ne'] at h
  linarith only [h, outside_price]

private lemma central_cube {y : ℝ} (hl : 1/10 ≤ y) (hu : y ≤ 11/10) :
    3 * log (y^2+1+y*√(y^2+4)) ≤ 4.606 + log y := by
  have hy : 0 < y := by linarith
  have hr : √(y^2+4) ≤ 2.3 := sqrt_le_iff.mpr ⟨by norm_num, by linarith only [pow_le_pow_left₀ hy.le hu 2]⟩
  have ht : y^2+1+y*√(y^2+4) ≤ 1+3.4*y := by
    nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hu hr) hy.le]
  have hc : (1+3.4*y)^3 ≤ 10^2*y := by
    have hq := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
    have ht' := mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hu)
    nlinarith only [hq, ht', hu]
  have h := log_le_log (by positivity)
    ((pow_le_pow_left₀ (by positivity) ht 3).trans hc)
  rw [log_pow, log_mul (by norm_num) hy.ne', log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
  linarith only [h, decade_price]

private lemma central_square {y : ℝ} (hl : 11/10 ≤ y) (hu : y ≤ 7/2) :
    log (y^2+4) ≤ 1.569 + log y := by
  have hy : 0 < y := by linarith
  have ht : y^2+4 ≤ (24/5)*y := by
    nlinarith only [hl, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  have h := log_le_log (by positivity) ht
  rw [log_mul (by norm_num) hy.ne'] at h
  linarith only [h, central_price]

set_option maxHeartbeats 4000000 in
theorem limits {A B y C D : ℝ} {k : ℕ} (hk : k ≤ 1)
    (hy : 0 < y) (he : log y = A-B)
    (hc : C ≤ if k=0 then 0.29654 else 0.19624)
    (hd : D ≤ if k=0 then 0.51824 else 0.43662)
    (h1 : 0.02918*B + 0.36248*(A-B) ≤ C + log (y^2+4)/4)
    (h2 : 0.02918*B + 0.08335*(A-B) ≤ C + log (y^2+1+y*√(y^2+4))/4)
    (h3 : 0.02866*B + 0.27866*(A-B) ≤ D + log (√(y^2+4)+2)/4)
    (h4 : 0.02866*B ≤ D + log (y+1+√y*√(√(y^2+4)+2))/4) :
    2*A+3*k*log 3 < (if k=0 then 68 else 64)*log 2 ∧
    4*B < (if k=0 then 135 else 120)*log 2 := by
  have cases_k : k = 0 ∨ k = 1 := by omega
  suffices ((0.02918*A ≤ C+0.387 ∧ 0.02918*B ≤ C+0.384) ∨
      (0.02866*A ≤ D+0.147 ∧ 0.02866*B ≤ D+0.147)) by
    rcases this with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> rcases cases_k with rfl | rfl <;>
      norm_num at hc hd ⊢ <;> constructor <;>
      linarith only [ha,hb,hc,hd,log_two_gt_d9,log_three_lt_d9]
  rcases le_total y (1/10) with hu | hl
  · right
    have ha := log_nonpos hy.le (by linarith : y ≤ 1)
    constructor <;> linarith only [he,ha,h4,lower_tail hy hu]
  rcases le_total y (11/10) with hu | hm
  · left
    have ha : log y ≤ 0.1 := by linarith only [log_le_sub_one_of_pos hy, hu]
    have hb : -2.303 ≤ log y := by
      have h := log_le_log (by norm_num) hl
      rw [one_div,log_inv] at h
      linarith only [h, decade_price]
    constructor <;> linarith only [he,ha,hb,h2,central_cube hl hu]
  rcases le_total y (7/2) with hu | hf
  · left
    have hg : 0.09 ≤ log y := by
      have h := log_le_log (by norm_num) hm
      have hb := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 11/10)
      norm_num at hb
      linarith only [h,hb]
    constructor <;> linarith only [he,hg,h1,central_square hm hu]
  · right
    have ha : 0 ≤ log y := log_nonneg (by linarith)
    constructor <;> linarith only [he,ha,h3,upper_tail hf]

end CubesFive
end
