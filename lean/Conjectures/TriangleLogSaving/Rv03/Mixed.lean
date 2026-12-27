import Conjectures.TriangleLogSaving.SM12.JLog

/-!
Four-corner estimates for RV03. Here a,b,c,d are the values at 00,10,01,11,
in that order. The input rectangle is additive for the field, but not for the
zero statistics. Products turn the mixed logarithm into a single difference.
-/

noncomputable section
namespace TriangleRv03
open scoped InnerProductSpace

def rect {E : Type*} [AddGroup E] (a b c d : E) := a + d - (b + c)
def lg (a : ℂ) := Real.log ‖a‖
def spike (a : ℂ) := ‖a‖ ^ (-(7/4) : ℝ)
def budget (P : ℝ) (a b c : ℂ) := 1 + P * ‖b-a‖^2 + P^2 * ‖c-a‖^2
def loss (a b c d : ℂ) := (1 + spike a) + (1 + spike b) + (1 + spike c) + (1 + spike d)

private def halfPole (a : ℂ) := ‖a‖ ^ (-(3/4) : ℝ)
private def pole (a : ℂ) := ‖a‖ ^ (-(3/2) : ℝ)

lemma spike_nn (a : ℂ) : 0 ≤ spike a := Real.rpow_nonneg (norm_nonneg _) _
lemma budget_one {P : ℝ} (hP : 0 < P) (a b c : ℂ) : 1 ≤ budget P a b c := by
  unfold budget
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
lemma budget_nn {P : ℝ} (hP : 0 < P) (a b c : ℂ) : 0 ≤ budget P a b c :=
  zero_le_one.trans (budget_one hP a b c)
lemma loss_nn (a b c d : ℂ) : 0 ≤ loss a b c d := by
  unfold loss spike
  positivity

private lemma halfPole_sq (a : ℂ) : halfPole a ^ 2 = pole a := by
  unfold halfPole pole
  rw [← Real.rpow_mul_natCast (norm_nonneg _)]
  norm_num

private lemma pole_le (a : ℂ) (ha : a ≠ 0) : pole a ≤ 1 + spike a := by
  rcases le_total ‖a‖ 1 with h | h
  · exact le_add_of_nonneg_of_le zero_le_one
      (Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr ha) h (by norm_num))
  · exact (Real.rpow_le_one_of_one_le_of_nonpos h (by norm_num : (-(3/2) : ℝ) ≤ 0)).trans
      (le_add_of_nonneg_right (spike_nn a))

private lemma pole_young (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    pole a * r ≤ spike a + r ^ 7 := by
  have hc : Real.HolderConjugate (7/6) 7 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hy := Real.young_inequality_of_nonneg
    (show 0 ≤ pole a from Real.rpow_nonneg (norm_nonneg _) _) hr hc
  have he : pole a ^ (7/6 : ℝ) = spike a := by
    unfold pole spike
    rw [← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [he, show (7:ℝ) = ((7:ℕ):ℝ) by norm_num, Real.rpow_natCast] at hy
  linarith [spike_nn a, pow_nonneg hr 7]

private lemma raw_log {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    |lg a - lg b| ≤ (4/3:ℝ) * ‖a-b‖ ^ (3/4:ℝ) * (halfPole a + halfPole b) := by
  have h := Mesh12.Jensen.log_est (δ := 3/4) (by norm_num) (by norm_num)
    (norm_pos_iff.mpr ha) (norm_pos_iff.mpr hb)
  rw [show 1 / (3/4:ℝ) = 4/3 by norm_num] at h
  unfold lg halfPole
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_
    (by norm_num)) (by positivity))
  exact Real.rpow_le_rpow (abs_nonneg _) (abs_norm_sub_norm_le _ _) (by norm_num)

private lemma prod_pole (a b : ℂ) : 2 * halfPole (a*b) ≤ pole a + pole b := by
  rw [← halfPole_sq, ← halfPole_sq b]
  have h : halfPole (a*b) = halfPole a * halfPole b := by
    unfold halfPole
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  rw [h]
  linarith [sq_nonneg (halfPole a - halfPole b)]

private lemma raw_rect {a b c d : ℂ} (h : a+d=b+c)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    |rect (lg a) (lg b) (lg c) (lg d)| ≤
      (‖b-a‖ * ‖c-a‖) ^ (3/4:ℝ) * (pole a + pole b + pole c + pole d) := by
  have hm : a*d - b*c = -((b-a)*(c-a)) := by linear_combination a * h
  have he {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : lg x + lg y = lg (x*y) := by
    rw [lg, lg, lg, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)]
  rw [rect, he ha hd, he hb hc]
  apply (raw_log (mul_ne_zero ha hd) (mul_ne_zero hb hc)).trans
  rw [hm, norm_neg, norm_mul, mul_comm (4/3:ℝ), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hn (z : ℂ) : 0 ≤ pole z := Real.rpow_nonneg (norm_nonneg _) _
  linarith only [prod_pole a d, prod_pole b c, hn a, hn b, hn c, hn d]

private lemma scaled_prod {P : ℝ} (hP : 0 < P) (a b c : ℂ) :
    (‖b-a‖ * ‖c-a‖) ^ (3/4:ℝ) ≤ P ^ (-(9/8):ℝ) * budget P a b c := by
  let B := budget P a b c
  have hB : 1 ≤ B := budget_one hP _ _ _
  have hb : P * ‖b-a‖^2 ≤ B := le_add_of_le_of_nonneg
    (le_add_of_nonneg_left zero_le_one) (by positivity)
  have hc : P^2 * ‖c-a‖^2 ≤ B := le_add_of_nonneg_left (by positivity)
  have h : P^3 * (‖b-a‖ * ‖c-a‖)^2 ≤ B^2 := by
    rw [show P^3 * (‖b-a‖ * ‖c-a‖)^2 = P * ‖b-a‖^2 * (P^2 * ‖c-a‖^2) by ring,
      sq B]
    exact mul_le_mul hb hc (by positivity) (zero_le_one.trans hB)
  have h' := Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 3/8)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul hP.le, ← Real.rpow_natCast_mul (by positivity : 0 ≤ ‖b-a‖ * ‖c-a‖),
    ← Real.rpow_natCast_mul (zero_le_one.trans hB),
    show ((3:ℕ):ℝ) * (3/8) = 9/8 by norm_num,
    show ((2:ℕ):ℝ) * (3/8) = 3/4 by norm_num] at h'
  rw [Real.rpow_neg hP.le, ← div_eq_inv_mul, le_div_iff₀ (by positivity), mul_comm]
  exact h'.trans (Real.rpow_le_self_of_one_le hB (by norm_num))

private lemma scaled_sq {P : ℝ} (hP : 0 < P) (a b : ℂ) :
    (‖b-a‖ ^ (3/4:ℝ))^2 ≤ P ^ (-(3/4):ℝ) * (1 + P * ‖b-a‖^2) := by
  have hh := Real.rpow_le_rpow (by positivity) (le_add_of_nonneg_left zero_le_one :
    P * ‖b-a‖^2 ≤ 1 + P * ‖b-a‖^2) (by norm_num : (0:ℝ) ≤ 3/4)
  rw [Real.mul_rpow hP.le (by positivity), ← Real.rpow_natCast_mul (norm_nonneg _)] at hh
  rw [Real.rpow_neg hP.le, ← div_eq_inv_mul, le_div_iff₀ (by positivity),
    ← Real.rpow_mul_natCast (norm_nonneg _), mul_comm (3/4:ℝ), mul_comm]
  exact hh.trans (Real.rpow_le_self_of_one_le (le_add_of_nonneg_right (by positivity))
    (by norm_num))

lemma mixed_log {P : ℝ} (hP : 0 < P) {a b c d : ℂ} (h : a+d=b+c)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    |rect (lg a) (lg b) (lg c) (lg d)| ≤
      P ^ (-(9/8):ℝ) * budget P a b c * loss a b c d := by
  apply (raw_rect h ha hb hc hd).trans
  apply mul_le_mul (scaled_prod hP a b c) _ _ (mul_nonneg (by positivity) (budget_nn hP _ _ _))
  · exact add_le_add (add_le_add (add_le_add (pole_le _ ha) (pole_le _ hb))
      (pole_le _ hc)) (pole_le _ hd)
  · unfold pole
    positivity

lemma mixed_log_mul {P : ℝ} (hP : 0 < P) {a b c d : ℂ} (h : a+d=b+c)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    |rect (lg a) (lg b) (lg c) (lg d)| * r ≤
      P ^ (-(9/8):ℝ) * budget P a b c * (loss a b c d + 4 * r^7) := by
  apply (mul_le_mul_of_nonneg_right (raw_rect h ha hb hc hd) hr).trans
  rw [mul_assoc]
  apply mul_le_mul (scaled_prod hP a b c) _ _ (mul_nonneg (by positivity) (budget_nn hP _ _ _))
  · unfold loss
    linarith only [pole_young a hr, pole_young b hr, pole_young c hr, pole_young d hr]
  · unfold pole
    positivity

lemma edge_log_sq {P : ℝ} (hP : 0 < P) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    |lg b - lg a|^2 ≤ 4 * (P ^ (-(3/4):ℝ) * (1 + P * ‖b-a‖^2)) *
      (2 + spike a + spike b) := by
  have h : (halfPole b + halfPole a)^2 ≤ 2*(2 + spike a + spike b) := by
    linarith [sq_nonneg (halfPole b - halfPole a), halfPole_sq a, halfPole_sq b,
      pole_le a ha, pole_le b hb]
  apply (pow_le_pow_left₀ (abs_nonneg _) (raw_log hb ha) 2).trans
  rw [mul_pow, mul_pow]
  apply (mul_le_mul
    (mul_le_mul_of_nonneg_left (scaled_sq hP a b) (sq_nonneg (4/3:ℝ)))
    h (sq_nonneg _) (by positivity)).trans
  rw [← mul_assoc, mul_right_comm _ _ (2:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    (by have := spike_nn a; have := spike_nn b; positivity)

lemma mixed_norm_sq (a b c d : ℂ) :
    |rect (‖a‖^2) (‖b‖^2) (‖c‖^2) (‖d‖^2)| ≤
      ‖rect a b c d‖ * (‖a‖ + ‖b‖ + ‖c‖ + ‖d‖) + 2 * ‖b-a‖ * ‖c-a‖ := by
  let s := b + c - a
  have hs : ‖s‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
    refine (norm_sub_le (b+c) a).trans ?_
    linarith [norm_add_le b c]
  have he : rect a b c d = d - s := by unfold rect s; abel
  have hi : rect (‖a‖^2) (‖b‖^2) (‖c‖^2) (‖d‖^2) =
      (‖d‖^2 - ‖s‖^2) + 2 * ⟪b-a,c-a⟫_ℝ := by
    rw [show s = b + (c-a) by unfold s; abel, norm_add_sq_real, inner_sub_left,
      show ‖c‖^2 = ‖a + (c-a)‖^2 by rw [show a+(c-a) = c by abel],
      norm_add_sq_real a (c-a)]
    unfold rect
    ring
  rw [hi, he]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [sq_sub_sq, mul_comm (‖d‖ + ‖s‖), abs_mul, abs_of_nonneg (le_add_of_le_of_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (abs_norm_sub_norm_le _ _) (by linarith)
      (by positivity) (norm_nonneg _)
  · rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)

end TriangleRv03
