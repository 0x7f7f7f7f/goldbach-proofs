import Conjectures.TriangleLogSaving.Zj01.Base

namespace ZJ

private lemma log_increment {m r : ℝ} {x y : ℂ} (hm : 0 < m) (hr : 0 ≤ r)
    (hx : m ≤ ‖x‖) (hy : m ≤ ‖y‖) (h : ‖x - y‖ ≤ r) :
    L x - L y ≤ Real.log (1 + r / m) := by
  unfold L
  rw [← Real.log_div (hm.trans_le hx).ne' (hm.trans_le hy).ne']
  apply Real.log_le_log (div_pos (hm.trans_le hx) (hm.trans_le hy))
  calc
    ‖x‖ / ‖y‖ ≤ (‖y‖ + r) / ‖y‖ := by
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      linarith [(norm_sub_norm_le x y).trans h]
    _ = 1 + r / ‖y‖ := by rw [add_div, div_self (hm.trans_le hy).ne']
    _ ≤ 1 + r / m := by gcongr

private lemma abs_increment {m r : ℝ} {x y : ℂ} (hm : 0 < m) (hr : 0 ≤ r)
    (hx : m ≤ ‖x‖) (hy : m ≤ ‖y‖) (h : ‖x - y‖ ≤ r) :
    |L x - L y| ≤ Real.log (1 + r / m) := by
  refine abs_sub_le_iff.mpr ⟨log_increment hm hr hx hy h, log_increment hm hr hy hx ?_⟩
  rwa [norm_sub_rev]

private lemma log_square {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t ^ 2) ≤ 4 * Real.log (1 + t) ^ 2 := by
  have h := Real.le_log_one_add_of_nonneg ht
  rcases le_total t 1 with ht1 | ht1
  · have hl : t / 2 ≤ Real.log (1 + t) := by
      apply le_trans _ h
      rw [le_div_iff₀ (by positivity : 0 < t + 2)]
      nlinarith
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ t / 2) hl 2
    have hu := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + t ^ 2)
    linarith
  · have hl : 1 / 2 ≤ Real.log (1 + t) := by
      apply le_trans _ h
      rw [le_div_iff₀ (by positivity : 0 < t + 2)]
      linarith
    have hu := Real.log_le_log (by positivity : 0 < 1 + t ^ 2)
      (show 1 + t ^ 2 ≤ (1 + t) ^ 2 by linarith)
    rw [Real.log_pow] at hu
    push_cast at hu
    nlinarith

private lemma h_min (r x y : ℝ) : H r (min x y) ≤ H r x + H r y := by
  unfold H
  rcases le_total x y with h | h
  · rw [min_eq_left h]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [min_eq_right h]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem point (r : ℝ) (hr : 0 < r) (a b z : ℂ) (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r)
    (hz : z.re ≠ 0) (hza : (z+a).re ≠ 0) (hzb : (z+b).re ≠ 0)
    (hzab : (z+a+b).re ≠ 0) :
    D a b z ≤ 20 * (H r z.re + H r (z+a).re + H r (z+b).re + H r (z+a+b).re) := by
  let m := min (min |z.re| |(z+a).re|) (min |(z+b).re| |(z+a+b).re|)
  have hm : 0 < m := lt_min (lt_min (abs_pos.mpr hz) (abs_pos.mpr hza))
    (lt_min (abs_pos.mpr hzb) (abs_pos.mpr hzab))
  have h0 : m ≤ ‖z‖ :=
    le_trans (min_le_left _ _) ((min_le_left _ _).trans (Complex.abs_re_le_norm _))
  have h1 : m ≤ ‖z+a‖ :=
    le_trans (min_le_left _ _) ((min_le_right _ _).trans (Complex.abs_re_le_norm _))
  have h2 : m ≤ ‖z+b‖ :=
    le_trans (min_le_right _ _) ((min_le_left _ _).trans (Complex.abs_re_le_norm _))
  have h3 : m ≤ ‖z+a+b‖ :=
    le_trans (min_le_right _ _) ((min_le_right _ _).trans (Complex.abs_re_le_norm _))
  have hsingle : (L (z+a) - L z)^2 ≤ Real.log (1 + r / m)^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    exact abs_increment hm hr.le h1 h0 (by simpa using ha)
  -- The two products differ only by the quadratic term.
  have hprod : |L ((z+a+b)*z) - L ((z+a)*(z+b))| ≤ Real.log (1 + r^2 / m^2) := by
    apply abs_increment (sq_pos_of_pos hm) (sq_nonneg _)
    · rw [norm_mul, sq]
      exact mul_le_mul h3 h0 hm.le (norm_nonneg _)
    · rw [norm_mul, sq]
      exact mul_le_mul h1 h2 hm.le (norm_nonneg _)
    · rw [show (z+a+b)*z - (z+a)*(z+b) = -(a*b) by ring, norm_neg, norm_mul, sq]
      exact mul_le_mul ha hb (norm_nonneg _) hr.le
  have hmixed : |L (z+a+b) - L (z+a) - L (z+b) + L z| ≤
      4 * Real.log (1 + r / m)^2 := by
    rw [← div_pow] at hprod
    refine le_trans ?_ (hprod.trans (log_square (div_pos hr hm).le))
    unfold L
    rw [norm_mul, norm_mul, Real.log_mul (hm.trans_le h3).ne' (hm.trans_le h0).ne',
      Real.log_mul (hm.trans_le h1).ne' (hm.trans_le h2).ne']
    exact le_of_eq (congrArg (fun t : ℝ => |t|) (by ring))
  have htotal : Real.log (1 + r / m)^2 ≤
      H r z.re + H r (z+a).re + H r (z+b).re + H r (z+a+b).re := by
    have aux : H r m ≤ H r |z.re| + H r |(z+a).re| + (H r |(z+b).re| + H r |(z+a+b).re|) :=
      (h_min r _ _).trans (add_le_add (h_min r _ _) (h_min r _ _))
    simpa only [H, abs_of_pos hm, abs_abs, add_assoc] using aux
  unfold D
  linarith [sq_nonneg (Real.log (1 + r / m))]

end ZJ
