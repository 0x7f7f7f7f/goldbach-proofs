import Conjectures.TriangleLogSaving.Zn01.Defs
/- Uses ZK03 moment terminology by allezgavin. -/
noncomputable section
open MeasureTheory Filter ZE QuartZ Finset
open scoped Real
namespace LogGrid

private def wave (t : ℝ) : ℂ := Complex.exp (t * Complex.I)
private def zz (L : ℕ) (x : ℝ) : ℂ := ((-A x : ℝ) : ℂ) * wave (L*x)
private def ww (L : ℕ) (x : ℝ) : ℂ := U L x + V L x * Complex.I

private theorem a_bounds (x : ℝ) : 0 ≤ A x ∧ A x ≤ 1 := by
  unfold A
  constructor <;> linarith [Real.neg_one_le_cos x, Real.cos_le_one x]

private theorem wave_norm (t : ℝ) : ‖wave t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

private theorem wave_pow (t : ℝ) (n : ℕ) : wave t ^ n = wave (n*t) := by
  unfold wave
  rw [← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

private theorem zz_norm (L : ℕ) (x : ℝ) : ‖zz L x‖ = A x := by
  rw [zz, norm_mul, wave_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (a_bounds x).1]

private theorem tt (L n : ℕ) (x : ℝ) :
    term L n x = (2 * ww L x * zz L x ^ n).re := by
  rw [zz, mul_pow, wave_pow, ← Complex.ofReal_pow]
  simp only [ww, wave, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.re_ofNat,
    Complex.im_ofNat, term]
  ring

private theorem exact_sum (z w : ℂ) (N : ℕ) (hz : 1-z ≠ 0) :
    (∑ j ∈ range N, ∑ n ∈ range (N+j), 2*w*z^(n+1)) =
    (N : ℂ) * (2*w*z/(1-z)) - 2*w*z^(N+1)*(1-z^N)/(1-z)^2 := by
  have sm (k : ℕ) : ∑ n ∈ range k, 2*w*z^(n+1) = 2*w*z*(1-z^k)/(1-z) := by
    rw [eq_div_iff hz, ← geom_sum_mul_neg z, ← mul_assoc, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
  simp_rw [sm, pow_add z N, mul_sub, mul_one, sub_div]
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div]
  simp_rw [← mul_assoc]
  rw [← mul_sum, show ∑ j ∈ range N, z^j = (1-z^N)/(1-z) from
    (eq_div_iff hz).2 (geom_sum_mul_neg z N), pow_succ]
  field_simp


private theorem main_pos (L : ℕ) (x : ℝ) (hz : 1 - zz L x ≠ 0)
    (hp : 0 ≤ U L x * (1-(A x)^2) + 2*A x*V L x*Real.sin (L*x)) :
    0 ≤ U L x + (2*ww L x*zz L x/(1-zz L x)).re := by
  have hsq : (zz L x).re * (zz L x).re + (zz L x).im * (zz L x).im = A x ^ 2 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, zz_norm]
  have hi : (zz L x).im = - A x * Real.sin (L*x) := by
    rw [zz, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, wave, Complex.exp_ofReal_mul_I_im]
  have hp' : 0 < Complex.normSq (1 - zz L x) := by
    rw [← Complex.sq_norm]
    exact sq_pos_of_pos (norm_pos_iff.mpr hz)
  rw [Complex.div_re, ← add_div]
  apply (mul_nonneg_iff_of_pos_right hp').mp
  rw [add_mul, div_mul_cancel₀ _ hp'.ne']
  simp only [ww, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im]
  linear_combination hp + U L x * hsq + 2 * V L x * hi

private theorem grid_lower (L N : ℕ) (x : ℝ) (hz : 1 - zz L x ≠ 0)
    (hp : 0 ≤ U L x * (1-(A x)^2) + 2*A x*V L x*Real.sin (L*x)) :
    -(4*‖ww L x‖*(A x)^N / ‖1-zz L x‖^2) ≤
      ∑ j ∈ range N, polySum L (N+j) x := by
  let z := zz L x
  let w := ww L x
  have h : ‖2*w*z^(N+1)*(1-z^N)/(1-z)^2‖ ≤ 4*‖w‖*(A x)^N / ‖1-z‖^2 := by
    have h1 : ‖1-z^N‖ ≤ 2 := by
      apply (norm_sub_le _ _).trans
      rw [norm_one, norm_pow, show ‖z‖ = A x from zz_norm L x]
      linarith [pow_le_one₀ (a_bounds x).1 (a_bounds x).2 (n := N)]
    rw [norm_div, norm_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, show ‖z‖ = A x from zz_norm L x,
      Complex.norm_two, pow_succ]
    have ha := (a_bounds x).1
    calc
      _ ≤ 2 * ‖w‖ * (A x ^ N * 1) * 2 := by gcongr; exact (a_bounds x).2
      _ = _ := by ring
  simp only [polySum, tt]
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  simp_rw [← Complex.re_sum]
  rw [ exact_sum _ _ _ hz,
    Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  have hm := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (main_pos L x hz hp)
  have hh := (Complex.re_le_norm _).trans h
  unfold w z at hh
  linarith


private theorem ww_bound (L : ℕ) (x : ℝ) (hl : 100 ≤ (L : ℝ)) :
    ‖ww L x‖ ≤ 6/(L:ℝ) + 2*(1-A x) := by
  have h : 0 < (L : ℝ) := by linarith
  have ha : |Real.cos (angle L)-1| ≤ 4/(L:ℝ) := by
    have he := Real.abs_cos_sub_cos_le (angle L) 0
    rw [Real.cos_zero, sub_zero, angle, abs_of_pos (by positivity : 0 < π / (L:ℝ))] at he
    exact he.trans (div_le_div_of_nonneg_right Real.pi_lt_four.le h.le)
  have hb : 1/2 ≤ A (angle L) := by
    have h4 : 4/(L:ℝ) ≤ 1 := (div_le_iff₀ h).2 (by linarith)
    unfold A
    linarith [(abs_le.mp ha).1]
  have hg : |gain L| ≤ 1/(L:ℝ) := by
    have hp : 0 < 2*A (angle L)*L := by
      have : 0 < A (angle L) := by linarith
      positivity
    rw [gain, abs_of_nonneg (div_nonneg (sub_nonneg.mpr (a_bounds _).2) hp.le)]
    rw [div_le_div_iff₀ hp h]
    nlinarith
  have hv : |V L x| ≤ 2/(L:ℝ) := by
    rw [V, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1 + A x by linarith [(a_bounds x).1])]
    have hax : 1+A x ≤ 2 := by linarith [(a_bounds x).2]
    calc
      _ ≤ 1/(L:ℝ)*2*1 := by
        have h0 : 0 ≤ 1 + A x := by linarith [(a_bounds x).1]
        gcongr
        exact Real.abs_sin_le_one _
      _ = _ := by ring
  have hu : |U L x| ≤ 4/(L:ℝ) + 2*(1-A x) := by
    rw [U]
    apply (abs_sub_le _ 1 _).trans
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one x))]
    unfold A
    linarith
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  linarith [show 6/(L:ℝ) = 4/L + 2/L by ring]

private theorem near_den (L : ℕ) (x : ℝ)
    (he : (1-A x)*(16*(L:ℝ)^2) ≤ 1) : 1 ≤ ‖1-zz L x‖ := by
  have sq : ‖1-wave x‖^2 = 4*(1-A x) := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, wave, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, A]
    nlinarith [Real.sin_sq_add_cos_sq x]
  have hpow : ‖1-wave (L*x)‖ ≤ 1 := by
    rw [← wave_pow, ← geom_sum_mul_neg, norm_mul]
    have hc : ‖∑ i ∈ range L, wave x ^ i‖ ≤ (L:ℝ) := by
      apply (norm_sum_le _ _).trans
      simp [norm_pow, wave_norm]
    apply (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans
    have he' : ((L:ℝ)*‖1-wave x‖)^2 ≤ 1 := by
      rw [mul_pow, sq]
      nlinarith
    nlinarith
  have hr : 0 ≤ (wave (L*x)).re := by
    have ht := (Complex.re_le_norm _).trans hpow
    rw [Complex.sub_re, Complex.one_re] at ht
    linarith
  apply le_trans _ (Complex.re_le_norm _)
  rw [Complex.sub_re, Complex.one_re, zz, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul]
  nlinarith [mul_nonneg (a_bounds x).1 hr]


private theorem log_lower (L : ℕ) (hl : 100 ≤ (L : ℝ)) :
    1 ≤ Real.log L := by
  rw [← Real.exp_le_exp, Real.exp_log (by linarith : 0 < (L:ℝ))]
  linarith [Real.exp_one_lt_d9]

private theorem far_decay (L : ℕ) (x : ℝ) (hl : 100 ≤ (L : ℝ))
    (he : 1 ≤ (1-A x)*(16*(L:ℝ)^2)) :
    A x^limitN L ≤ ((L:ℝ)^6)⁻¹ := by
  have h : 0 < (L : ℝ) := by linarith
  have hn : 512*(L:ℝ)^2*Real.log L ≤ limitN L := Nat.le_ceil _
  have hlog := log_lower L hl
  have ha := (a_bounds x).2
  have hb : (limitN L:ℝ) * (A x-1) ≤ -(6*Real.log L) := by
    have hl' : 0 ≤ Real.log L := by linarith
    linarith [mul_le_mul_of_nonneg_right he hl',
      mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr ha)]
  calc
    _ ≤ (Real.exp (A x-1))^limitN L := by
      apply pow_le_pow_left₀ (a_bounds x).1 _ _
      linarith [Real.add_one_le_exp (A x-1)]
    _ = Real.exp ((limitN L:ℝ) * (A x-1)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-(6*Real.log L)) := Real.exp_le_exp.mpr hb
    _ = _ := by
      rw [Real.exp_neg, show (6 : ℝ) = ↑(6 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log h]


theorem tailgrid (L : ℕ) (hL : 100 ≤ L)
    (hpos : ∀ x : ℝ, 0 ≤ U L x * (1-(A x)^2) + 2*A x*V L x*Real.sin (L*x)) (x : ℝ) :
    -(1/(L:ℝ)^3) * (limitN L : ℝ) ≤ ∑ j ∈ range (limitN L), polySum L (limitN L+j) x := by
  have hl : 100 ≤ (L : ℝ) := by exact_mod_cast hL
  have h : 0 < (L : ℝ) := by linarith
  have hn : 512*(L:ℝ)^2*Real.log L ≤ limitN L := Nat.le_ceil _
  have hb : 256/(L:ℝ) ≤ 1/(L:ℝ)^3 * (limitN L:ℝ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 1/(L:ℝ)^3))
    field_simp
    linarith [log_lower L hl]
  rw [neg_mul]
  apply le_trans (neg_le_neg hb)
  have hw := ww_bound L x hl
  have ha := (a_bounds x).1
  by_cases he : (1-A x)*(16*(L:ℝ)^2) ≤ 1
  · have hd := near_den L x he
    have hh : 0 < ‖1-zz L x‖ := by linarith
    apply le_trans _ (grid_lower L (limitN L) x (norm_pos_iff.mp hh) (hpos x))
    apply neg_le_neg
    have ha' : 1-A x ≤ 1/(L:ℝ) := by
      rw [le_div_iff₀ h]
      have hp : 0 ≤ 1-A x := sub_nonneg.mpr (a_bounds x).2
      linarith [mul_le_mul_of_nonneg_left (show (L:ℝ) ≤ 16*L^2 by nlinarith) hp]
    have hw' : ‖ww L x‖ ≤ 8/(L:ℝ) := by
      linarith [show 8/(L:ℝ) = 6/L + 2*(1/L) by ring]
    have hp := pow_le_one₀ ha (a_bounds x).2 (n := limitN L)
    calc
      _ ≤ 4 * (8/(L:ℝ)) * 1 / (1:ℝ)^2 := by gcongr
      _ ≤ _ := by field_simp; norm_num
  · have hd : 1/(16*(L:ℝ)^2) ≤ ‖1-zz L x‖ := by
      have hd' := norm_sub_norm_le (1:ℂ) (zz L x)
      rw [norm_one, zz_norm] at hd'
      exact le_trans ((div_le_iff₀ (by positivity)).2 (le_of_not_ge he)) hd'
    have hh : 0 < ‖1-zz L x‖ := lt_of_lt_of_le (by positivity) hd
    apply le_trans _ (grid_lower L (limitN L) x (norm_pos_iff.mp hh) (hpos x))
    apply neg_le_neg
    have hp := far_decay L x hl (le_of_not_ge he)
    have hw' : ‖ww L x‖ ≤ 3 := by
      have h6 : 6/(L:ℝ) ≤ 1 := (div_le_iff₀ h).2 (by linarith)
      linarith
    calc
      _ ≤ 4 * 3 * ((L:ℝ)^6)⁻¹ / (1/(16*(L:ℝ)^2))^2 := by gcongr
      _ ≤ _ := by field_simp; linarith

end LogGrid
