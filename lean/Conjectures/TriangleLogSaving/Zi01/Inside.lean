import Conjectures.TriangleLogSaving.Zi01.Base

noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate
namespace ZI

private theorem ortho (k : ℤ) (hk : k ≠ 0) :
    (∫ t in Set.Icc (0:ℝ) 1, e (k * t)) = 0 := by
  have hc : (k : ℂ) * (2 * Real.pi * I) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast hk)
      (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero)
  have he (t : ℝ) : e (k * t) = Complex.exp ((k : ℂ) * (2 * Real.pi * I) * t) := by
    unfold e
    congr 1
    push_cast
    ring
  simp_rw [he]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_exp_mul_complex hc]
  simp [Complex.exp_int_mul_two_pi_mul_I]

theorem cf_const (x : ℝ) (m : ℕ) (hm : 1 ≤ m) : cf (fun _ => x) m = 0 := by
  have h := ortho (-(m : ℤ)) (by omega)
  push_cast at h
  rw [cf, integral_const_mul, h, mul_zero]

private theorem e_pow (n : ℕ) (t : ℝ) : e t ^ n = e (n * t) := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem e_star (t : ℝ) : conj (e t) = e (-t) := by
  have ht : conj (2 : ℂ) = 2 := by rw [← one_add_one_eq_two, map_add, map_one]
  simp [e, ← Complex.exp_conj, ht]

private def wave (z : ℂ) (m n : ℕ) (t : ℝ) : ℂ :=
  (↑(-(((z * e t)^n / (n:ℂ)).re)) : ℂ) * e (-(m:ℝ) * t)

private theorem wave_sum (z : ℂ) (hz : ‖z‖ < 1) (m : ℕ) (t : ℝ) :
    ∑' n, wave z m n t = (L z t : ℂ) * e (-(m:ℝ) * t) := by
  have h := Complex.hasSum_taylorSeries_neg_log (z := z * e t) (by simpa using hz)
  have hr := (Complex.hasSum_re h).neg
  rw [neg_re, neg_neg, log_re] at hr
  exact ((hr.map ofRealCLM ofRealCLM.continuous).mul_right (e (-(m:ℝ) * t))).tsum_eq

private theorem wave_pieces (z : ℂ) (m n : ℕ) (t : ℝ) :
    wave z m n t =
      (-(z^n) / (2 * (n:ℂ))) * e (((n:ℝ) - m) * t) +
      (-(conj z ^ n) / (2 * (n:ℂ))) * e ((-(n:ℝ) - m) * t) := by
  have h (w : ℂ) : (↑(-w.re) : ℂ) = -(w + conj w) / 2 := by
    rw [Complex.add_conj]
    push_cast
    ring
  unfold wave
  rw [h, map_div₀, map_pow, map_mul, map_natCast, mul_pow, mul_pow, e_pow,
    e_star, e_pow, sub_eq_add_neg, sub_eq_add_neg, add_mul, add_mul,
    e_add, e_add, neg_mul (n:ℝ) t, mul_neg]
  ring

private theorem wave_int (z : ℂ) (m n : ℕ) :
    IntegrableOn (wave z m n) (Set.Icc 0 1) := by
  apply Continuous.integrableOn_Icc
  simp_rw [funext (wave_pieces z m n)]
  have he := e_cont
  fun_prop

private theorem wave_coef (z : ℂ) (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    (∫ t in Set.Icc (0:ℝ) 1, wave z m n t) =
      if n = m then -(z^m) / (2 * (m:ℂ)) else 0 := by
  have hpart (c : ℂ) (a : ℝ) :
      IntegrableOn (fun t => c * e (a * t)) (Set.Icc (0:ℝ) 1) := by
    apply Continuous.integrableOn_Icc
    have he := e_cont
    fun_prop
  have hneg := ortho (-(n : ℤ) - m) (by omega)
  push_cast at hneg
  simp_rw [wave_pieces]
  rw [integral_add (hpart _ _) (hpart _ _), integral_const_mul, integral_const_mul,
    hneg, mul_zero, add_zero]
  split_ifs with he
  · subst n
    simp [Measure.real]
  · have hpos := ortho ((n : ℤ) - m) (by omega)
    push_cast at hpos
    rw [hpos, mul_zero]

private theorem wave_abs (z : ℂ) (hz : ‖z‖ < 1) (m : ℕ) :
    Summable (fun n => ∫ t in Set.Icc (0:ℝ) 1, ‖wave z m n t‖) := by
  have hs := (Complex.hasSum_taylorSeries_neg_log hz).summable.norm
  refine hs.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_
  intro n
  have hc : IntegrableOn (fun _ : ℝ => ‖z^n / (n:ℂ)‖) (Set.Icc (0:ℝ) 1) :=
    continuous_const.integrableOn_Icc
  calc
    _ ≤ ∫ _t in Set.Icc (0:ℝ) 1, ‖z^n / (n:ℂ)‖ := by
      refine integral_mono (wave_int z m n).norm hc ?_
      intro t
      simp only [wave, norm_mul, norm_real, Real.norm_eq_abs, abs_neg, e_norm, mul_one]
      apply (Complex.abs_re_le_norm _).trans
      simp [norm_pow]
    _ = _ := by simp [Measure.real]

theorem inside (z : ℂ) (hz : ‖z‖ < 1) (m : ℕ) (hm : 1 ≤ m) :
    cf (L z) m = -(z^m) / (2 * (m:ℂ)) := by
  unfold cf
  simp_rw [← wave_sum z hz m]
  rw [← integral_tsum_of_summable_integral_norm (F := wave z m) (wave_int z m) (wave_abs z hz m)]
  simp_rw [wave_coef z m hm]
  simp

end ZI
