import Mathlib
import Conjectures.TriangleLogSaving.SM12.Oscillation

/- Period translation adapted from Mesh12.phase_decay, SM12 (b327aa10). -/
noncomputable section
namespace AntiThree
open Set MeasureTheory Complex
open scoped ComplexConjugate

private def wave (A x : ℝ) : ℂ :=
  Complex.exp (I * ((A * Real.cos x : ℝ) : ℂ))

private def avg (A φ : ℝ) : ℂ :=
  ∫ x in Icc (0:ℝ) 1, wave A (2*Real.pi*x+φ)

private theorem shift_avg (A φ : ℝ) :
    avg A φ = (2*Real.pi)⁻¹ • (∫ x in (0:ℝ)..2*Real.pi, wave A x) := by
  unfold avg
  rw [← setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume)),
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  rw [intervalIntegral.integral_comp_mul_add
    (f := wave A) (c := 2*Real.pi) (by positivity) φ]
  have hp : Function.Periodic (wave A) (2*Real.pi) := by
    intro x
    simp [wave]
  have h := hp.intervalIntegral_add_eq φ 0
  simp only [zero_add] at h
  rw [show 2*Real.pi*0+φ = φ by ring, show 2*Real.pi*1+φ = φ+2*Real.pi by ring, h]

private theorem avg_le (A φ : ℝ) :
    ‖avg A φ‖ ≤ ∫ x in Icc (0:ℝ) 1, |Real.cos (A*Real.sin (2*Real.pi*x))| := by
  let f (t : ℝ) (x : ℝ) := wave A (2*Real.pi*x+t)
  have hi (t : ℝ) : IntegrableOn (f t) (Icc (0:ℝ) 1) :=
    (show Continuous (f t) by unfold f wave; fun_prop).integrableOn_Icc
  have he : 2 * avg A φ =
      ∫ x in Icc (0:ℝ) 1, f (-(Real.pi/2)) x + f (Real.pi/2) x := by
    rw [integral_add (hi _) (hi _), two_mul]
    change avg A φ + avg A φ = avg A _ + avg A _
    simp only [shift_avg]
  have hpoint (x : ℝ) : ‖f (-(Real.pi/2)) x + f (Real.pi/2) x‖ =
      2 * |Real.cos (A*Real.sin (2*Real.pi*x))| := by
    have hc : f (Real.pi/2) x = conj (f (-(Real.pi/2)) x) := by
      unfold f wave
      rw [← sub_eq_add_neg, Real.cos_sub_pi_div_two, Real.cos_add_pi_div_two,
        ← Complex.exp_conj]
      simp only [mul_neg, Complex.ofReal_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
        neg_mul]
    rw [hc, Complex.add_conj, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos
      (by norm_num : (0:ℝ) < 2)]
    unfold f wave
    rw [← sub_eq_add_neg, Real.cos_sub_pi_div_two, mul_comm I, Complex.exp_ofReal_mul_I_re]
  have h := MeasureTheory.norm_integral_le_integral_norm
    (μ := volume.restrict (Icc (0:ℝ) 1)) (fun x => f (-(Real.pi/2)) x + f (Real.pi/2) x)
  simp_rw [hpoint] at h
  rw [← he, norm_mul, Complex.norm_ofNat, integral_const_mul] at h
  linarith

private theorem half_sin {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x/2 ≤ Real.sin x := by
  have h := Real.mul_le_sin hx (by linarith [Real.pi_gt_three])
  have hp : (1:ℝ)/2 ≤ 2/Real.pi := (le_div_iff₀ Real.pi_pos).2 (by linarith [Real.pi_lt_four])
  linarith [mul_le_mul_of_nonneg_right hp hx]

private theorem cos_gap {y : ℝ} (hy : |y| ≤ 1) :
    y^2/8 ≤ 1 - |Real.cos y| := by
  have h : |y|/2 ≤ |Real.sin y| := by
    refine (half_sin (abs_nonneg y) hy).trans ?_
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]
      exact le_abs_self _
    · rw [abs_of_nonpos h, Real.sin_neg]
      exact neg_le_abs _
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ |y|/2) h 2
  rw [div_pow, sq_abs, sq_abs] at hsq
  have hc := sq_nonneg (1 - |Real.cos y|)
  nlinarith [Real.sin_sq_add_cos_sq y, sq_abs (Real.cos y)]

private def width : ℝ := 1/100000000

private theorem local_gap {A x : ℝ} (ha : |A| ≤ 4000000)
    (hx : x ∈ Icc width (2*width)) :
    A^2*width^2/8 ≤ 1 - |Real.cos (A*Real.sin (2*Real.pi*x))| := by
  have h0 : 0 < width := by unfold width; norm_num
  have hx0 := h0.le.trans hx.1
  have hl : 2*width ≤ 2*Real.pi*x := by
    nlinarith [hx.1, Real.pi_gt_three]
  have hu : 2*Real.pi*x ≤ 16*width := by
    nlinarith [hx.2, Real.pi_lt_four]
  have ht : 0 ≤ 2*Real.pi*x := by positivity
  have hs : width ≤ Real.sin (2*Real.pi*x) := by
    have h1 : 16*width ≤ 1 := by unfold width; norm_num
    linarith [half_sin ht (hu.trans h1)]
  have hab : |A*Real.sin (2*Real.pi*x)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (h0.le.trans hs)]
    calc
      _ ≤ 4000000 * (16*width) :=
        mul_le_mul ha ((Real.sin_le ht).trans hu) (h0.le.trans hs) (by norm_num)
      _ ≤ _ := by unfold width; norm_num
  refine le_trans ?_ (cos_gap hab)
  rw [mul_pow]
  gcongr

private theorem bounded_avg {A : ℝ} (ha : |A| ≤ 4000000) (φ : ℝ) :
    ‖avg A φ‖ + width^3/8*A^2 ≤ 1 := by
  let g (x : ℝ) := |Real.cos (A*Real.sin (2*Real.pi*x))|
  have hc : Continuous g := by unfold g; fun_prop
  have hi : Continuous (fun x => 1 - g x) := by fun_prop
  have hd : 0 < width := by unfold width; norm_num
  have hd' : 2*width ≤ 1 := by unfold width; norm_num
  have hsub : Icc width (2*width) ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hd.le hd'
  have h : (∫ _x in Icc width (2*width), A^2*width^2/8) ≤
      ∫ x in Icc (0:ℝ) 1, 1 - g x := by
    refine (setIntegral_mono_on (continuous_const.integrableOn_Icc)
      hi.integrableOn_Icc measurableSet_Icc (fun x hx => local_gap ha hx)).trans ?_
    refine setIntegral_mono_set hi.integrableOn_Icc ?_ (Filter.Eventually.of_forall hsub)
    exact Filter.Eventually.of_forall (fun x => sub_nonneg.mpr (Real.abs_cos_le_one _))
  rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith : 0 ≤ 2*width-width),
    smul_eq_mul, integral_sub (continuous_const.integrableOn_Icc) hc.integrableOn_Icc,
    setIntegral_const, Real.volume_real_Icc, smul_eq_mul] at h
  norm_num at h
  have hl : ‖avg A φ‖ ≤ ∫ x in Icc (0:ℝ) 1, g x := avg_le A φ
  linarith

private theorem large_avg {A : ℝ} (ha : 4000000 ≤ |A|) (φ : ℝ) :
    (1 + width^3/8*A^2)*‖avg A φ‖^6 ≤ 1 := by
  have h : ‖avg A φ‖ ≤ 120 / ((1 + |A|) ^ (1/3:ℝ)) := by
    simpa only [avg, wave, zero_pow (by decide : (2:ℕ) ≠ 0), zero_mul, add_zero,
      Real.sqrt_sq_eq_abs] using Mesh12.phase_decay A 0 φ
  have hr : ((1 + |A|) ^ (1/3:ℝ)) ^ (6:ℕ) = (1 + |A|)^2 := by
    rw [← Real.rpow_mul_natCast (by positivity), show (1/3:ℝ) * ↑(6:ℕ) = ↑(2:ℕ) by norm_num,
      Real.rpow_natCast]
  have hw : 0 < width := by unfold width; norm_num
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 6)
    (by positivity : 0 ≤ 1 + width^3/8*A^2)).trans ?_
  rw [div_pow, hr, ← mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).2
  have hsq : (4000000:ℝ)^2 ≤ A^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4000000) ha 2
  unfold width
  nlinarith [sq_abs A]

theorem damping : ∃ c : ℝ, 0 < c ∧ ∀ A φ : ℝ,
    (1 + c*A^2) * ‖∫ x in Set.Icc (0:ℝ) 1,
      Complex.exp (Complex.I * ((A*Real.cos (2*Real.pi*x+φ) : ℝ) : ℂ))‖^6 ≤ 1 := by
  have hw : 0 < width := by unfold width; norm_num
  refine ⟨width^3/8, by positivity, fun A φ => ?_⟩
  change (1 + width^3/8*A^2) * ‖avg A φ‖^6 ≤ 1
  rcases le_total |A| 4000000 with h | h
  · have ha := bounded_avg h φ
    have hb : 0 ≤ width^3/8*A^2 := by positivity
    have hn : ‖avg A φ‖ ≤ 1 := by linarith
    have hs := pow_le_of_le_one (norm_nonneg _) hn (by decide : (6:ℕ) ≠ 0)
    rw [add_mul, one_mul]
    exact (add_le_add hs (mul_le_of_le_one_right hb (hs.trans hn))).trans ha
  · exact large_avg h φ

end AntiThree
