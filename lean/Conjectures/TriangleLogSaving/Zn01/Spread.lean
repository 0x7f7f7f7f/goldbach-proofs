import Conjectures.TriangleLogSaving.Zk03.Defs

/- Adapted from allezgavin’s ZK03.SmSpread with a logarithmic margin. Original sources include allezgavin’s ZK01.Spread. The shifted Gaussian integral and exponential tail estimate adapt
   allezgavin's ZE01.Pulse. Here the two shifts come from the wave and
   its conjugate, both supported on the unit interval about zero. -/
noncomputable section
open MeasureTheory ZE Set Filter
open scoped Real ComplexConjugate
open QuartZ
namespace LogGridSharp

private abbrev band := Ioc (-1 : ℝ) 1
private abbrev boxMeasure := (volume.restrict band).prod (volume.restrict band)
private def amp (p : ℝ × ℝ) : ℂ :=
  (Real.cos (π*p.1/2) : ℂ) * (Real.cos (π*p.2/2) : ℂ)
private def shift (a : ℝ) (p : ℝ × ℝ) (z : ℂ) : ℂ :=
  z + ↑(a * (p.1 - p.2)) * Complex.I
private def gauss (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-1 * (x:ℂ)^2 + z*x + 0)

private lemma amp_le (p : ℝ × ℝ) : ‖amp p‖ ≤ 1 := by
  simp only [amp, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (Real.abs_cos_le_one _)

private lemma gauss_norm (a : ℝ) (p : ℝ × ℝ) (z : ℂ) (x : ℝ) :
    ‖gauss (shift a p z) x‖ = ‖gauss z x‖ := by
  simp [gauss, shift, Complex.norm_exp, Complex.mul_re]

private lemma expand_raw (a : ℝ) (z : ℂ) (x : ℝ) :
    Complex.exp (z*x) * (raw a x : ℂ) =
      ∫ p, amp p * gauss (shift a p z) x ∂boxMeasure := by
  unfold raw K
  rw [Complex.ofReal_mul, Complex.sq_norm, ← Complex.mul_conj]
  unfold wave
  rw [← integral_conj, ← integral_prod_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards with p
  simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_exp, amp, gauss, shift]
  push_cast
  rw [show ∀ u v w t c d : ℂ, Complex.exp u * (Complex.exp v *
      (c * Complex.exp w * (d * Complex.exp t))) =
      c * d * Complex.exp (u + v + w + t) by
        intros; simp only [Complex.exp_add]; ring]
  ring_nf

private def scaleK : ℝ := ‖(↑π / -(-1:ℂ)) ^ (1 / 2 : ℂ)‖

private lemma g_bound (z : ℂ) (hz : |z.re| ≤ 2) (w : ℝ) (hw : 0 ≤ w) (hi : w ≤ |z.im|) :
    ‖∫ x, gauss z x‖ ≤ scaleK * Real.exp (1 - w^2/4) := by
  unfold gauss
  rw [integral_cexp_quadratic (by norm_num : (-1:ℂ).re < 0), norm_mul, Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hsq' := pow_le_pow_left₀ hw hi 2
  rw [sq_abs] at hsq hsq'
  rw [show (0:ℂ) - z^2/(4 * -1) = z*z / ↑(4:ℝ) by push_cast; ring,
      Complex.div_ofReal_re, Complex.mul_re]
  linarith

private def B : ℝ := 4 * scaleK * Real.exp 1

private lemma sinc_wave (u : ℝ) :
    (∫ t in band, Complex.exp (↑(t * u) * Complex.I)) = 2 * (Real.sinc u : ℂ) := by
  by_cases hu : u = 0
  · norm_num [hu, band, Measure.real, Real.volume_Ioc]
  unfold band
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    intervalIntegral.integral_comp_mul_right (fun x : ℝ => Complex.exp (x * Complex.I)) hu,
    neg_one_mul, one_mul, integral_exp_mul_I_eq_sinc, Complex.real_smul, Complex.ofReal_inv]
  have huc : (u : ℂ) ≠ 0 := by exact_mod_cast hu
  field_simp

private lemma sinc_expand (c : ℝ) (z : ℂ) (x : ℝ) :
    4 * (gauss z x * (Real.sinc (c*x) : ℂ)^2) =
      ∫ p, gauss (shift c p z) x ∂boxMeasure := by
  have h : 4 * (gauss z x * (Real.sinc (c*x) : ℂ)^2) =
      gauss z x * ((2 * (Real.sinc (c*x) : ℂ)) * conj (2 * (Real.sinc (c*x) : ℂ))) := by
    simp only [map_mul, map_ofNat, Complex.conj_ofReal]
    ring
  rw [h, ← sinc_wave, ← integral_conj, ← integral_prod_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards with p
  simp only [gauss, shift, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I, ← Complex.exp_add]
  push_cast
  ring_nf

private lemma sinc_integral (c : ℝ) (z : ℂ) :
    4 * (∫ x, gauss z x * (Real.sinc (c*x) : ℂ)^2) =
      ∫ p, (∫ x, gauss (shift c p z) x) ∂boxMeasure := by
  rw [← integral_const_mul]
  simp_rw [sinc_expand]
  rw [integral_integral_swap]
  have hi := (integrable_cexp_quadratic' (by norm_num : (-1:ℂ).re < 0) z 0).comp_fst boxMeasure
  refine hi.mono ?_ ?_
  · apply Continuous.aestronglyMeasurable
    change Continuous (fun p : ℝ × ℝ × ℝ => gauss (shift c p.2 z) p.1)
    unfold gauss shift
    fun_prop
  filter_upwards with p
  simp only [Function.uncurry, gauss_norm]
  exact le_rfl

private lemma lap_smooth (a c : ℝ) (z : ℂ) :
    lap (smooth a c) z =
      ∫ p, amp p * (∫ x, gauss (shift a p z) x * (Real.sinc (c*x) : ℂ)^2) ∂boxMeasure := by
  have h (x : ℝ) : Complex.exp (z*x) * (smooth a c x : ℂ) =
      ∫ p, amp p * (gauss (shift a p z) x * (Real.sinc (c*x) : ℂ)^2) ∂boxMeasure := by
    unfold smooth
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← mul_assoc, expand_raw, ← integral_mul_const]
    simp_rw [mul_assoc]
  unfold lap
  simp_rw [h, ← integral_const_mul]
  rw [integral_integral_swap]
  have hi := (integrable_cexp_quadratic' (by norm_num : (-1:ℂ).re < 0) z 0).comp_fst boxMeasure
  refine hi.mono ?_ ?_
  · apply Continuous.aestronglyMeasurable
    change Continuous (fun p : ℝ × ℝ × ℝ =>
      amp p.2 * (gauss (shift a p.2 z) p.1 * (Real.sinc (c*p.1) : ℂ)^2))
    unfold amp gauss shift
    fun_prop
  filter_upwards with p
  simp only [Function.uncurry, norm_mul, gauss_norm, norm_pow, Complex.norm_real,
    Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (by positivity) (amp_le _)).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one _))

private lemma volume_box : boxMeasure.real univ = 4 := by
  unfold boxMeasure Measure.real band
  rw [Measure.prod_restrict, Measure.restrict_apply_univ, Measure.prod_prod]
  norm_num [Real.volume_Ioc]

private lemma keep_shift {a : ℝ} (ha : 0 ≤ a) (z : ℂ) {w : ℝ} (hi : w + 2*a ≤ |z.im|) :
    ∀ᵐ p ∂boxMeasure, w ≤ |(shift a p z).im| := by
  unfold boxMeasure
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
  simp only [shift, Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
  have hd : |p.1 - p.2| ≤ 2 := by
    have h1' : -1 < p.1 ∧ p.1 ≤ 1 := hp.1
    have h2' : -1 < p.2 ∧ p.2 ≤ 1 := hp.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ht := mul_le_mul_of_nonneg_left hd ha
  have hh := abs_sub (z.im+a*(p.1-p.2)) (a*(p.1-p.2))
  rw [add_sub_cancel_right, abs_mul, abs_of_nonneg ha] at hh
  linarith

private lemma sinc_bound {c : ℝ} (hc : 0 ≤ c) (z : ℂ) (hz : |z.re| ≤ 2)
    (w : ℝ) (hw : 0 ≤ w) (hi : w = 0 ∨ w + 2*c ≤ |z.im|) :
    ‖∫ x, gauss z x * (Real.sinc (c*x) : ℂ)^2‖ ≤ scaleK * Real.exp (1 - w^2/4) := by
  have h : ∀ᵐ p ∂boxMeasure, ‖∫ x, gauss (shift c p z) x‖ ≤ scaleK * Real.exp (1 - w^2/4) := by
    have h' : ∀ᵐ p ∂boxMeasure, w ≤ |(shift c p z).im| := by
      rcases hi with rfl | hi
      · exact Filter.Eventually.of_forall fun _ => abs_nonneg _
      exact keep_shift hc z hi
    filter_upwards [h'] with p hp
    exact g_bound _ (by simpa [shift]) w hw hp
  have hh := norm_integral_le_of_norm_le_const h
  rw [volume_box, ← sinc_integral, norm_mul, Complex.norm_ofNat] at hh
  linarith

private lemma spread_bound {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (z : ℂ) (hz : |z.re| ≤ 2)
    (w : ℝ) (hw : 0 ≤ w) (hi : w = 0 ∨ w + 2*(a+c) ≤ |z.im|) :
    ‖lap (smooth a c) z‖ ≤ B / Real.exp (w^2/4) := by
  have h : ∀ᵐ p ∂boxMeasure, ‖amp p *
      (∫ x, gauss (shift a p z) x * (Real.sinc (c*x) : ℂ)^2)‖ ≤
      scaleK * Real.exp (1 - w^2/4) := by
    have h' : ∀ᵐ p ∂boxMeasure, w = 0 ∨ w + 2*c ≤ |(shift a p z).im| := by
      rcases hi with h0 | hi
      · exact Filter.Eventually.of_forall fun _ => .inl h0
      exact (keep_shift ha z (w := w + 2*c) (by linarith)).mono fun _ hp => .inr hp
    filter_upwards [h'] with p hp
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (amp_le p)).trans
      (sinc_bound hc _ (by simpa [shift]) w hw hp)
  have hh := norm_integral_le_of_norm_le_const h
  rw [lap_smooth]
  rw [volume_box, Real.exp_sub] at hh
  unfold B
  convert hh using 1
  ring

private lemma absorbU {w T y : ℝ} (ht : 1 ≤ T) (hl : 1 ≤ Real.log T)
    (hw : 200 * Real.log T ≤ w) (hy : |y| ≤ w + T) :
    T^6 * (1+y^2) ≤ 24 * Real.exp (w^2/4) := by
  have ht0 : 0 < T := by linarith
  have hw0 : 0 ≤ w := by linarith
  have hy' : |y| ≤ T*(w+1) := hy.trans (by nlinarith)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hy' 2
  rw [sq_abs, mul_pow] at hsq
  have hp : 1 + (w+1)^2 ≤ 24 * Real.exp (w^2/8) := by
    nlinarith [Real.add_one_le_exp (w^2/8), sq_nonneg (w-1)]
  have htp : T^8 ≤ Real.exp (w^2/8) := by
    have he : Real.exp (8 * Real.log T) = T^8 := by
      simpa [Real.exp_log ht0] using Real.exp_nat_mul (Real.log T) 8
    rw [← he, Real.exp_le_exp]
    nlinarith [sq_nonneg (w-1)]
  calc
    _ ≤ T^6 * (T^2 * (1+(w+1)^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_add, mul_one]
      exact add_le_add (one_le_pow₀ ht) hsq
    _ = T^8 * (1+(w+1)^2) := by ring
    _ ≤ Real.exp (w^2/8) * (24 * Real.exp (w^2/8)) :=
      mul_le_mul htp hp (by positivity) (by positivity)
    _ = _ := by
      rw [← mul_assoc, mul_comm _ (24:ℝ), mul_assoc, ← Real.exp_add]
      ring_nf

theorem spreadU :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    ∀ a c : ℝ, 0 < a → 0 < c → 2*a+2*c ≤ T - 1000*Real.log T →
    ∀ z : ℂ, |z.re| ≤ 2 →
    ‖lap (smooth a c) z‖ ≤ C ∧
    (T - 800*Real.log T ≤ |z.im| → ‖lap (smooth a c) z‖ ≤ C/T^6/(1+z.im^2)) := by
  have hB : 0 ≤ B := by unfold B scaleK; positivity
  refine ⟨1 + 24 * B, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with T hT
  have ht : 0 < T := (Real.exp_pos _).trans_le hT
  have ht1 : 1 ≤ T := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans hT
  have hl : 1 ≤ Real.log T := (Real.le_log_iff_exp_le ht).mpr hT
  intro a c ha hc hac z hz
  constructor
  · have h := spread_bound ha.le hc.le z hz 0 le_rfl (.inl rfl)
    norm_num at h
    exact h.trans (by linarith)
  intro hi
  let w := |z.im| - 2*(a+c)
  have hw : 200 * Real.log T ≤ w := by unfold w; linarith
  have hy : |z.im| ≤ w + T := by unfold w; linarith
  have hs := spread_bound ha.le hc.le z hz w (by linarith) (.inr (by unfold w; linarith))
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity), mul_assoc,
      mul_comm (1 + z.im ^ 2)]
  calc
    _ ≤ B / Real.exp (w^2/4) * (24 * Real.exp (w^2/4)) :=
      mul_le_mul hs (absorbU ht1 hl hw hy) (by positivity) (by positivity)
    _ = 24 * B := by field_simp
    _ ≤ _ := by linarith

end LogGridSharp
