import Conjectures.TriangleLogSaving.Zk03.Defs

/- Adapted from allezgavin’s ZK01.Spread. The shifted Gaussian integral and exponential tail estimate adapt
   allezgavin's ZE01.Pulse. Here the two shifts come from the wave and
   its conjugate, both supported on the unit interval about zero. -/
noncomputable section
open MeasureTheory ZE Set
open scoped Real ComplexConjugate
namespace QuartZ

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

private lemma absorb {d w T y : ℝ} (hd : 0 < d) (ht : 2 ≤ T)
    (htw : T ≤ w/d) (hyw : |y| ≤ w/d) :
    T^6 * (1+y^2) ≤ 12288/d^8 * Real.exp (w^2/4) := by
  have hy := pow_le_pow_left₀ (abs_nonneg _) hyw 2
  rw [sq_abs] at hy
  have hu := one_le_pow₀ (by linarith : 1 ≤ w/d) (n := 2)
  have he := Real.pow_div_factorial_le_exp (w^2 / 4) (by positivity) 4
  norm_num [Nat.factorial] at he
  calc
    _ ≤ (w/d)^6 * (2*(w/d)^2) :=
      mul_le_mul (pow_le_pow_left₀ (by linarith) htw 6) (by linarith)
        (by positivity) (by positivity)
    _ = 12288/d^8 * ((w^2 / 4)^4 / 24) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

theorem smspread : ∀ b d r : ℝ, 0 < b → 0 < d → 2*b+2*d < r → r < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ z : ℂ, |z.re| ≤ 2 →
    ‖lap (smooth (b*T) (d*T)) z‖ ≤ C ∧
    (r*T ≤ |z.im| → ‖lap (smooth (b*T) (d*T)) z‖ ≤ C/T^6/(1+z.im^2)) := by
  intro b e r hb he hbr hr
  let d := r - 2*(b+e)
  have hd : 0 < d := by unfold d; linarith
  have hB : 0 ≤ B := by unfold B scaleK; positivity
  refine ⟨1 + B + B * (12288/d^8), by positivity, ?_⟩
  intro T hT z hz
  have ht : 0 < T := by linarith
  have ha : 0 ≤ b*T := by positivity
  have hc : 0 ≤ e*T := by positivity
  constructor
  · have h := spread_bound ha hc z hz 0 le_rfl (.inl rfl)
    norm_num at h
    exact h.trans (by linarith [show 0 ≤ B * (12288/d^8) by positivity])
  intro hi
  let w := |z.im| - 2*((b+e)*T)
  have htw : T ≤ w/d := by
    rw [le_div_iff₀ hd]
    unfold w d
    linarith
  have hwd : 0 ≤ w/d := ht.le.trans htw
  have hw : 0 ≤ w := by simpa [hd.ne'] using mul_nonneg hwd hd.le
  have hyw : |z.im| ≤ w/d := calc
    _ = w + 2*(b+e)*T := by unfold w; ring
    _ ≤ w + 2*(b+e)*(w/d) := by gcongr
    _ = r * (w/d) := by
      have hdw : d*(w/d) = w := mul_div_cancel₀ _ hd.ne'
      unfold d at hdw
      linarith
    _ ≤ w/d := mul_le_of_le_one_left hwd hr.le
  have hs := spread_bound ha hc z hz w hw (.inr (by unfold w; linarith))
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity), mul_assoc,
      mul_comm (1 + z.im ^ 2)]
  calc
    _ ≤ B / Real.exp (w^2/4) * (12288/d^8 * Real.exp (w^2/4)) :=
      mul_le_mul hs (absorb hd hT htw hyw) (by positivity) (by positivity)
    _ = B * (12288/d^8) := by field_simp
    _ ≤ _ := by linarith

end QuartZ
