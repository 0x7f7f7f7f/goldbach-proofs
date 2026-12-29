import Conjectures.TriangleLogSaving.Zk02.Defs

/- Adapted from our ZK01 Spread argument (allezgavin). The shifted Gaussian integral and exponential tail estimate adapt
   allezgavin's ZE01.Pulse. Here the two shifts come from the wave and
   its conjugate, both supported on the unit interval about zero. -/
noncomputable section
open MeasureTheory ZE Set Filter
open scoped Real ComplexConjugate
namespace StableZ.UpperAux

private abbrev waveInt := Ioc (-1 : ℝ) 1
private abbrev boxMeasure := (volume.restrict waveInt).prod (volume.restrict waveInt)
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

private lemma lap_raw (a : ℝ) (z : ℂ) :
    lap (raw a) z = ∫ p, amp p * (∫ x, gauss (shift a p z) x) ∂boxMeasure := by
  unfold lap
  simp_rw [expand_raw, ← integral_const_mul]
  rw [integral_integral_swap]
  have hi := (integrable_cexp_quadratic' (by norm_num : (-1:ℂ).re < 0) z 0).comp_fst boxMeasure
  refine hi.mono ?_ ?_
  · apply Continuous.aestronglyMeasurable
    change Continuous (fun p : ℝ × ℝ × ℝ => amp p.2 * gauss (shift a p.2 z) p.1)
    unfold amp gauss shift
    fun_prop
  filter_upwards with p
  simp only [Function.uncurry, norm_mul, gauss_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (amp_le _)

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

private lemma spread_bound {a : ℝ} (ha : 0 ≤ a) (z : ℂ) (hz : |z.re| ≤ 2)
    (w : ℝ) (hw : 0 ≤ w) (hi : w = 0 ∨ w + 2*a ≤ |z.im|) :
    ‖lap (raw a) z‖ ≤ B / Real.exp (w^2/4) := by
  have h : ∀ᵐ p ∂boxMeasure, ‖amp p * (∫ x, gauss (shift a p z) x)‖ ≤
      scaleK * Real.exp (1 - w^2/4) := by
    unfold boxMeasure
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (amp_le p)).trans
      (g_bound _ (by simpa [shift]) w hw ?_)
    rcases hi with h0 | h1
    · rw [h0]; exact abs_nonneg _
    simp only [shift, Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
    have hd : |p.1 - p.2| ≤ 2 := by
      have h1' : -1 < p.1 ∧ p.1 ≤ 1 := hp.1
      have h2' : -1 < p.2 ∧ p.2 ≤ 1 := hp.2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have ht := mul_le_mul_of_nonneg_left hd ha
    have hh := abs_sub (z.im+a*(p.1-p.2)) (a*(p.1-p.2))
    rw [add_sub_cancel_right, abs_mul, abs_of_nonneg ha] at hh
    linarith
  have hh := norm_integral_le_of_norm_le_const h
  rw [lap_raw]
  have hvol : boxMeasure.real univ = 4 := by
    unfold boxMeasure Measure.real waveInt
    rw [Measure.prod_restrict, Measure.restrict_apply_univ, Measure.prod_prod]
    norm_num [Real.volume_Ioc]
  rw [hvol, Real.exp_sub] at hh
  unfold B
  convert hh using 1
  ring

private lemma absorb {L d w T y : ℝ} (hL : 0 < L) (ht : 2 ≤ T)
    (hlarge : L^4 ≤ T) (hdL : d = 1/L) (htw : T ≤ w/d) (hyw : |y| ≤ w/d) :
    T^4 * (1+y^2) ≤ 12288 * Real.exp (w^2/4) := by
  have hy := pow_le_pow_left₀ (abs_nonneg _) hyw 2
  rw [sq_abs] at hy
  have hu := one_le_pow₀ (by linarith : 1 ≤ w/d) (n := 2)
  have he := Real.pow_div_factorial_le_exp (w^2 / 4) (by positivity) 4
  norm_num [Nat.factorial] at he
  have hwl : w/d = w*L := by rw [hdL, one_div, div_inv_eq_mul]
  have hw : L^3 ≤ w := by
    apply (mul_le_mul_iff_left₀ hL).mp
    rw [← hwl, ← pow_succ]
    exact hlarge.trans htw
  calc
    _ ≤ (w/d)^4 * (2*(w/d)^2) :=
      mul_le_mul (pow_le_pow_left₀ (by linarith) htw 4) (by linarith)
        (by positivity) (by positivity)
    _ = 2*w^6*(L^3)^2 := by rw [hwl]; ring
    _ ≤ 2*w^6*w^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2)
      (by positivity)
    _ = 12288 * ((w^2 / 4)^4 / 24) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

lemma large_log : ∀ᶠ T : ℝ in atTop, 120 ≤ Real.log T ∧ Real.log T ^ 4 ≤ T := by
  filter_upwards [eventually_gt_atTop (0:ℝ), Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (120:ℝ))] with T hT hL
  change 120 ≤ Real.log T at hL
  have hl : 0 < Real.log T := by linarith
  have he := Real.pow_div_factorial_le_exp (Real.log T) hl.le 5
  rw [Real.exp_log hT] at he
  norm_num [Nat.factorial] at he
  refine ⟨hL, le_trans ?_ he⟩
  nlinarith [mul_le_mul_of_nonneg_left hL (show 0 ≤ Real.log T ^ 4 by positivity)]

lemma spread : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ z : ℂ, |z.re| ≤ 2 →
    ‖lap (raw (band T*T)) z‖ ≤ C ∧
    (rho T*T ≤ |z.im| → ‖lap (raw (band T*T)) z‖ ≤ C/T^4/(1+z.im^2)) := by
  have hB : 0 ≤ B := by unfold B scaleK; positivity
  refine ⟨1 + B + B * 12288, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ), large_log] with T hT hlogT
  obtain ⟨hL,hlarge⟩ := hlogT
  have hlog : 0 < Real.log T := by linarith
  let b := band T
  let r := rho T
  let d := r - 2*b
  have hdL : d = 1/Real.log T := by unfold d r b rho band; ring
  have hd : 0 < d := by rw [hdL]; positivity
  have hb : 0 < b := by
    unfold b band
    have := (div_lt_one hlog).mpr (show (2:ℝ) < Real.log T by linarith)
    linarith
  have hr : r < 1 := sub_lt_self _ (by positivity)
  intro z hz
  have ht : 0 < T := by linarith
  have ha : 0 ≤ b*T := by positivity
  change ‖lap (raw (b*T)) z‖ ≤ _ ∧ (r*T ≤ |z.im| → ‖lap (raw (b*T)) z‖ ≤ _)
  constructor
  · have h := spread_bound ha z hz 0 le_rfl (.inl rfl)
    norm_num at h
    exact h.trans (by linarith [show 0 ≤ B * (12288) by positivity])
  intro hi
  let w := |z.im| - 2*(b*T)
  have htw : T ≤ w/d := by
    rw [le_div_iff₀ hd]
    unfold w d
    linarith
  have hwd : 0 ≤ w/d := ht.le.trans htw
  have hw : 0 ≤ w := by simpa [hd.ne'] using mul_nonneg hwd hd.le
  have hyw : |z.im| ≤ w/d := calc
    _ = w + 2*b*T := by unfold w; ring
    _ ≤ w + 2*b*(w/d) := by gcongr
    _ = r * (w/d) := by
      have hdw : d*(w/d) = w := mul_div_cancel₀ _ hd.ne'
      unfold d at hdw
      linarith
    _ ≤ w/d := mul_le_of_le_one_left hwd hr.le
  have hs := spread_bound ha z hz w hw (.inr (by unfold w; linarith))
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity), mul_assoc,
      mul_comm (1 + z.im ^ 2)]
  calc
    _ ≤ B / Real.exp (w^2/4) * (12288 * Real.exp (w^2/4)) :=
      mul_le_mul hs (absorb hlog hT hlarge hdL htw hyw) (by positivity) (by positivity)
    _ = B * (12288) := by field_simp
    _ ≤ _ := by linarith

end StableZ.UpperAux
