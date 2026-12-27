import Conjectures.TriangleLogSaving.Ze01.Defs

noncomputable section
open MeasureTheory Set
open scoped Real
namespace ZE

private lemma box (r : ℝ) :
    (∫ t : ℝ in Ioc (-1) 1, Complex.exp (↑(t*r) * Complex.I)) = 2 * (Real.sinc r : ℂ) := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  by_cases hr : r = 0
  · simp [hr, intervalIntegral.integral_const, Complex.real_smul]
    norm_num
  rw [intervalIntegral.integral_comp_mul_right (fun t : ℝ => Complex.exp (t * Complex.I)) hr,
    neg_one_mul, one_mul, integral_exp_mul_I_eq_sinc, Complex.real_smul, Complex.ofReal_inv]
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr
  field_simp

private def kernel (a : ℝ) (n : ℕ) (z : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-1 * (x:ℂ)^2 + z*x + 0) * (Real.sinc (a*x) : ℂ)^n

private lemma avg (a : ℝ) (n : ℕ) (z : ℂ) :
    (∫ t : ℝ in Ioc (-1) 1, ∫ x : ℝ, kernel a n (z + (t*a:ℝ)*Complex.I) x) =
      2 * ∫ x : ℝ, kernel a (n+1) z x := by
  have h (t x : ℝ) : kernel a n (z + (t*a:ℝ)*Complex.I) x =
      kernel a n z x * Complex.exp (↑(t*(a*x)) * Complex.I) := by
    unfold kernel
    rw [mul_right_comm, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [integral_integral_swap, ← integral_const_mul]
  · congr 1
    ext x
    simp_rw [h, integral_const_mul, box]
    unfold kernel
    rw [pow_succ]
    ring
  · have hi := (integrable_cexp_quadratic' (by norm_num : (-1:ℂ).re < 0) z 0).comp_snd
        (volume.restrict (Ioc (-1:ℝ) 1))
    refine hi.mono ?_ ?_
    · apply Continuous.aestronglyMeasurable
      change Continuous (fun p : ℝ × ℝ => kernel a n (z + (p.1*a:ℝ)*Complex.I) p.2)
      unfold kernel
      fun_prop
    · filter_upwards with p
      simp only [Function.uncurry, h, norm_mul, show ∀ y : ℝ, ‖Complex.exp (↑y * Complex.I)‖ = 1 by simp [Complex.norm_exp], mul_one]
      unfold kernel
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _)
        (Real.abs_sinc_le_one _))

private def scaleK : ℝ := ‖(↑π / -(-1:ℂ)) ^ (1 / 2 : ℂ)‖

private lemma freq (a : ℝ) (ha : 0 ≤ a) (w : ℝ) (hw : 0 ≤ w)
    (n : ℕ) (z : ℂ) (hz : |z.re| ≤ 2) (hi : w/2 + n*a ≤ |z.im|) :
    ‖∫ x, kernel a n z x‖ ≤ scaleK * Real.exp (1 - w^2/16) := by
  induction n generalizing z with
  | zero =>
    simp only [kernel, pow_zero, mul_one]
    rw [integral_cexp_quadratic (by norm_num : (-1:ℂ).re < 0), norm_mul, Complex.norm_exp]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply Real.exp_le_exp.mpr
    have hsq := sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2) |>.mpr hz
    have hsq' : (w/2)^2 ≤ |z.im|^2 := by
      apply pow_le_pow_left₀ (by positivity)
      simpa using hi
    rw [sq_abs] at hsq hsq'
    rw [show (0:ℂ) - z^2/(4 * -1) = z*z / ↑(4:ℝ) by push_cast; ring,
        Complex.div_ofReal_re, Complex.mul_re]
    nlinarith
  | succ n ih =>
    have hb : ∀ᵐ t : ℝ ∂volume.restrict (Ioc (-1) 1),
        ‖∫ x, kernel a n (z + (t*a:ℝ)*Complex.I) x‖ ≤ scaleK * Real.exp (1-w^2/16) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      apply ih
      · simpa
      simp only [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
      have ht' := mul_le_mul_of_nonneg_right
        (abs_le.mpr (show -1 ≤ t ∧ t ≤ 1 from ⟨ht.1.le, ht.2⟩)) ha
      rw [← abs_of_nonneg ha] at ht'
      rw [← abs_mul, abs_of_nonneg ha] at ht'
      have hh := abs_sub (z.im+t*a) (t*a)
      rw [add_sub_cancel_right] at hh
      push_cast at hi
      linarith
    have hh := norm_integral_le_of_norm_le_const hb
    rw [avg, norm_mul] at hh
    norm_num [Measure.real, Real.volume_Ioc] at hh
    linarith

private def shape (a x : ℝ) := Real.exp (-(x^2)) * Real.sinc (a*x)^4
private def H (y : ℝ) := 4 * (1+y^2)⁻¹
private def K : ℝ := ∫ y : ℝ, H y
private def mass (a : ℝ) := ∫ x : ℝ, shape a x
private def m : ℝ := mass (1/8) / 8

private lemma H_int : Integrable H := integrable_inv_one_add_sq.const_mul 4

private lemma dom (y : ℝ) :
    Real.sinc y ^ 4 ≤ H y ∧ y^2 * Real.sinc y ^ 4 ≤ H y := by
  have h1 : Real.sinc y ^ 2 ≤ 1 := by
    simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one y) (n := 2)
  have h2 : (y * Real.sinc y)^2 ≤ 1 := by
    by_cases hy : y = 0
    · simp [hy]
    rw [Real.sinc_of_ne_zero hy, mul_div_cancel₀ _ hy]
    simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one y) (n := 2)
  have h3 : (1+y^2) * Real.sinc y ^ 2 ≤ 2 := by nlinarith
  have h4 : (1+y^2) * Real.sinc y ^ 4 ≤ H y := by
    unfold H
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    convert pow_le_pow_left₀ (by positivity) h3 2 using 1 <;> ring
  constructor
  · exact le_trans (le_mul_of_one_le_left (by positivity) (by nlinarith)) h4
  · exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) h4

private lemma sh0 (a x : ℝ) : 0 ≤ shape a x := by unfold shape; positivity

private lemma shc (a : ℝ) : Continuous (shape a) := by unfold shape; fun_prop

private lemma shi {a : ℝ} (ha : 0 < a) : Integrable (shape a) := by
  refine (H_int.comp_mul_left' ha.ne').mono' (shc a).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sh0 _ _)]
  exact le_trans (mul_le_of_le_one_left (by positivity)
    (Real.exp_le_one_iff.mpr (by nlinarith))) (dom (a*x)).1

private lemma mpos : 0 < m := by
  refine div_pos (integral_pos_of_integrable_nonneg_ne_zero (x := 0) (shc _)
    (shi (by norm_num)) (fun x => sh0 _ x) ?_) (by norm_num)
  simp [shape]

private lemma lower {a : ℝ} (ha : 1/8 ≤ a) : m ≤ a * mass a := by
  have ha0 : 0 < a := by linarith
  have hh : (∫ x : ℝ, shape (1/8) (8*a*x)) ≤ mass a := by
    refine integral_mono ((shi (by norm_num : (0:ℝ) < 1/8)).comp_mul_left' (by positivity))
      (shi ha0) (fun x => ?_)
    unfold shape
    rw [show 1/8 * (8*a*x) = a*x by ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    rw [mul_pow]
    exact neg_le_neg (le_mul_of_one_le_left (sq_nonneg x)
      (one_le_pow₀ (by linarith : (1:ℝ) ≤ 8*a)))
  rw [Measure.integral_comp_mul_left, abs_of_pos (by positivity), smul_eq_mul,
    ← div_eq_inv_mul, div_le_iff₀ (by positivity)] at hh
  unfold m mass
  unfold mass at hh
  linarith

private lemma sh_fast (a : ℝ) (x : ℝ) :
    shape a x ≤ Real.exp 4 * Real.exp (-(4*|x|)) := by
  unfold shape
  rw [← Real.exp_add]
  have hp : Real.sinc (a*x)^4 ≤ 1 := by
    simpa only [← abs_pow, abs_of_nonneg (show 0 ≤ Real.sinc (a*x)^4 by positivity)] using pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one (a*x)) (n := 4)
  refine (mul_le_of_le_one_right (Real.exp_pos _).le hp).trans (Real.exp_le_exp.mpr ?_)
  nlinarith [sq_abs x, sq_nonneg (|x|-2)]

private lemma sh_cost {a : ℝ} (ha : 0 < a) :
    cost (shape a) ≤ mass a + (a⁻¹)^2 * (a⁻¹*K) := by
  have hh (x : ℝ) : Real.cosh (x/2) * Real.exp (-(x^2)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (Real.cosh_le_exp_half_sq _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_one_iff]
    nlinarith
  have hm := (H_int.comp_mul_left' ha.ne').const_mul (a⁻¹^2)
  have h : cost (shape a) ≤ ∫ x, (shape a x + a⁻¹^2 * H (a*x)) := by
    refine integral_mono_of_nonneg ?_ ((shi ha).add hm) ?_
    · filter_upwards with x using mul_nonneg (Real.cosh_pos _).le (sh0 _ _)
    filter_upwards with x
    unfold shape
    rw [← mul_assoc]
    calc
      _ ≤ Real.sinc (a*x)^4 := mul_le_of_le_one_left (by positivity) (hh x)
      _ ≤ Real.exp (-(x^2)) * Real.sinc (a*x)^4 + a⁻¹^2 * ((a*x)^2 * Real.sinc (a*x)^4) := by
        rw [show a⁻¹^2 * ((a*x)^2 * Real.sinc (a*x)^4) = x^2 * Real.sinc (a*x)^4 by
          field_simp]
        rw [← add_mul]
        exact le_mul_of_one_le_left (by positivity) (by linarith [Real.add_one_le_exp (-(x^2))])
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (dom _).2 (sq_nonneg _))
  rw [integral_add (shi ha) hm, integral_const_mul, Measure.integral_comp_mul_left H,
    abs_of_pos (by positivity), smul_eq_mul] at h
  exact h

private lemma sh_lap {a : ℝ} (ha : 0 < a) (z : ℂ) (hz : |z.re| ≤ 2) :
    ‖lap (shape a) z‖ ≤ Real.exp 1 * (a⁻¹ * K) := by
  have hh := (H_int.comp_mul_left' ha.ne').const_mul (Real.exp 1)
  have h : ‖lap (shape a) z‖ ≤ ∫ x, Real.exp 1 * H (a*x) := by
    refine norm_integral_le_of_norm_le hh ?_
    filter_upwards with x
    rw [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sh0 _ _)]
    unfold shape
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (dom _).1 (by positivity) (Real.exp_pos _).le
    have hs := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).mpr hz
    rw [sq_abs] at hs
    nlinarith [sq_nonneg (2*x-z.re)]
  rw [integral_const_mul, Measure.integral_comp_mul_left H,
    abs_of_pos (by positivity), smul_eq_mul] at h
  exact h

private def R : ℝ := scaleK * Real.exp 1 * 49152

private lemma sh_tail {a : ℝ} (ha : 0 < a) (z : ℂ) (hz : |z.re| ≤ 2)
    (hi : 8*a ≤ |z.im|) (hu : 1 ≤ |z.im|) :
    ‖lap (shape a) z‖ * (a^3 * (1+z.im^2)) ≤ R := by
  have eq : lap (shape a) z = ∫ x, kernel a 4 z x := by
    unfold lap
    apply integral_congr_ae
    filter_upwards with x
    unfold shape kernel
    push_cast
    rw [← mul_assoc, ← Complex.exp_add]
    ring_nf
  rw [eq]
  have hf := freq a ha.le |z.im| (abs_nonneg _) 4 z hz (by norm_num; linarith)
  rw [sq_abs, Real.exp_sub] at hf
  have hw : 1 ≤ z.im^2 := by simpa only [sq_abs] using one_le_pow₀ hu (n := 2)
  have ha3 : a^3 ≤ z.im^4 := calc
    a^3 ≤ |z.im|^3 := pow_le_pow_left₀ ha.le (by linarith) 3
    _ ≤ |z.im|^4 := pow_le_pow_right₀ hu (by norm_num)
    _ = _ := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  have he := Real.pow_div_factorial_le_exp (z.im^2 / 16) (by positivity) 3
  norm_num [Nat.factorial] at he
  have hh : a^3 * (1+z.im^2) ≤ 49152 * Real.exp (z.im^2/16) := by
    refine (mul_le_mul ha3 (show 1+z.im^2 ≤ 2*z.im^2 by linarith) (by positivity)
      (by positivity)).trans ?_
    linarith
  have hk : 0 ≤ scaleK := norm_nonneg _
  refine (mul_le_mul hf hh (by positivity) (by positivity)).trans ?_
  unfold R
  exact le_of_eq (by field_simp)

private def unitShape (a x : ℝ) := shape a x / mass a

private lemma lap_unit (a : ℝ) (z : ℂ) : lap (unitShape a) z = lap (shape a) z / mass a := by
  unfold lap unitShape
  simp_rw [Complex.ofReal_div, ← mul_div_assoc, integral_div]

private lemma cost_unit (a : ℝ) : cost (unitShape a) = cost (shape a) / mass a := by
  unfold cost unitShape
  simp_rw [← mul_div_assoc, integral_div]

private lemma pulse_aux {a C : ℝ} (ha : 1/8 ≤ a) (hc : 0 < C)
    (h1 : 256*K ≤ C*m) (h2 : Real.exp 1*K ≤ C*m) (h3 : 256*R ≤ C*m) :
    fast 4 (unitShape a) ∧ sym (unitShape a) ∧ prob (unitShape a) ∧
    cost (unitShape a) ≤ 1+C/(16*a)^2 ∧
    (∀ z : ℂ, |z.re| ≤ 2 → ‖lap (unitShape a) z‖ ≤ C) ∧
    ∀ z : ℂ, |z.re| ≤ 2 → (16*a)/2 ≤ |z.im| →
      ‖lap (unitShape a) z‖ ≤ C / (16*a)^2 / (1+z.im^2) := by
  have ha0 : 0 < a := by linarith
  have hm := lower ha
  have hm0 : 0 < mass a :=
    pos_of_mul_pos_right (mpos.trans_le hm) ha0.le
  have hc' := mul_le_mul_of_nonneg_left hm hc.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨(shc a).div_const _, Real.exp 4 / mass a, by positivity, fun x => ?_⟩
    unfold unitShape
    rw [abs_of_nonneg (div_nonneg (sh0 _ _) hm0.le), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (sh_fast a x) hm0.le
  · intro x
    simp [unitShape, shape]
  · refine ⟨fun x => div_nonneg (sh0 _ _) hm0.le, (shi ha0).div_const _, ?_⟩
    unfold unitShape
    rw [integral_div]
    exact div_self hm0.ne'
  · rw [cost_unit, div_le_iff₀ hm0]
    refine (sh_cost ha0).trans ?_
    rw [add_mul, one_mul]
    apply add_le_add le_rfl
    field_simp
    linarith
  · intro z hz
    rw [lap_unit, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm0,
      div_le_iff₀ hm0]
    refine (sh_lap ha0 z hz).trans ?_
    field_simp
    linarith
  · intro z hz hi
    rw [lap_unit, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm0]
    have ht := sh_tail ha0 z hz (by linarith) (by linarith)
    field_simp
    apply le_of_mul_le_mul_left _ ha0
    linarith

theorem pulse : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
  ∃ f : ℝ → ℝ, fast 4 f ∧ sym f ∧ prob f ∧ cost f ≤ 1+C/T^2 ∧
    (∀ z : ℂ, |z.re| ≤ 2 → ‖lap f z‖ ≤ C) ∧
    ∀ z : ℂ, |z.re| ≤ 2 → T/2 ≤ |z.im| → ‖lap f z‖ ≤ C / T^2 / (1+z.im^2) := by
  obtain ⟨C,hC⟩ := exists_gt (max (max 0 (256*K/m)) (max (Real.exp 1*K/m) (256*R/m)))
  simp only [max_lt_iff] at hC
  refine ⟨C, hC.1.1, fun T hT => ⟨unitShape (T/16), ?_⟩⟩
  have h := pulse_aux (a := T/16) (by linarith) hC.1.1 ((div_le_iff₀ mpos).mp hC.1.2.le)
    ((div_le_iff₀ mpos).mp hC.2.1.le) ((div_le_iff₀ mpos).mp hC.2.2.le)
  rwa [show 16 * (T/16) = T by ring] at h

end ZE
