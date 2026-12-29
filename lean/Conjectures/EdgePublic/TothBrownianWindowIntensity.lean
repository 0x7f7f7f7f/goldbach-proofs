import Mathlib

/- Problem context and normalization from EDGE-Public, Toth cycles on periodic lattices.
https://github.com/LUOLINGc325/EDGE-Public/blob/31ec557648be74e08b66dc5161cf6b9b536c6875/papers/toth-cycles-periodic-lattices/paper.md#L489-L502
The local Fourier inversion and Gaussian estimates also appear in HeatGreen. -/

/-! The one-dimensional continuous-time kernel for rate one in each direction.
Fourier inversion is performed on a single Poisson pair. Tilting the rates
reciprocally retains their product and gives decay away from the origin. -/

namespace TothHeatLine

open MeasureTheory ProbabilityTheory
open scoped Real NNReal
noncomputable section

def q (t : ℝ) (m : ℕ) : ℝ :=
  Real.exp (-2*t) * ∑' k : ℕ, t^(2*k+m) / ((k.factorial:ℝ)*(k+m).factorial)

lemma q_nonneg {t : ℝ} (ht : 0 ≤ t) (m : ℕ) : 0 ≤ q t m :=
  mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun _ => by positivity)

def wave (x : ℝ) : ℂ := Complex.exp ((x:ℂ) * Complex.I)

@[simp] lemma norm_wave (x : ℝ) : ‖wave x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I x

lemma wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  rw [wave, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

lemma orthogonal (n : ℤ) :
    (∫ x in Set.Ioc (-π) π, wave ((n:ℝ)*x)) =
      if n = 0 then ((2*π:ℝ):ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  by_cases hn : n = 0
  · simp [hn, wave, intervalIntegral.integral_const]
    ring
  rw [ite_eq_right hn]
  let c := (n:ℂ)*Complex.I
  have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero
  have heq : (fun x : ℝ => wave ((n:ℝ)*x)) = fun x : ℝ => Complex.exp (c*x) := by
    funext x
    unfold c wave
    push_cast
    ring_nf
  rw [heq, integral_exp_mul_complex hc,
    show c * (π:ℂ) = c * (↑(-π) : ℂ) + n*(2*π*Complex.I) by
      unfold c; push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

/-- The endpoint constraint can be combined with an arbitrary bounded mark. -/
lemma marked {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (J : Ω → ℤ) (Y : Ω → ℂ) (hj : Measurable J) (hy : Measurable Y)
    (hbound : ∀ w, ‖Y w‖ ≤ 1) :
    (∫ x in Set.Ioc (-π) π, ∫ w, wave ((J w:ℝ)*x) * Y w ∂μ) =
      ((2*π:ℝ):ℂ) * ∫ w, if J w = 0 then Y w else 0 ∂μ := by
  let F := fun (x : ℝ) (w : Ω) => wave ((J w:ℝ)*x) * Y w
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc (-π) π)).prod μ) := by
    refine (integrable_const (1:ℝ)).mono' ?_ (ae_of_all _ fun x => ?_)
    · apply Measurable.aestronglyMeasurable
      change Measurable (fun x : ℝ × Ω => wave ((J x.2:ℝ)*x.1) * Y x.2)
      unfold wave
      fun_prop
    · simpa [Function.uncurry, F] using hbound x.2
  rw [integral_integral_swap hi, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun w => ?_
  change (∫ x in Set.Ioc (-π) π, wave ((J w:ℝ)*x) * Y w) = _
  rw [integral_mul_const, orthogonal]
  by_cases h : J w = 0 <;> simp [h]

def weight (a : ℝ≥0) (k : ℕ) : ℝ :=
  Real.exp (-(a:ℝ)) * (a:ℝ)^k / k.factorial

def mass (a b : ℝ≥0) (m : ℕ) : ℝ :=
  ∑' k, weight a (k+m) * weight b k

lemma mass_nonneg (a b : ℝ≥0) (m : ℕ) : 0 ≤ mass a b m :=
  tsum_nonneg fun _ => by unfold weight; positivity

lemma change_rates {t r : ℝ} (ht : 0 ≤ t) (hr : 0 < r) (m : ℕ) :
    q t m = Real.exp (t*r+t/r-2*t) * (r^m)⁻¹ *
      mass ⟨t*r, by positivity⟩ ⟨t/r, by positivity⟩ m := by
  unfold q mass
  rw [← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro k
  have he : Real.exp (-2*t) =
      Real.exp (t*r+t/r-2*t)*Real.exp (-(t*r))*Real.exp (-(t/r)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  change _ = Real.exp (t*r+t/r-2*t) * (r^m)⁻¹ *
    (Real.exp (-(t*r)) * (t*r)^(k+m) / (k+m).factorial *
      (Real.exp (-(t/r)) * (t/r)^k / k.factorial))
  rw [he, mul_pow t r, div_pow t r, pow_add r k m, pow_add t k m,
    pow_add t (2*k) m, two_mul k, pow_add t k k]
  field_simp

lemma self_rates {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    q t m = mass ⟨t,ht⟩ ⟨t,ht⟩ m := by
  simpa [show t+t-2*t = 0 by ring] using change_rates ht (show (0:ℝ)<1 by norm_num) m

lemma mass_event (a b : ℝ≥0) (m : ℕ) :
    (∫ w : ℕ × ℕ, if (w.2:ℤ) - w.1 - m = 0 then (1:ℂ) else 0
      ∂(poissonMeasure b).prod (poissonMeasure a)) = (mass a b m : ℂ) := by
  have hi : Integrable (fun w : ℕ × ℕ =>
      if (w.2:ℤ) - w.1 - m = 0 then (1:ℂ) else 0)
      ((poissonMeasure b).prod (poissonMeasure a)) := by
    refine (integrable_const (1:ℝ)).mono' (Measurable.of_discrete.aestronglyMeasurable)
      (ae_of_all _ fun w => ?_)
    split <;> simp
  rw [integral_prod _ hi, integral_poissonMeasure, mass, Complex.ofReal_tsum]
  apply tsum_congr
  intro k
  rw [integral_poissonMeasure, tsum_eq_single (k+m)]
  · simp [weight, Complex.real_smul, mul_comm]
  · intro j hj
    have hk : (j:ℤ) - k - m ≠ 0 := by omega
    simp [hk]

lemma poisson_wave (a : ℝ≥0) (x : ℝ) :
    (∫ n : ℕ, wave ((n:ℝ)*x) ∂poissonMeasure a) =
      Complex.exp (a * (wave x - 1)) := by
  have hc := charFun_map_cast_poissonMeasure a x
  rw [charFun_apply, integral_map .of_discrete (by fun_prop)] at hc
  simpa only [wave, Real.inner_apply, mul_comm x] using hc

def symbol (a b : ℝ≥0) (m : ℕ) (x : ℝ) : ℂ :=
  wave (-(m:ℝ)*x) * Complex.exp (a*(wave x-1) + b*(wave (-x)-1))

lemma mass_fourier (a b : ℝ≥0) (m : ℕ) :
    (∫ x in Set.Ioc (-π) π, symbol a b m x) = ((2*π*mass a b m : ℝ):ℂ) := by
  let J : ℕ × ℕ → ℤ := fun w => (w.2:ℤ) - w.1 - m
  let μ := (poissonMeasure b).prod (poissonMeasure a)
  have hh := marked μ J (fun _ => 1) .of_discrete measurable_const (by simp)
  rw [Complex.ofReal_mul, ← mass_event, ← hh]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have splitWave (w : ℕ × ℕ) :
      wave ((J w:ℝ)*x) * 1 =
        wave (-(m:ℝ)*x) * (wave ((w.1:ℝ)*(-x)) * wave ((w.2:ℝ)*x)) := by
    rw [mul_one, ← wave_add, ← wave_add]
    congr 1
    unfold J
    push_cast
    ring
  unfold μ
  simp_rw [splitWave]
  rw [integral_const_mul, integral_prod_mul (fun n : ℕ => wave ((n:ℝ)*(-x)))
    (fun n : ℕ => wave ((n:ℝ)*x)), poisson_wave, poisson_wave, symbol, Complex.exp_add,
    mul_comm (Complex.exp _)]


/-- A Gaussian majorant on the real line gives a bound for a normalized
Fourier coefficient. The normalization absorbs the integral of the majorant. -/
lemma compress {t C z : ℝ} (ht : 0 < t) (hC : 0 ≤ C) (F : ℝ → ℂ)
    (he : (∫ x, F x) = ((2*π*z:ℝ):ℂ))
    (hb : ∀ x, ‖F x‖ ≤ C * Real.exp (-(t/8)*x^2)) :
    |z| ≤ C*t^(-(1:ℝ)/2) := by
  have hp : π / (t/8) ≤ (2*π)^2 * t⁻¹ := by
    field_simp
    nlinarith [Real.pi_gt_three]
  have hs := Real.sqrt_le_sqrt hp
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_inv,
    Real.sqrt_eq_rpow t, ← Real.rpow_neg ht.le, ← neg_div] at hs
  apply (mul_le_mul_iff_right₀ (show 0 < 2*π by positivity)).mp
  calc
    2*π*|z| = ‖∫ x, F x‖ := by
      rw [he, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2*π)]
    _ ≤ ∫ x : ℝ, C*Real.exp (-(t/8)*x^2) :=
      norm_integral_le_of_norm_le
        ((integrable_exp_neg_mul_sq (by positivity : 0<t/8)).const_mul C) (ae_of_all _ hb)
    _ = C * Real.sqrt (π/(t/8)) := by rw [integral_const_mul, integral_gaussian]
    _ ≤ C * (2*π*t^(-(1:ℝ)/2)) := mul_le_mul_of_nonneg_left hs hC
    _ = _ := by ring

def energy (x : ℝ) := 2*(1-Real.cos x)

lemma energy_lower {x : ℝ} (hx : |x| ≤ π) : x^2/4 ≤ energy x := by
  have hc := Real.cos_le_one_sub_mul_cos_sq hx
  have hp : 1/4 ≤ 4/π^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hi := mul_le_mul_of_nonneg_right hp (sq_nonneg x)
  unfold energy
  rw [div_eq_mul_inv (2:ℝ)] at hc
  rw [div_eq_mul_inv (4:ℝ)] at hi
  linarith only [hc, hi]

lemma wave_re (x : ℝ) : (wave x).re = Real.cos x := by
  simp [wave, Complex.exp_mul_I, ← Complex.ofReal_cos]

lemma symbol_norm (a b : ℝ≥0) (m : ℕ) (x : ℝ) :
    ‖symbol a b m x‖ = Real.exp (-((a:ℝ)+b)*(1-Real.cos x)) := by
  rw [symbol, norm_mul, norm_wave, one_mul, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, wave_re]
  ring

lemma mass_le {t : ℝ} (ht : 0 < t) (a b : ℝ≥0) (hab : 2*t ≤ (a:ℝ)+b) (m : ℕ) :
    mass a b m ≤ t^(-(1:ℝ)/2) := by
  have hi (x : ℝ) : ‖(Set.Ioc (-π) π).indicator (symbol a b m) x‖ ≤
      1 * Real.exp (-(t/8)*x^2) := by
    rw [one_mul]
    by_cases hx : x ∈ Set.Ioc (-π) π
    · rw [Set.indicator_of_mem hx, symbol_norm, Real.exp_le_exp]
      have he := energy_lower (abs_le.mpr ⟨hx.1.le,hx.2⟩)
      unfold energy at he
      linarith only [mul_le_mul_of_nonneg_left he ht.le, mul_nonneg ht.le (sq_nonneg x),
        mul_le_mul_of_nonneg_right hab (sub_nonneg.mpr (Real.cos_le_one x))]
    rw [Set.indicator_of_notMem hx, norm_zero]
    positivity
  have hc := compress (z := mass a b m) ht zero_le_one _
    (by rw [integral_indicator measurableSet_Ioc, mass_fourier]) hi
  simpa [abs_of_nonneg (mass_nonneg a b m)] using hc

lemma q_le {t : ℝ} (ht : 1 ≤ t) (m : ℕ) : q t m ≤ t^(-(1:ℝ)/2) := by
  have h : 0 < t := by linarith
  rw [self_rates h.le]
  exact mass_le h _ _ (by change 2*t ≤ t+t; linarith) m

/-- Reciprocal tilting preserves the product of the two rates. -/
lemma q_tail {t : ℝ} (ht : 1 ≤ t) (m : ℕ) :
    q t m ≤ Real.exp 1 * t^(-(1:ℝ)/2) * Real.exp (-(m:ℝ)/(2*Real.sqrt t)) := by
  have h : 0 < t := by linarith
  let s := Real.sqrt t
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr ht
  have hs' : 0 < s := by linarith
  let r := 1+s⁻¹
  have hr : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have hr' : 0 < r := by linarith
  have he : t*r+t/r-2*t = 1/r := by
    rw [← show s^2 = t from Real.sq_sqrt h.le]
    unfold r
    field_simp
    ring
  have hl : 2*t ≤ t*r+t/r := by linarith only [he, show 0 < 1/r by positivity]
  have hu : t*r+t/r-2*t ≤ 1 := by rw [he, div_le_iff₀ hr', one_mul]; exact hr
  have hi : r⁻¹ ≤ Real.exp (-1/(2*s)) := by
    calc
      r⁻¹ = -1/(s+1)+1 := by unfold r; field_simp; ring
      _ ≤ -1/(2*s)+1 := by
        gcongr ?_ + (1:ℝ)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      _ ≤ _ := Real.add_one_le_exp _
  have hp : (r^m)⁻¹ ≤ Real.exp (-(m:ℝ)/(2*s)) := by
    rw [← inv_pow]
    refine (pow_le_pow_left₀ (by positivity) hi m).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [change_rates h.le hr', mul_right_comm]
  exact mul_le_mul (mul_le_mul (Real.exp_le_exp.mpr hu) 
    (mass_le h ⟨t*r, by positivity⟩ ⟨t/r, by positivity⟩ hl m)
    (mass_nonneg _ _ _) (Real.exp_pos _).le) hp (by positivity) (by positivity)


lemma energy_error (x : ℝ) : 0 ≤ x^2 - energy x ∧ x^2 - energy x ≤ x^4/12 := by
  refine ⟨by unfold energy; linarith [Real.one_sub_sq_div_two_le_cos (x:=x)], ?_⟩
  let y := x/2
  have h : |y + Real.sin y| ≤ 2 * |y| := by
    linarith only [abs_add_le y (Real.sin y), Real.abs_sin_le_abs (x := y)]
  have hd : (y-Real.sin y)*(y+Real.sin y) ≤ y^4/3 := by
    calc
      _ ≤ |(y-Real.sin y)*(y+Real.sin y)| := le_abs_self _
      _ ≤ (|y|^3/6)*(2*|y|) := by
        rw [abs_mul]
        exact mul_le_mul (Real.abs_sub_sin_le _) h (abs_nonneg _) (by positivity)
      _ = |y|^4/3 := by ring
      _ = y^4/3 := by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs, pow_mul]
  have hsq := Real.sin_sq_eq_half_sub y
  rw [show 2*y = x by unfold y; ring] at hsq
  unfold y at hd hsq
  unfold energy
  linarith only [hd, hsq]

lemma exp_gap {a b : ℝ} (hab : a ≤ b) :
    |Real.exp (-a)-Real.exp (-b)| ≤ (b-a)*Real.exp (-a) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab)))]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a-b)) (Real.exp_pos (-a)).le
  rw [← Real.exp_add, show a-b + -a = -b by ring] at h
  linarith

lemma exp_compress {t x : ℝ} (ht : 0 < t) :
    t*(x^4/12) * Real.exp (-(t*x^2/4)) ≤ (11/t)*Real.exp (-(t/8)*x^2) := by
  let u := t*x^2/8
  have hu : 0 ≤ u := by unfold u; positivity
  have hp := Real.pow_div_factorial_le_exp u hu 2
  norm_num [Nat.factorial] at hp
  have hp' : t * (x^4/12) ≤ 11/t * Real.exp u := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    unfold u at hp ⊢
    linarith only [hp, Real.exp_pos (t*x^2/8)]
  refine (mul_le_mul_of_nonneg_right hp' (Real.exp_pos (-(t*x^2/4))).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add, show u + -(t*x^2/4) = -(t/8)*x^2 by unfold u; ring]

lemma gaussian_inside {t x : ℝ} (ht : 0 < t) (hx : |x| ≤ π) :
    |Real.exp (-t*energy x) - Real.exp (-t*x^2)| ≤ (11/t)*Real.exp (-(t/8)*x^2) := by
  have hd := energy_error x
  have he := energy_lower hx
  rw [neg_mul, neg_mul t (x^2)]
  refine (exp_gap (mul_le_mul_of_nonneg_left (sub_nonneg.mp hd.1) ht.le)).trans ?_
  refine le_trans ?_ (exp_compress ht)
  rw [← mul_sub]
  apply mul_le_mul (mul_le_mul_of_nonneg_left hd.2 ht.le) _ (Real.exp_pos _).le (by positivity)
  rw [Real.exp_le_exp, neg_le_neg_iff, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left he ht.le

lemma gaussian_outside {t x : ℝ} (ht : 0 < t) (hx : π ≤ |x|) :
    Real.exp (-t*x^2) ≤ (11/t)*Real.exp (-(t/8)*x^2) := by
  have hx' : 8 ≤ x^2 := by
    have h := pow_le_pow_left₀ Real.pi_pos.le hx 2
    rw [sq_abs] at h
    nlinarith [Real.pi_gt_three]
  have hu : t ≤ t*x^2/8 := by linarith [mul_le_mul_of_nonneg_left hx' ht.le]
  have h : t ≤ Real.exp (t*x^2/8) := by linarith [Real.add_one_le_exp (t*x^2/8)]
  rw [div_mul_eq_mul_div, le_div_iff₀ ht, mul_comm (Real.exp _)]
  calc
    _ ≤ Real.exp (t*x^2/8) * Real.exp (-t*x^2) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ ≤ Real.exp (-(t/8)*x^2) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith [mul_nonneg ht.le (sq_nonneg x)]
    _ ≤ _ := by linarith [Real.exp_pos (-(t/8)*x^2)]


lemma wave_pair (x : ℝ) : wave x + wave (-x) = ((2*Real.cos x:ℝ):ℂ) := by
  simp only [wave, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
    Complex.sin_neg, Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_ofNat]
  ring

lemma self_symbol {t : ℝ} (ht : 0 ≤ t) (m : ℕ) (x : ℝ) :
    symbol ⟨t,ht⟩ ⟨t,ht⟩ m x = wave (-(m:ℝ)*x) * (Real.exp (-t*energy x):ℂ) := by
  change wave _ * Complex.exp ((t:ℂ)*(wave x-1) + t*(wave (-x)-1)) = _
  rw [← mul_add, sub_add_sub_comm, wave_pair, Complex.ofReal_exp]
  unfold energy
  push_cast
  ring_nf

def normal (t : ℝ) (m : ℕ) (x : ℝ) : ℂ :=
  wave (-(m:ℝ)*x) * (Real.exp (-t*x^2):ℂ)

lemma normal_integrable {t : ℝ} (ht : 0 < t) (m : ℕ) : Integrable (normal t m) := by
  refine (integrable_exp_neg_mul_sq ht).mono' ?_ (ae_of_all _ fun x => ?_)
  · unfold normal wave
    fun_prop
  rw [normal, norm_mul, norm_wave, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

lemma normal_factor {t : ℝ} (ht : 0 < t) :
    Real.sqrt (π/t) = 2*π*(4*π*t)^(-(1:ℝ)/2) := by
  rw [neg_div, Real.rpow_neg (by positivity : 0 ≤ 4*π*t), ← Real.sqrt_eq_rpow]
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity), mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  field_simp
  norm_num

lemma normal_fourier {t : ℝ} (ht : 0 < t) (m : ℕ) :
    (∫ x, normal t m x) =
      ((2*π*((4*π*t)^(-(1:ℝ)/2) * Real.exp (-((m:ℝ)^2)/(4*t))):ℝ):ℂ) := by
  have hi : normal t m =
      fun x : ℝ => Complex.exp (Complex.I * (-(m:ℂ)) * x) * Complex.exp (-(t:ℂ) * x^2) := by
    funext x
    unfold normal wave
    push_cast
    ring_nf
  rw [hi, fourierIntegral_gaussian (b := (t:ℂ)) (by simpa using ht), ← mul_assoc,
    ← normal_factor ht, Real.sqrt_eq_rpow, Complex.ofReal_mul,
    Complex.ofReal_cpow (by positivity)]
  push_cast
  rw [neg_sq]

lemma symbol_error {t : ℝ} (ht : 0 < t) (m : ℕ) (x : ℝ) :
    ‖(Set.Ioc (-π) π).indicator (symbol ⟨t,ht.le⟩ ⟨t,ht.le⟩ m) x - normal t m x‖ ≤
      (11/t)*Real.exp (-(t/8)*x^2) := by
  unfold normal
  by_cases hx : x ∈ Set.Ioc (-π) π
  · rw [Set.indicator_of_mem hx, self_symbol, ← mul_sub, ← Complex.ofReal_sub,
      norm_mul, norm_wave, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact gaussian_inside ht (abs_le.mpr ⟨hx.1.le, hx.2⟩)
  have hx' : π ≤ |x| := by
    by_contra! h
    exact hx ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩
  rw [Set.indicator_of_notMem hx, zero_sub, norm_neg, norm_mul, norm_wave, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact gaussian_outside ht hx'

/-- Comparison with the real-line heat kernel, uniform in the endpoint. -/
lemma q_gaussian {t : ℝ} (ht : 1 ≤ t) (m : ℕ) :
    |q t m - (4*π*t)^(-(1:ℝ)/2) * Real.exp (-((m:ℝ)^2)/(4*t))| ≤
      11 * t^(-(3:ℝ)/2) := by
  have h : 0 < t := by linarith
  have hs : Integrable ((Set.Ioc (-π) π).indicator (symbol ⟨t,h.le⟩ ⟨t,h.le⟩ m)) := by
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
    apply Continuous.integrableOn_Ioc
    unfold symbol wave
    fun_prop
  have hpow : 11 * t^(-(3:ℝ)/2) = 11/t * t^(-(1:ℝ)/2) := by
    rw [div_eq_mul_inv (11:ℝ) t, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add h]
    ring_nf
  rw [hpow]
  refine compress h (by positivity) _ ?_ (symbol_error h m)
  erw [integral_sub hs (normal_integrable h m), integral_indicator measurableSet_Ioc,
    mass_fourier, normal_fourier h, self_rates h.le, mul_sub, Complex.ofReal_sub]

end
end TothHeatLine

/-! A marked Poisson bridge at finitely many rational times.
The Fourier constraint permits one common phase shift for all increments.
Rotating the sum of their phases to the positive real axis gives an exact
formula in terms of the unmarked one-dimensional return probability. -/

namespace TothHeatBridge

open MeasureTheory ProbabilityTheory Filter TothHeatLine
open scoped Topology NNReal Real
noncomputable section

variable {M d n : ℕ}

abbrev Counts (M : ℕ) := Fin M → ℕ × ℕ

def jump (p : ℕ × ℕ) : ℤ := (p.1:ℤ) - p.2

def total (w : Counts M) : ℤ := ∑ r, jump (w r)

def phase (θ : Fin M → ℝ) (w : Counts M) : ℝ := ∑ r, (jump (w r):ℝ) * θ r

def angle (θ : Fin M → ℝ) := ∑ r, wave (θ r)

def cells (a : ℝ≥0) (M : ℕ) : Measure (Counts M) :=
  Measure.pi fun _ => (poissonMeasure a).prod (poissonMeasure a)

instance (a : ℝ≥0) (M : ℕ) : IsProbabilityMeasure (cells a M) := by
  unfold cells
  infer_instance

lemma wave_sum {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    wave (∑ i, u i) = ∏ i, wave (u i) := by
  simp only [wave, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

lemma pair_char (a : ℝ≥0) (x : ℝ) :
    (∫ p, wave ((jump p:ℝ)*x) ∂(poissonMeasure a).prod (poissonMeasure a)) =
      (Real.exp (-(a:ℝ)*energy x):ℂ) := by
  have h (p : ℕ × ℕ) :
      wave ((jump p:ℝ)*x) = wave ((p.1:ℝ)*x) * wave ((p.2:ℝ)*(-x)) := by
    rw [← wave_add]
    unfold jump
    push_cast
    ring_nf
  simp_rw [h]
  rw [integral_prod_mul (fun k : ℕ => wave ((k:ℝ)*x)) (fun k : ℕ => wave ((k:ℝ)*(-x))),
    poisson_wave, poisson_wave, ← Complex.exp_add, ← mul_add, sub_add_sub_comm, wave_pair]
  unfold energy
  push_cast
  ring_nf

lemma cells_char (a : ℝ≥0) (θ : Fin M → ℝ) (x : ℝ) :
    (∫ w, wave ((total w:ℝ)*x) * wave (phase θ w) ∂cells a M) =
      (Real.exp (-(a:ℝ)*∑ r, energy (x + θ r)):ℂ) := by
  have h (w : Counts M) : wave ((total w:ℝ)*x) * wave (phase θ w) =
      ∏ r, wave ((jump (w r):ℝ)*(x + θ r)) := by
    rw [← wave_add, ← wave_sum]
    unfold total phase
    push_cast
    simp only [Finset.sum_mul, mul_add, Finset.sum_add_distrib]
  simp_rw [h]
  rw [cells, integral_fintype_prod_eq_prod (fun r (p : ℕ × ℕ) => wave ((jump p:ℝ)*(x + θ r))),
    Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun _ _ => pair_char _ _

lemma rotation (θ : Fin M → ℝ) (x : ℝ) :
    ∑ r, Real.cos (x - (angle θ).arg + θ r) = Real.cos x * ‖angle θ‖ := by
  have h : (∑ r, wave (x - (angle θ).arg + θ r)) = wave x * (‖angle θ‖:ℂ) := by
    simp_rw [wave_add]
    rw [← Finset.mul_sum]
    change wave (x - (angle θ).arg) * angle θ = _
    calc
      _ = wave (x - (angle θ).arg) * ((‖angle θ‖:ℂ) * wave (angle θ).arg) := by
        rw [show (‖angle θ‖:ℂ) * wave (angle θ).arg = angle θ from
          Complex.norm_mul_exp_arg_mul_I _]
      _ = _ := by rw [mul_left_comm, ← wave_add, sub_add_cancel, mul_comm]
  simpa only [Complex.re_sum, wave_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] using congrArg Complex.re h

def amp (a : ℝ) (θ : Fin M → ℝ) :=
  Real.exp (-2*a*(M-‖angle θ‖)) * q (a * ‖angle θ‖) 0

lemma rotated_char (a : ℝ≥0) (θ : Fin M → ℝ) (x : ℝ) :
    (∫ w, wave ((total w:ℝ)*x) *
      (wave ((total w:ℝ)*(-(angle θ).arg)) * wave (phase θ w)) ∂cells a M) =
    (Real.exp (-2*(a:ℝ)*(M-‖angle θ‖)):ℂ) *
      symbol ⟨a * ‖angle θ‖, by positivity⟩ ⟨a * ‖angle θ‖, by positivity⟩ 0 x := by
  simp_rw [← mul_assoc, ← wave_add, ← mul_add, ← sub_eq_add_neg, wave_add]
  erw [cells_char, self_symbol]
  have h : ∑ r, energy (x - (angle θ).arg + θ r) =
      2*((M:ℝ)-Real.cos x * ‖angle θ‖) := by
    unfold energy
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, rotation]
    simp
  rw [h]
  simp only [Nat.cast_zero, neg_zero, zero_mul, show wave 0 = 1 by simp [wave], one_mul,
    ← Complex.ofReal_mul, ← Real.exp_add]
  unfold energy
  congr 2
  ring

lemma marked_cells (a : ℝ≥0) (θ : Fin M → ℝ) :
    (∫ w, if total w = 0 then wave (phase θ w) else 0 ∂cells a M) = (amp a θ : ℂ) := by
  let Y := fun w : Counts M => wave ((total w:ℝ)*(-(angle θ).arg)) * wave (phase θ w)
  have h := marked (cells a M) total Y .of_discrete .of_discrete (by simp [Y])
  have hy (w : Counts M) : (if total w = 0 then Y w else 0) =
      if total w = 0 then wave (phase θ w) else 0 := by
    split
    · next he => simp [Y, he, wave]
    rfl
  simp_rw [hy] at h
  unfold Y at h
  simp_rw [rotated_char] at h
  erw [integral_const_mul, mass_fourier] at h
  apply mul_left_cancel₀ (by exact_mod_cast (show (2:ℝ)*π ≠ 0 by positivity) :
    ((2*π:ℝ):ℂ) ≠ 0)
  rw [← h, amp, self_rates (by positivity : 0 ≤ (a:ℝ) * ‖angle θ‖)]
  push_cast
  ring


lemma angle_sq (θ : Fin M → ℝ) :
    ∑ r, ∑ s, energy (θ r - θ s) = 2*((M:ℝ)^2 - ‖angle θ‖^2) := by
  have him (x : ℝ) : (wave x).im = Real.sin x := by
    simp [wave, Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
  have h : ∑ r, ∑ s, Real.cos (θ r - θ s) = ‖angle θ‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, angle, Complex.re_sum, Complex.im_sum]
    simp only [wave_re, him, Real.cos_sub, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
  unfold energy
  simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  rw [h]
  simp [sq]

lemma energy_limit (x : ℝ) :
    Tendsto (fun b : ℝ => b * energy (x/Real.sqrt b)) atTop (𝓝 (x^2)) := by
  have h : Tendsto (fun b : ℝ => x^2-b*energy (x/Real.sqrt b)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((tendsto_const_nhds (x:= x^4/12)).div_atTop tendsto_id) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
      have e := mul_nonneg hb.le (energy_error (x/Real.sqrt b)).1
      rw [mul_sub, div_pow, Real.sq_sqrt hb.le, mul_div_cancel₀ _ hb.ne'] at e
      exact e
    filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
    have e := mul_le_mul_of_nonneg_left (energy_error (x/Real.sqrt b)).2 hb.le
    rw [mul_sub, div_pow, Real.sq_sqrt hb.le, mul_div_cancel₀ _ hb.ne'] at e
    refine e.trans_eq ?_
    change b * ((x/Real.sqrt b)^4 / 12) = x^4/12/b
    rw [div_pow, show (Real.sqrt b)^4 = b^2 by
      rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hb.le]]
    field_simp
  have h' := (tendsto_const_nhds (x := x^2)).sub h
  rw [sub_zero] at h'
  refine h'.congr' (Eventually.of_forall fun b => ?_)
  ring

def shifted (b : ℝ) (u : Fin M → ℝ) := fun r => u r / Real.sqrt b

def radius (b : ℝ) (u : Fin M → ℝ) := ‖angle (shifted b u)‖

lemma radius_limit (u : Fin M → ℝ) :
    Tendsto (fun b => radius b u) atTop (𝓝 (M:ℝ)) := by
  have hw : Continuous wave := by unfold wave; fun_prop
  have h : Tendsto (fun b => angle (shifted b u)) atTop (𝓝 (∑ _ : Fin M, wave 0)) := by
    exact tendsto_finsetSum _ fun r _ =>
      (hw.tendsto 0).comp ((tendsto_const_nhds (x := u r)).div_atTop Real.tendsto_sqrt_atTop)
  simpa [radius, show wave 0 = 1 by simp [wave]] using h.norm

def spread (u : Fin M → ℝ) := ∑ r, ∑ s, (u r-u s)^2

lemma radius_gap (hM : 0 < M) (u : Fin M → ℝ) :
    Tendsto (fun b => 2*b*((M:ℝ)-radius b u)) atTop (𝓝 (spread u / (2*M))) := by
  have h : Tendsto (fun b => ∑ r, ∑ s, b*energy ((u r-u s)/Real.sqrt b))
      atTop (𝓝 (spread u)) :=
    tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun s _ => energy_limit _
  have hm : 0 < (M:ℝ) := by positivity
  have h' := h.div ((tendsto_const_nhds (x:=(M:ℝ))).add (radius_limit u)) (by positivity)
  rw [← two_mul (M:ℝ)] at h'
  refine h'.congr' (Eventually.of_forall fun b => ?_)
  simp_rw [sub_div, ← Finset.mul_sum]
  change b * (∑ r, ∑ s, energy (shifted b u r - shifted b u s)) / ((M:ℝ)+radius b u) = _
  rw [angle_sq, radius]
  have hp : 0 < (M:ℝ)+‖angle (shifted b u)‖ := by positivity
  rw [div_eq_iff hp.ne']
  ring

lemma scaled_q_limit :
    Tendsto (fun t : ℝ => Real.sqrt t * q t 0) atTop (𝓝 ((4*π)^(-(1:ℝ)/2))) := by
  have h : ∀ᶠ t : ℝ in atTop, |Real.sqrt t * q t 0 - (4*π)^(-(1:ℝ)/2)| ≤ 11/t := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    have ht' : 0 < t := by linarith
    have h := mul_le_mul_of_nonneg_left (q_gaussian ht 0) (Real.sqrt_nonneg t)
    have h₁ : Real.sqrt t * (4*π*t)^(-(1:ℝ)/2) = (4*π)^(-(1:ℝ)/2) := by
      rw [Real.mul_rpow (by positivity) ht'.le, Real.sqrt_eq_rpow, mul_left_comm,
        ← Real.rpow_add ht', show (1:ℝ)/2 + -1/2 = 0 by ring, Real.rpow_zero, mul_one]
    have h₂ : Real.sqrt t * (11*t^(-(3:ℝ)/2)) = 11/t := by
      rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add ht',
        show (1:ℝ)/2 + -3/2 = -1 by ring, Real.rpow_neg_one, div_eq_mul_inv]
    rw [h₂, ← abs_of_nonneg (Real.sqrt_nonneg t), ← abs_mul, mul_sub] at h
    simpa only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      neg_zero, zero_div, Real.exp_zero, mul_one, h₁] using h
  have h' : Tendsto (fun t : ℝ => Real.sqrt t * q t 0 - (4*π)^(-(1:ℝ)/2)) atTop (𝓝 0) := by
    have hn := (tendsto_const_nhds (x:=(11:ℝ))).div_atTop tendsto_id
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hn.neg) hn ?_ ?_
    · exact h.mono fun _ e => (abs_le.mp e).1
    exact h.mono fun _ e => (abs_le.mp e).2
  simpa using h'.add_const ((4*π)^(-(1:ℝ)/2))


/-- One coordinate of a marked return probability, with mesh width c. -/
lemma amp_limit (hM : 0 < M) {c : ℝ} (hc : 0 < c) (u : Fin M → ℝ) :
    Tendsto (fun b => Real.sqrt b * amp (b*c) (shifted b u)) atTop
      (𝓝 (Real.exp (-(c * (spread u / (2*M)))) * (4*π*(c*M))^(-(1:ℝ)/2))) := by
  have hr := (radius_limit u).const_mul c
  have hp : 0 < c*M := by positivity
  have ht : Tendsto (fun b => b*(c*radius b u)) atTop atTop :=
    Tendsto.atTop_mul_pos hp tendsto_id hr
  have hq := (scaled_q_limit.comp ht).div hr.sqrt (by positivity)
  have he := Real.continuous_exp.continuousAt.tendsto.comp ((radius_gap hM u).const_mul c).neg
  have hfac : (4*π*(c*M))^(-(1:ℝ)/2) = (4*π)^(-(1:ℝ)/2) / Real.sqrt (c*M) := by
    rw [Real.mul_rpow (by positivity) hp.le, div_eq_mul_inv _ (Real.sqrt (c*M)), Real.sqrt_eq_rpow,
      ← Real.rpow_neg hp.le, neg_div]
  rw [hfac]
  refine (he.mul hq).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ), hr.eventually (lt_mem_nhds hp)] with b hb hr'
  change 0 < c * radius b u at hr'
  change Real.exp (-(c*(2*b*((M:ℝ)-radius b u)))) *
    (Real.sqrt (b*(c*radius b u)) * q (b*(c*radius b u)) 0 / Real.sqrt (c*radius b u)) = _
  have h : 0 < Real.sqrt (c*radius b u) := Real.sqrt_pos.mpr hr'
  rw [Real.sqrt_mul hb.le, ← mul_assoc b c, amp,
    show -(c*(2*b*((M:ℝ)-radius b u))) = -2*(b*c)*((M:ℝ)-radius b u) by ring]
  change _ = Real.sqrt b * (Real.exp (-2*(b*c)*(M-radius b u)) * q (b*c*radius b u) 0)
  field_simp


abbrev Dir (d : ℕ) := Fin d × Bool

variable {Ξ : Type} [MeasurableSpace Ξ]

/-- The increment hypothesis uses exactly the finite tests in the window problem. -/
def JointLaw (ν : Measure Ξ) (N : Dir d → ℝ → Ξ → ℕ) :=
  ∀ (n : ℕ) (e : Fin n → Dir d) (a b : Fin n → ℝ) (k : Fin n → ℕ),
    (∀ i, 0 ≤ a i ∧ a i < b i) →
    (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
    (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
      ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)

lemma JointLaw.finite {ν : Measure Ξ} {N : Dir d → ℝ → Ξ → ℕ} (h : JointLaw ν N)
    {ι : Type} [Fintype ι] (e : ι → Dir d) (a b : ι → ℝ) (k : ι → ℕ)
    (ha : ∀ i, 0 ≤ a i ∧ a i < b i)
    (he : ∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) :
    (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
      ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ) := by
  let g := (Fintype.equivFin ι).symm
  have h' := h _ (e ∘ g) (a ∘ g) (b ∘ g) (k ∘ g) (fun i => ha (g i))
    (fun i j hij => he _ _ (g.injective.ne hij))
  rw [← g.prod_comp (fun i => Real.exp (-(b i-a i)) * (b i-a i) ^ k i / (k i).factorial)]
  refine Eq.trans ?_ h'
  congr 2
  ext ξ
  exact g.surjective.forall (p := fun i => N (e i) (b i) ξ - N (e i) (a i) ξ = k i)

def increments (N : Dir d → ℝ → Ξ → ℕ) (a : ℝ) (M : ℕ) (ξ : Ξ) (i : Fin d) (r : Fin M) :=
  (N (i,true) (((r.val:ℝ)+1)*a) ξ - N (i,true) ((r.val:ℝ)*a) ξ,
   N (i,false) (((r.val:ℝ)+1)*a) ξ - N (i,false) ((r.val:ℝ)*a) ξ)

lemma increments_measurable {N : Dir d → ℝ → Ξ → ℕ}
    (hN : ∀ i t, Measurable (N i t)) (a : ℝ) (M : ℕ) :
    Measurable (increments N a M) := by
  unfold increments
  fun_prop

lemma prod_atom (a : ℝ≥0) (p : ℕ × ℕ) :
    (((poissonMeasure a).prod (poissonMeasure a)) {p}).toReal =
      weight a p.1 * weight a p.2 := by
  rw [← show ({p.1} : Set ℕ) ×ˢ {p.2} = {p} by simp,
    Measure.prod_prod, ENNReal.toReal_mul]
  exact congrArg₂ (· * ·) (poissonMeasure_real_singleton _ _) (poissonMeasure_real_singleton _ _)

lemma map_increments {ν : Measure Ξ} [IsProbabilityMeasure ν] {N : Dir d → ℝ → Ξ → ℕ}
    (hN : ∀ i t, Measurable (N i t)) (h : JointLaw ν N)
    (a : ℝ≥0) (ha : 0 < (a:ℝ)) (M : ℕ) :
    ν.map (increments N a M) = Measure.pi (fun _ : Fin d => cells a M) := by
  apply Measure.ext_of_singleton
  intro w
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [Measure.map_apply (increments_measurable hN _ _) (measurableSet_singleton w)]
  let I := Fin d × Fin M × Bool
  let e := fun j : I => (j.1,j.2.2)
  let l := fun j : I => (j.2.1.val:ℝ)*a
  let r := fun j : I => ((j.2.1.val:ℝ)+1)*a
  let k := fun j : I => if j.2.2 then (w j.1 j.2.1).1 else (w j.1 j.2.1).2
  have hl (j : I) : 0 ≤ l j ∧ l j < r j := by
    unfold l r
    exact ⟨by positivity, mul_lt_mul_of_pos_right (by linarith) ha⟩
  have hr (i j : I) (hij : i ≠ j) (he : e i = e j) : r i ≤ l j ∨ r j ≤ l i := by
    have hne : i.2.1 ≠ j.2.1 := by
      intro h'
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      exact hij (Prod.ext h₁ (Prod.ext h' h₂))
    unfold r l
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Or.inl (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) ha.le)
    exact Or.inr (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) ha.le)
  have heq : increments N a M ⁻¹' {w} =
      {ξ | ∀ j : I, N (e j) (r j) ξ - N (e j) (l j) ξ = k j} := by
    ext ξ
    change increments N a M ξ = w ↔ _
    constructor
    · intro hw
      simp only [Set.mem_ofPred_eq, k]
      rw [← hw]
      rintro ⟨i,r,b⟩
      cases b <;> rfl
    intro hw
    funext i r
    exact Prod.ext (hw (i,r,true)) (hw (i,r,false))
  have hw (j : I) : r j - l j = (a:ℝ) := by unfold r l; ring
  rw [heq, h.finite e l r k hl hr, Measure.pi_singleton, ENNReal.toReal_prod]
  simp_rw [hw]
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_prod_type, cells, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [prod_atom, Fintype.prod_bool]
  simp [k, weight, mul_comm]


/-- A common rational grid, allowing repeated observations and both endpoints. -/
structure Mesh (k : ℕ) (t : Fin n → ℚ) where
  count : ℕ
  width : ℝ
  index : Fin n → ℕ
  hc : 0 < count
  hw : 0 < width
  last : (k:ℝ) = width*count
  time : ∀ j, (t j:ℝ) = width*(index j)
  bound : ∀ j, index j ≤ count

lemma mesh_exists {k : ℕ} (hk : 0 < k) {t : Fin n → ℚ}
    (ht : ∀ j, 0 ≤ t j ∧ t j ≤ k) : Nonempty (Mesh k t) := by
  let L := ∏ j, (t j).den
  have hL : 0 < L := Finset.prod_pos fun j _ => Rat.den_pos (t j)
  have hℝ : 0 < (L:ℝ) := by positivity
  have h (j : Fin n) : ∃ m : ℕ, (t j:ℝ) = (L:ℝ)⁻¹*m := by
    have hd : (t j).den ∣ L :=
      Finset.dvd_prod_of_mem (fun j => (t j).den) (Finset.mem_univ j)
    obtain ⟨r, hr⟩ := hd
    have hn : 0 ≤ (t j).num := Rat.num_nonneg.mpr (ht j).1
    have hn' : ((t j).num.toNat:ℤ) = (t j).num := Int.toNat_of_nonneg hn
    have he : ((t j).num.toNat:ℝ) / (t j).den = (t j:ℝ) := by
      have hq := Rat.num_div_den (t j)
      rw [← hn'] at hq
      have he := congrArg (fun x : ℚ => (x:ℝ)) hq
      push_cast at he
      exact he
    refine ⟨(t j).num.toNat*r, ?_⟩
    have hr' : 0 < r := Nat.pos_of_ne_zero fun e => by simp [hr,e] at hL
    have hd' := Rat.den_pos (t j)
    rw [← he, hr]
    push_cast
    field_simp
  choose m hm using h
  refine ⟨⟨k*L, (L:ℝ)⁻¹, m, by positivity, by positivity, ?_, hm, ?_⟩⟩
  · push_cast
    field_simp
  intro j
  have hh : (t j:ℝ) ≤ k := by exact_mod_cast (ht j).2
  rw [hm, inv_mul_le_iff₀ hℝ, mul_comm] at hh
  exact_mod_cast hh

lemma sum_prefix {A : Type*} [AddCommMonoid A] {m : ℕ} (h : m ≤ M) (f : ℕ → A) :
    ∑ i : Fin M, (if i.val < m then f i.val else 0) = ∑ i ∈ Finset.range m, f i := by
  have hs : (Finset.range M).filter (fun i => i < m) = Finset.range m := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < m then f i else 0),
    ← Finset.sum_filter, hs]

def coeff (M : ℕ) (m : Fin n → ℕ) (u : Fin n → ℝ) (r : Fin M) :=
  ∑ j, if r.val < m j then u j else 0

lemma coeff_sum {m : Fin n → ℕ} (hm : ∀ j, m j ≤ M) (u : Fin n → ℝ) :
    ∑ r, coeff M m u r = ∑ j, u j * m j := by
  unfold coeff
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_prefix (hm j) (fun _ => u j)]
  simp [mul_comm]

lemma coeff_square {m : Fin n → ℕ} (hm : ∀ j, m j ≤ M) (u : Fin n → ℝ) :
    ∑ r, (coeff M m u r)^2 = ∑ j, ∑ l, u j*u l*min (m j:ℝ) (m l:ℝ) := by
  simp only [coeff, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h (r : Fin M) : (if r.val < m l then u l else 0)*(if r.val < m j then u j else 0) =
      if r.val < min (m j) (m l) then u j*u l else 0 := by
    by_cases h₁ : r.val < m l <;> by_cases h₂ : r.val < m j <;>
      simp [lt_min_iff, h₁, h₂, mul_comm]
  simp_rw [h]
  rw [sum_prefix ((min_le_left _ _).trans (hm j)) (fun _ => u j*u l)]
  simp [mul_comm]

lemma spread_eq (v : Fin M → ℝ) :
    spread v = 2*M * (∑ r, (v r)^2) - 2*(∑ r, v r)^2 := by
  unfold spread
  simp only [sub_sq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

def covariance (k : ℕ) (t : Fin n → ℚ) (u : Fin n → ℝ) :=
  ∑ j, ∑ l, u j*u l*(min (t j:ℝ) (t l:ℝ) - (t j:ℝ)*(t l:ℝ)/k)

lemma mesh_covariance {k : ℕ} {t : Fin n → ℚ} (g : Mesh k t) (u : Fin n → ℝ) :
    g.width*(spread (coeff g.count g.index u) / (2*g.count)) = covariance k t u := by
  rw [spread_eq, coeff_square g.bound, coeff_sum g.bound, sq]
  have hw := g.hw
  have hc := g.hc
  simp only [covariance, g.time, g.last, ← mul_min_of_nonneg _ _ hw.le,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  field_simp


def disp (N : Dir d → ℝ → Ξ → ℕ) (ξ : Ξ) (t : ℝ) (i : Fin d) : ℤ :=
  (N (i,true) t ξ:ℤ) - N (i,false) t ξ

def path (N : Dir d → ℝ → Ξ → ℕ) (b : ℝ) (ξ : Ξ) (t : ℚ) (i : Fin d) : ℝ :=
  (disp N ξ ((t:ℝ)*b) i:ℝ) / Real.sqrt b

section
omit [MeasurableSpace Ξ]

lemma increments_jump {N : Dir d → ℝ → Ξ → ℕ}
    (hmono : ∀ i ξ, Monotone (fun t => N i t ξ)) {a : ℝ} (ha : 0 ≤ a)
    (ξ : Ξ) (i : Fin d) (r : Fin M) :
    jump (increments N a M ξ i r) =
      disp N ξ (((r.val:ℝ)+1)*a) i - disp N ξ ((r.val:ℝ)*a) i := by
  have h : (r.val:ℝ)*a ≤ ((r.val:ℝ)+1)*a :=
    mul_le_mul_of_nonneg_right (by linarith) ha
  simp only [jump, increments, disp]
  rw [Int.ofNat_sub (hmono (i,true) ξ h), Int.ofNat_sub (hmono (i,false) ξ h)]
  ring

lemma prefix_disp {N : Dir d → ℝ → Ξ → ℕ} (h0 : ∀ i ξ, N i 0 ξ = 0)
    (hmono : ∀ i ξ, Monotone (fun t => N i t ξ)) {a : ℝ} (ha : 0 ≤ a)
    (ξ : Ξ) (i : Fin d) {m : ℕ} (hm : m ≤ M) :
    ∑ r : Fin M, (if r.val < m then jump (increments N a M ξ i r) else 0) =
      disp N ξ (m*a) i := by
  let f (r : ℕ) := disp N ξ (r*a) i
  have h (r : Fin M) : jump (increments N a M ξ i r) = f (r.val+1) - f r.val := by
    rw [increments_jump hmono ha]
    simp [f]
  simp_rw [h]
  rw [sum_prefix hm (fun r => f (r+1) - f r), Finset.sum_range_sub]
  simp [f, disp, h0]

lemma endpoint {k : ℕ} {t : Fin n → ℚ} (g : Mesh k t) {N : Dir d → ℝ → Ξ → ℕ}
    (h0 : ∀ i ξ, N i 0 ξ = 0) (hmono : ∀ i ξ, Monotone (fun t => N i t ξ))
    {b : ℝ} (hb : 0 < b) (ξ : Ξ) (i : Fin d) :
    total (increments N (b*g.width) g.count ξ i) = disp N ξ (k*b) i := by
  have h := prefix_disp h0 hmono (mul_nonneg hb.le g.hw.le) ξ i (le_refl g.count)
  rw [g.last, show g.width*g.count*b = g.count*(b*g.width) by ring]
  simpa [total] using h

lemma phase_coeff (w : Counts M) (m : Fin n → ℕ) (u : Fin n → ℝ) (b : ℝ) :
    phase (shifted b (coeff M m u)) w =
      ∑ j, u j * (((∑ r : Fin M, if r.val < m j then jump (w r) else 0 : ℤ):ℝ) /
        Real.sqrt b) := by
  simp only [phase, shifted, coeff, Finset.sum_div, Finset.mul_sum, Int.cast_sum, apply_ite,
    Int.cast_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
  split <;> ring

lemma marked_phase {k : ℕ} {t : Fin n → ℚ} (g : Mesh k t) {N : Dir d → ℝ → Ξ → ℕ}
    (h0 : ∀ i ξ, N i 0 ξ = 0) (hmono : ∀ i ξ, Monotone (fun t => N i t ξ))
    {b : ℝ} (hb : 0 < b) (u : Fin n → ℝ) (ξ : Ξ) (i : Fin d) :
    phase (shifted b (coeff g.count g.index u)) (increments N (b*g.width) g.count ξ i) =
      ∑ j, u j * path N b ξ (t j) i := by
  rw [phase_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [prefix_disp h0 hmono (mul_nonneg hb.le g.hw.le) ξ i (g.bound j),
    path, g.time, show g.width*g.index j*b = g.index j*(b*g.width) by ring]

end


def test (t : Fin n → ℚ) (u : Fin n → Fin d → ℝ) (p : ℚ → Fin d → ℝ) : ℂ :=
  Complex.exp (Complex.I * ((∑ j, ∑ i, u j i * p (t j) i : ℝ):ℂ))

def returned (ν : Measure Ξ) (N : Dir d → ℝ → Ξ → ℕ) (b : ℝ) (k : ℕ)
    (t : Fin n → ℚ) (u : Fin n → Fin d → ℝ) : ℂ :=
  ∫ ξ, if disp N ξ (k*b) = 0 then test t u (path N b ξ) else 0 ∂ν

def mark (θ : Fin M → ℝ) (w : Counts M) :=
  if total w = 0 then wave (phase θ w) else 0

omit [MeasurableSpace Ξ] in
lemma mark_factor {k : ℕ} {t : Fin n → ℚ} (g : Mesh k t) {N : Dir d → ℝ → Ξ → ℕ}
    (h0 : ∀ i ξ, N i 0 ξ = 0) (hmono : ∀ i ξ, Monotone (fun t => N i t ξ))
    {b : ℝ} (hb : 0 < b) (u : Fin n → Fin d → ℝ) (ξ : Ξ) :
    (if disp N ξ (k*b) = 0 then test t u (path N b ξ) else 0) =
      ∏ i, mark (shifted b (coeff g.count g.index (fun j => u j i)))
        (increments N (b*g.width) g.count ξ i) := by
  simp only [mark, endpoint g h0 hmono hb, marked_phase g h0 hmono hb, Finset.prod_ite_zero,
    Finset.mem_univ, forall_true_left, funext_iff, Pi.zero_apply]
  rw [← wave_sum, Finset.sum_comm, test, wave, mul_comm Complex.I]

def meshCF {k : ℕ} {t : Fin n → ℚ} (g : Mesh k t) (u : Fin n → Fin d → ℝ) (b : ℝ) :=
  ∏ i, amp (b*g.width) (shifted b (coeff g.count g.index (fun j => u j i)))

lemma returned_eq {k : ℕ} {t : Fin n → ℚ} (g : Mesh k t) (u : Fin n → Fin d → ℝ)
    {b : ℝ} (hb : 0 < b) {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {N : Dir d → ℝ → Ξ → ℕ} (hN : ∀ i t, Measurable (N i t))
    (h0 : ∀ i ξ, N i 0 ξ = 0) (hmono : ∀ i ξ, Monotone (fun s => N i s ξ))
    (hlaw : JointLaw ν N) :
    returned ν N b k t u = (meshCF g u b:ℂ) := by
  let a : ℝ≥0 := ⟨b*g.width, (mul_pos hb g.hw).le⟩
  let f := fun i => mark (shifted b (coeff g.count g.index (fun j => u j i)))
  let F := fun w : Fin d → Counts g.count => ∏ i, f i (w i)
  have hf : AEStronglyMeasurable F (ν.map (increments N a g.count)) :=
    Measurable.of_discrete.aestronglyMeasurable
  unfold returned
  simp_rw [mark_factor g h0 hmono hb]
  change (∫ ξ, F (increments N a g.count ξ) ∂ν) = _
  rw [← integral_map (increments_measurable hN _ _).aemeasurable hf,
    map_increments hN hlaw a (mul_pos hb g.hw)]
  unfold F
  rw [integral_fintype_prod_eq_prod f, meshCF, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun _ _ => marked_cells _ _


/-- The exponent used by the Gaussian bridge in the window problem. -/
def gaussian (k : ℕ) (t : Fin n → ℚ) (u : Fin n → Fin d → ℝ) :=
  Real.exp (-(∑ j, ∑ l, ∑ i, u j i*u l i*
    (min (t j:ℝ) (t l:ℝ) - (t j:ℝ)*(t l:ℝ)/k)))

lemma covariance_sum (k : ℕ) (t : Fin n → ℚ) (u : Fin n → Fin d → ℝ) :
    ∑ i, covariance k t (fun j => u j i) = ∑ j, ∑ l, ∑ i, u j i*u l i*
      (min (t j:ℝ) (t l:ℝ) - (t j:ℝ)*(t l:ℝ)/k) := by
  unfold covariance
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma factor_power (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (x^(-(1:ℝ)/2))^d = (x^((d:ℝ)/2))⁻¹ := by
  rw [← Real.rpow_mul_natCast hx, ← Real.rpow_neg hx, show -(1:ℝ)/2*d = -(d/2:ℝ) by ring]

lemma meshCF_limit {k : ℕ} {t : Fin n → ℚ} (g : Mesh k t) (u : Fin n → Fin d → ℝ) :
    Tendsto (fun b => (Real.sqrt b)^d * meshCF g u b) atTop
      (𝓝 (gaussian k t u / (4*π*k)^((d:ℝ)/2))) := by
  have h := tendsto_finsetProd (Finset.univ : Finset (Fin d)) fun i _ =>
    amp_limit g.hc g.hw (coeff g.count g.index (fun j => u j i))
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mesh_covariance, ← g.last, ← Real.exp_sum, Finset.sum_neg_distrib, covariance_sum] at h
  rw [factor_power d (by positivity : 0 ≤ 4*π*k)] at h
  rw [div_eq_mul_inv (gaussian k t u)]
  exact h

/-- The scaled finite-dimensional return characteristic function is independent
of the realization of the walks. Its deterministic representative converges to
the Gaussian bridge characteristic function times the return density. -/
theorem finite_marked {k : ℕ} (hk : 0 < k) {t : Fin n → ℚ}
    (ht : ∀ j, 0 ≤ t j ∧ t j ≤ k) (u : Fin n → Fin d → ℝ) :
    ∃ A : ℝ → ℂ, Tendsto A atTop (𝓝 ((gaussian k t u / (4*π*k)^((d:ℝ)/2):ℝ):ℂ)) ∧
      ∀ b : ℝ, 0 < b → ∀ (Ξ : Type) [MeasurableSpace Ξ]
        (ν : Measure Ξ) [IsProbabilityMeasure ν] (N : Dir d → ℝ → Ξ → ℕ),
        (∀ i s, Measurable (N i s)) → (∀ i ξ, N i 0 ξ = 0) →
        (∀ i ξ, Monotone (fun s => N i s ξ)) → JointLaw ν N →
        ((Real.sqrt b:ℂ)^d) * returned ν N b k t u = A b := by
  obtain ⟨g⟩ := mesh_exists hk ht
  refine ⟨fun b => (((Real.sqrt b)^d * meshCF g u b:ℝ):ℂ),
    Complex.continuous_ofReal.continuousAt.tendsto.comp (meshCF_limit g u), ?_⟩
  intro b hb Ξ _ ν _ N hN h0 hmono hlaw
  simp only [returned_eq g u hb hN h0 hmono hlaw, Complex.ofReal_mul, Complex.ofReal_pow]


/-- No marks and just one time increment. -/
def trivialMesh {k : ℕ} (hk : 0 < k) : Mesh k (fun _ : Fin 0 => (0:ℚ)) :=
  ⟨1, k, fun _ => 0, by decide, by positivity, by simp, by simp, by simp⟩

lemma unmarked {k : ℕ} (hk : 0 < k) (b : ℝ) :
    meshCF (trivialMesh hk) (fun _ _ => (0:ℝ) : Fin 0 → Fin d → ℝ) b = q (k*b) 0 ^ d := by
  have h : ∀ θ : Fin 1 → ℝ, ‖angle θ‖ = 1 := by
    intro θ
    rw [angle, Fintype.sum_unique, norm_wave]
  unfold meshCF
  change (∏ _ : Fin d, amp (b*k) (shifted b (coeff 1 (fun _ : Fin 0 => 0) (fun _ => 0)))) = _
  simp [amp, h, mul_comm]

lemma prob_limit (d : ℕ) {k : ℕ} (hk : 0 < k) :
    Tendsto (fun b => (Real.sqrt b)^d * q (k*b) 0 ^ d) atTop
      (𝓝 (1 / (4*π*k)^((d:ℝ)/2))) := by
  simpa only [unmarked, gaussian, Finset.univ_eq_empty, Finset.sum_empty, neg_zero,
    Real.exp_zero] using meshCF_limit (trivialMesh hk) (fun _ _ => (0:ℝ) : Fin 0 → Fin d → ℝ)

lemma meas_disp {N : Dir d → ℝ → Ξ → ℕ} (hN : ∀ i t, Measurable (N i t)) (s : ℝ) :
    Measurable (fun ξ => disp N ξ s) := by
  unfold disp
  fun_prop

lemma return_prob {k : ℕ} (hk : 0 < k) {b : ℝ} (hb : 0 < b)
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {N : Dir d → ℝ → Ξ → ℕ}
    (hN : ∀ i t, Measurable (N i t)) (h0 : ∀ i ξ, N i 0 ξ = 0)
    (hmono : ∀ i ξ, Monotone (fun s => N i s ξ)) (hlaw : JointLaw ν N) :
    ν.real {ξ | disp N ξ (k*b) = 0} = q (k*b) 0 ^ d := by
  have h := returned_eq (trivialMesh hk) (fun _ _ => (0:ℝ) : Fin 0 → Fin d → ℝ)
    hb hN h0 hmono hlaw
  let S := {ξ | disp N ξ (k*b) = 0}
  have hs : MeasurableSet S := (meas_disp hN _ ) (measurableSet_singleton 0)
  rw [unmarked] at h
  apply Complex.ofReal_inj.mp
  refine Eq.trans ?_ h
  have hI := integral_indicator_const (μ:=ν) (1:ℂ) hs
  rw [Complex.real_smul, mul_one] at hI
  rw [← hI, returned]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  by_cases hξ : disp N ξ (k*b) = 0 <;> simp [S, hξ, test]

lemma prob_bound (d : ℕ) {k : ℕ} (hk : 0 < k) {b : ℝ} (hb : 1 ≤ b) :
    (Real.sqrt b)^d * q (k*b) 0 ^ d ≤ (k:ℝ)^(-(d:ℝ)/2) := by
  have hb' : 0 < b := by linarith
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have ht : 1 ≤ k*b := one_le_mul_of_one_le_of_one_le hk' hb
  have hq := q_le ht 0
  have hfac : Real.sqrt b * (k*b)^(-(1:ℝ)/2) = (k:ℝ)^(-(1:ℝ)/2) := by
    rw [Real.mul_rpow (by positivity) hb'.le, Real.sqrt_eq_rpow, mul_left_comm,
      ← Real.rpow_add hb', show (1:ℝ)/2 + -1/2 = 0 by ring, Real.rpow_zero, mul_one]
  rw [← mul_pow, neg_div, Real.rpow_neg (by positivity), ← factor_power d (by positivity), ← hfac]
  exact pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (q_nonneg (by positivity) _))
    (mul_le_mul_of_nonneg_left hq (Real.sqrt_nonneg b)) _

/-- Division by the return probability gives the bridge characteristic
function. The normalizer has a strictly positive scaled limit. -/
theorem conditional_marked {k : ℕ} (hk : 0 < k) {t : Fin n → ℚ}
    (ht : ∀ j, 0 ≤ t j ∧ t j ≤ k) (u : Fin n → Fin d → ℝ) :
    ∃ A : ℝ → ℂ, Tendsto A atTop (𝓝 (gaussian k t u:ℂ)) ∧
      ∀ b : ℝ, 0 < b → ∀ (Ξ : Type) [MeasurableSpace Ξ]
        (ν : Measure Ξ) [IsProbabilityMeasure ν] (N : Dir d → ℝ → Ξ → ℕ),
        (∀ i s, Measurable (N i s)) → (∀ i ξ, N i 0 ξ = 0) →
        (∀ i ξ, Monotone (fun s => N i s ξ)) → JointLaw ν N →
        returned ν N b k t u / (ν.real {ξ | disp N ξ (k*b) = 0}:ℂ) = A b := by
  obtain ⟨g⟩ := mesh_exists hk ht
  have h := (meshCF_limit g u).div (prob_limit d hk) (by positivity)
  rw [div_div_div_cancel_right₀ (by positivity : (4*π*k)^((d:ℝ)/2) ≠ 0), div_one] at h
  have h' : Tendsto (fun b => meshCF g u b / q (k*b) 0 ^ d) atTop (𝓝 (gaussian k t u)) := by
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
    exact mul_div_mul_left _ _ (by positivity : (Real.sqrt b)^d ≠ 0)
  refine ⟨fun b => ((meshCF g u b / q (k*b) 0 ^ d:ℝ):ℂ),
    Complex.continuous_ofReal.continuousAt.tendsto.comp h', ?_⟩
  intro b hb Ξ _ ν _ N hN h0 hmono hlaw
  simp only [returned_eq g u hb hN h0 hmono hlaw, return_prob hk hb hN h0 hmono hlaw,
    Complex.ofReal_div]

end
end TothHeatBridge

/-! Weak convergence on the rational path space. We condition only on the
endpoint. Every finite family of evaluation maps has a Euclidean target, so
Lévy's theorem applies without any norm on the space of full paths.
An open set is exhausted by its open cylinders on finite coordinate sets. -/

namespace TothHeatBridge

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section

variable {d n k : ℕ}

abbrev Paths (d : ℕ) := ℚ → Fin d → ℝ

def clip (k : ℕ) (q : ℚ) := min (k:ℚ) (max 0 q)

def clamped (k : ℕ) (p : Paths d) : Paths d := fun q => p (clip k q)

lemma clip_bounds (k : ℕ) (q : ℚ) : 0 ≤ clip k q ∧ clip k q ≤ k :=
  ⟨le_min (by positivity) (le_max_left _ _), min_le_left _ _⟩

lemma continuous_clamped (k : ℕ) : Continuous (clamped (d:=d) k) :=
  continuous_pi fun _ => continuous_apply _

section Conditioning

variable {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {N : Dir d → ℝ → Ξ → ℕ} {b : ℝ}

/-- The original probability is used on null events to make this construction
total. Positive scales in the walk problem always give positive return mass. -/
def conditioned (ν : Measure Ξ) [IsProbabilityMeasure ν] (E : Set Ξ) :
    ProbabilityMeasure Ξ :=
  ⟨if ν E = 0 then ν else ProbabilityTheory.cond ν E, by
    split
    · infer_instance
    next h => exact cond_isProbabilityMeasure h⟩

def law (ν : Measure Ξ) [IsProbabilityMeasure ν] (N : Dir d → ℝ → Ξ → ℕ)
    (b : ℝ) (k : ℕ) : ProbabilityMeasure (Paths d) :=
  (conditioned ν {ξ | disp N ξ (k*b) = 0}).map fun ξ => clamped k (path N b ξ)

lemma meas_path (hN : ∀ i t, Measurable (N i t)) (b : ℝ) : Measurable (path N b) := by
  refine Measurable.of_eval fun q => Measurable.of_eval fun i => ?_
  unfold path disp
  fun_prop

lemma meas_clamped_path (hN : ∀ i t, Measurable (N i t)) (b : ℝ) (k : ℕ) :
    Measurable (fun ξ => clamped k (path N b ξ)) :=
  (continuous_clamped k).measurable.comp (meas_path hN b)

omit [IsProbabilityMeasure ν] in
/-- All endpoint counts can vanish simultaneously. -/
lemma return_ne_zero (hk : 0 < k) (hb : 0 < b) (h0 : ∀ i ξ, N i 0 ξ = 0)
    (hlaw : JointLaw ν N) : ν {ξ | disp N ξ (k*b) = 0} ≠ 0 := by
  let E := {ξ | ∀ i, N i (k*b) ξ - N i 0 ξ = 0}
  have h : 0 < (ν E).toReal := by
    have h' := hlaw.finite (id : Dir d → Dir d) (fun _ => 0) (fun _ => k*b) (fun _ => 0)
      (fun _ => ⟨le_rfl, by positivity⟩) (fun _ _ hij he => (hij he).elim)
    refine lt_of_lt_of_eq ?_ h'.symm
    exact Finset.prod_pos fun _ _ => by simp [Real.exp_pos]
  have hs : E ⊆ {ξ | disp N ξ (k*b) = 0} := by
    intro ξ hξ
    have hz (i : Dir d) : N i (k*b) ξ = 0 := by simpa [h0] using hξ i
    funext i
    simp [disp, hz]
  exact ne_of_gt ((ENNReal.toReal_pos_iff.mp h).1.trans_le (measure_mono hs))

lemma law_integral_smul (hk : 0 < k) (hb : 0 < b) (hN : ∀ i t, Measurable (N i t))
    (h0 : ∀ i ξ, N i 0 ξ = 0) (hlaw : JointLaw ν N)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {g : Paths d → E} (hg : Measurable g) :
    (∫ p, g p ∂(law ν N b k : Measure (Paths d))) =
      (ν.real {ξ | disp N ξ (k*b) = 0})⁻¹ •
        (∫ ξ, if disp N ξ (k*b) = 0 then g (clamped k (path N b ξ)) else 0 ∂ν) := by
  have h := return_ne_zero hk hb h0 hlaw
  have hs : MeasurableSet {ξ | disp N ξ (k*b) = 0} :=
    (meas_disp hN _) (measurableSet_singleton 0)
  have he : (conditioned ν {ξ | disp N ξ (k*b) = 0} : Measure Ξ) =
      ProbabilityTheory.cond ν {ξ | disp N ξ (k*b) = 0} := by
    change (if ν {ξ | disp N ξ (k*b) = 0} = 0 then ν else
      ProbabilityTheory.cond ν {ξ | disp N ξ (k*b) = 0}) = _
    exact ite_eq_right h
  rw [law, ProbabilityMeasure.toMeasure_map,
    integral_map (meas_clamped_path hN _ _).aemeasurable hg.aestronglyMeasurable, he]
  rw [ProbabilityTheory.cond, integral_smul_measure, ← integral_indicator hs, ENNReal.toReal_inv]
  simp only [Set.indicator, Set.mem_ofPred_eq, measureReal_def]

lemma law_integral (hk : 0 < k) (hb : 0 < b) (hN : ∀ i t, Measurable (N i t))
    (h0 : ∀ i ξ, N i 0 ξ = 0) (hlaw : JointLaw ν N)
    {g : Paths d → ℝ} (hg : Measurable g) :
    (∫ p, g p ∂(law ν N b k : Measure (Paths d))) =
      (∫ ξ, if disp N ξ (k*b) = 0 then g (clamped k (path N b ξ)) else 0 ∂ν) /
        ν.real {ξ | disp N ξ (k*b) = 0} := by
  rw [law_integral_smul hk hb hN h0 hlaw hg, smul_eq_mul, div_eq_inv_mul]

end Conditioning

section LimitLaw

variable {W : Type} [MeasurableSpace W] {κ : Measure W} [IsProbabilityMeasure κ]
  {B : W → Paths d}

def limitLaw (κ : Measure W) [IsProbabilityMeasure κ] (B : W → Paths d) (k : ℕ) :
    ProbabilityMeasure (Paths d) :=
  ProbabilityMeasure.map (⟨κ, inferInstance⟩ : ProbabilityMeasure W) fun w => clamped k (B w)

lemma limitLaw_integral (hB : ∀ q, Measurable (fun w => B w q))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {g : Paths d → E} (hg : Measurable g) :
    (∫ p, g p ∂(limitLaw κ B k : Measure (Paths d))) =
      ∫ w, g (clamped k (B w)) ∂κ := by
  have hm : Measurable (fun w => clamped k (B w)) :=
    Measurable.of_eval fun q => hB (clip k q)
  exact integral_map hm.aemeasurable hg.aestronglyMeasurable

end LimitLaw


abbrev Flat (n d : ℕ) := EuclideanSpace ℝ (Fin n × Fin d)

def project (t : Fin n → ℚ) (p : Paths d) : Flat n d :=
  WithLp.toLp 2 fun a => p (t a.1) a.2

lemma continuous_project (t : Fin n → ℚ) : Continuous (project (d:=d) t) := by
  unfold project
  fun_prop

lemma meas_test (t : Fin n → ℚ) (u : Fin n → Fin d → ℝ) : Measurable (test t u) := by
  unfold test
  fun_prop

lemma char_project (μ : ProbabilityMeasure (Paths d)) (t : Fin n → ℚ) (u : Flat n d) :
    charFun (μ.map (project t) : Measure (Flat n d)) u =
      ∫ p, test t (fun j i => u (j,i)) p ∂(μ : Measure (Paths d)) := by
  rw [charFun_apply, ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_project _).measurable.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  change Complex.exp ((inner ℝ (project t p) u:ℂ) * Complex.I) = _
  rw [test, mul_comm Complex.I, PiLp.inner_apply, Fintype.sum_prod_type]
  simp [project, mul_comm]

lemma char_law {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {N : Dir d → ℝ → Ξ → ℕ} {b : ℝ} (hk : 0 < k) (hb : 0 < b)
    (hN : ∀ i t, Measurable (N i t)) (h0 : ∀ i ξ, N i 0 ξ = 0) (hlaw : JointLaw ν N)
    (t : Fin n → ℚ) (u : Flat n d) :
    charFun ((law ν N b k).map (project t) : Measure (Flat n d)) u =
      returned ν N b k (clip k ∘ t) (fun j i => u (j,i)) /
        (ν.real {ξ | disp N ξ (k*b) = 0}:ℂ) := by
  rw [char_project, law_integral_smul hk hb hN h0 hlaw (meas_test _ _),
    Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  rfl

lemma char_limitLaw {W : Type} [MeasurableSpace W] {κ : Measure W} [IsProbabilityMeasure κ]
    {B : W → Paths d} (hB : ∀ q, Measurable (fun w => B w q))
    (hchar : ∀ (m : ℕ) (t : Fin m → ℚ) (u : Fin m → Fin d → ℝ),
      (∀ j, 0 ≤ t j ∧ t j ≤ k) →
      (∫ w, test t u (B w) ∂κ) = (gaussian k t u:ℂ))
    (t : Fin n → ℚ) (u : Flat n d) :
    charFun ((limitLaw κ B k).map (project t) : Measure (Flat n d)) u =
      (gaussian k (clip k ∘ t) (fun j i => u (j,i)):ℂ) := by
  rw [char_project, limitLaw_integral hB (meas_test _ _)]
  exact hchar _ (clip k ∘ t) (fun j i => u (j,i)) (fun j => clip_bounds _ _)


/-- The union of all open boxes in G supported on a given finite set. -/
def cylinder (s : Finset ℚ) (G : Set (Paths d)) : Set (Paths d) :=
  {p | ∃ U : ℚ → Set (Fin d → ℝ), (∀ q ∈ s, IsOpen (U q)) ∧
    (s : Set ℚ).pi U ⊆ G ∧ p ∈ (s : Set ℚ).pi U}

lemma cylinder_subset (s : Finset ℚ) (G : Set (Paths d)) : cylinder s G ⊆ G := by
  rintro p ⟨_, _, h, hp⟩
  exact h hp

lemma cylinder_mono (G : Set (Paths d)) {s t : Finset ℚ} (hst : s ⊆ t) :
    cylinder s G ⊆ cylinder t G := by
  rintro p ⟨U, ho, hu, hp⟩
  refine ⟨fun q => if q ∈ s then U q else Set.univ, fun q _ => ?_, ?_, ?_⟩
  · dsimp only
    split
    next h => exact ho _ h
    exact isOpen_univ
  · intro x hx
    apply hu
    intro q hq
    simpa [show q ∈ s from hq] using hx q (hst hq)
  intro q _
  dsimp only
  split
  next h => exact hp q h
  exact Set.mem_univ _

lemma cylinder_union {G : Set (Paths d)} (hG : IsOpen G) :
    (⋃ s : Finset ℚ, cylinder s G) = G := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun s => cylinder_subset s G) ?_
  intro p hp
  obtain ⟨s, U, hU, hs⟩ := isOpen_pi_iff.mp hG p hp
  exact Set.mem_iUnion.mpr ⟨s, U, fun q hq => (hU q hq).1, hs, fun q hq => (hU q hq).2⟩

def enum (s : Finset ℚ) (j : Fin s.card) : ℚ := (s.equivFin.symm j).val

def projected (s : Finset ℚ) (G : Set (Paths d)) : Set (Flat s.card d) :=
  {y | ∃ U : ℚ → Set (Fin d → ℝ), (∀ q ∈ s, IsOpen (U q)) ∧
    (s : Set ℚ).pi U ⊆ G ∧ ∀ j, (fun i => y (j,i)) ∈ U (enum s j)}

lemma projected_open (s : Finset ℚ) (G : Set (Paths d)) : IsOpen (projected s G) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨U, ho, hu, hy⟩
  let A := fun j : Fin s.card => {z : Flat s.card d | (fun i => z (j,i)) ∈ U (enum s j)}
  have hA (j) : IsOpen (A j) := by
    have h : Continuous (fun z : Flat s.card d => (fun i => z (j,i))) := by fun_prop
    exact (ho (enum s j) (s.equivFin.symm j).property).preimage h
  have h' : y ∈ ⋂ j, A j := Set.mem_iInter.mpr hy
  refine Filter.mem_of_superset ((isOpen_iInter_of_finite hA).mem_nhds h') ?_
  exact fun _ hz => ⟨U, ho, hu, Set.mem_iInter.mp hz⟩

lemma cylinder_preimage (s : Finset ℚ) (G : Set (Paths d)) :
    project (enum s) ⁻¹' projected s G = cylinder s G := by
  ext p
  constructor
  · rintro ⟨U, ho, hu, hp⟩
    refine ⟨U, ho, hu, fun q hq => ?_⟩
    have h := hp (s.equivFin ⟨q,hq⟩)
    simpa [project, enum] using h
  rintro ⟨U, ho, hu, hp⟩
  exact ⟨U, ho, hu, fun j => hp _ (s.equivFin.symm j).property⟩

lemma weak_of_projections {μ : ℕ → ProbabilityMeasure (Paths d)}
    {μ₀ : ProbabilityMeasure (Paths d)}
    (h : ∀ (n : ℕ) (t : Fin n → ℚ),
      Tendsto (fun i => (μ i).map (project t)) atTop (𝓝 (μ₀.map (project t)))) :
    Tendsto μ atTop (𝓝 μ₀) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  have hd : Directed (· ⊆ ·) (fun s => cylinder s G) :=
    fun s t => ⟨s ∪ t, cylinder_mono G Finset.subset_union_left,
      cylinder_mono G Finset.subset_union_right⟩
  have hu : (μ₀ : Measure (Paths d)) G = ⨆ s, (μ₀ : Measure (Paths d)) (cylinder s G) := by
    exact (congrArg (μ₀ : Measure (Paths d)) (cylinder_union hG).symm).trans hd.measure_iUnion
  rw [hu]
  refine iSup_le fun s => ?_
  have hc := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (h _ (enum s)) (projected_open s G)
  have he (ρ : ProbabilityMeasure (Paths d)) :
      (ρ.map (project (enum s)) : Measure (Flat s.card d)) (projected s G) =
        (ρ : Measure (Paths d)) (cylinder s G) := by
    rw [ProbabilityMeasure.map_apply' _ (continuous_project _).measurable.aemeasurable
      (projected_open s G).measurableSet, cylinder_preimage]
  simp_rw [he] at hc
  exact hc.trans (liminf_le_liminf (Eventually.of_forall fun _ => measure_mono (cylinder_subset s G)))


/-- The bridge path laws converge even when the underlying probability
spaces and Poisson processes vary with the scale. -/
theorem law_limit {W : Type} [MeasurableSpace W] {κ : Measure W} [IsProbabilityMeasure κ]
    {B : W → Paths d} (hk : 0 < k) (hB : ∀ q, Measurable (fun w => B w q))
    (hchar : ∀ (m : ℕ) (t : Fin m → ℚ) (u : Fin m → Fin d → ℝ),
      (∀ j, 0 ≤ t j ∧ t j ≤ k) →
      (∫ w, test t u (B w) ∂κ) = (gaussian k t u:ℂ))
    {b : ℕ → ℝ} (hb : Tendsto b atTop atTop)
    {Ξ : ℕ → Type} [∀ i, MeasurableSpace (Ξ i)]
    (ν : ∀ i, Measure (Ξ i)) [∀ i, IsProbabilityMeasure (ν i)]
    (N : ∀ i, Dir d → ℝ → Ξ i → ℕ)
    (hN : ∀ i j t, Measurable (N i j t))
    (h0 : ∀ i j ξ, N i j 0 ξ = 0)
    (hmono : ∀ i j ξ, Monotone (fun s => N i j s ξ))
    (hlaw : ∀ i, JointLaw (ν i) (N i)) :
    Tendsto (fun i => law (ν i) (N i) (b i) k) atTop (𝓝 (limitLaw κ B k)) := by
  refine weak_of_projections fun m t => ProbabilityMeasure.tendsto_of_tendsto_charFun fun u => ?_
  rw [char_limitLaw hB hchar]
  obtain ⟨A, hA, he⟩ := conditional_marked hk (t:=clip k ∘ t)
    (fun j => clip_bounds _ _) (fun j i => u (j,i))
  refine (hA.comp hb).congr' ?_
  filter_upwards [hb.eventually (eventually_gt_atTop (0:ℝ))] with i hi
  rw [char_law hk hi (hN i) (h0 i) (hlaw i)]
  exact (he _ hi _ _ _ (hN i) (h0 i) (hmono i) (hlaw i)).symm

end
end TothHeatBridge

namespace HeatSpace
open MeasureTheory Filter Set
open scoped Classical Topology

noncomputable section

abbrev X (d : ℕ) := Fin d → ℤ
abbrev Y (d : ℕ) := Fin d → ℝ

variable {d : ℕ} {b : ℝ} {D : Set (Y d)} {g : Y d → ℝ}

def cell (b : ℝ) (x : Y d) : X d := fun i => ⌊Real.sqrt b * x i⌋
def shrink (b : ℝ) (z : X d) : Y d := fun i => (z i : ℝ) / Real.sqrt b
def round (b : ℝ) (x : Y d) := shrink b (cell b x)

/-- Measurability factors through the countable set of grid indices. -/
theorem measurable_cell (b : ℝ) : Measurable (cell (d := d) b) :=
  Measurable.of_eval fun i =>
    (measurable_const.mul (measurable_pi_apply i)).floor

theorem measurable_round (b : ℝ) : Measurable (round (d := d) b) :=
  (measurable_of_countable (shrink b)).comp (measurable_cell b)

theorem measurable_comp_round (b : ℝ) (g : Y d → ℝ) :
    Measurable (fun x => g (round b x)) :=
  (measurable_of_countable (fun z => g (shrink b z))).comp (measurable_cell b)

theorem measurable_sample (b : ℝ) (D : Set (Y d)) (g : Y d → ℝ) :
    Measurable (fun x => if round b x ∈ D then g (round b x) else 0) :=
  measurable_comp_round b (fun x => if x ∈ D then g x else 0)

private theorem sqrt_pos (hb : 1 ≤ b) : 0 < Real.sqrt b :=
  zero_lt_one.trans_le (Real.one_le_sqrt.mpr hb)

/-- The cell containing x is closed at the lower corner and open at the
upper endpoint of each coordinate. This convention also handles negative x. -/
theorem cell_iff (hb : 1 ≤ b) (x : Y d) (z : X d) :
    cell b x = z ↔ ∀ i, (z i : ℝ)/Real.sqrt b ≤ x i ∧
      x i < ((z i : ℝ)+1)/Real.sqrt b := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [cell, Int.floor_eq_iff, div_le_iff₀ (sqrt_pos hb), lt_div_iff₀ (sqrt_pos hb),
    mul_comm (Real.sqrt b)]

theorem dist_round (hb : 1 ≤ b) (x : Y d) :
    dist (round b x) x ≤ (Real.sqrt b)⁻¹ := by
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (sqrt_pos hb).le)).mpr fun i => ?_
  obtain ⟨lo,hi⟩ := (cell_iff hb x (cell b x)).mp rfl i
  rw [add_div, one_div] at hi
  rw [Pi.sub_apply, Real.norm_eq_abs, round, shrink, abs_of_nonpos (sub_nonpos.mpr lo)]
  linarith only [hi]

theorem tendsto_round (x : Y d) : Tendsto (fun b => round b x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop) (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb using dist_round hb x

/-- A single expanded box controls every mesh above scale one. The estimate
is independent of the observable and uses no regularity of D. -/
theorem envelope (hD : ∃ M : ℝ, ∀ x ∈ D, ∀ i, |x i| ≤ M) :
    ∃ B : Y d → ℝ, Integrable B ∧ ∀ b : ℝ, 1 ≤ b → ∀ g : Y d → ℝ,
      (∀ x, |g x| ≤ 1) → ∀ x, ‖if round b x ∈ D then g (round b x) else 0‖ ≤ B x := by
  obtain ⟨M,hM⟩ := hD
  let s := Metric.closedBall (0 : Y d) (1 + |M|)
  have hs : IsCompact s := isCompact_closedBall _ _
  have hi : IntegrableOn (fun _ : Y d => (1:ℝ)) s := integrableOn_const hs.measure_ne_top
  refine ⟨s.indicator (fun _ => (1:ℝ)), hi.integrable_indicator hs.measurableSet, ?_⟩
  intro b hb g hg x
  by_cases h : round b x ∈ D
  · have h₁ : ‖round b x‖ ≤ |M| := by
      apply (pi_norm_le_iff_of_nonneg (abs_nonneg M)).mpr
      intro i
      rw [Real.norm_eq_abs]
      exact (hM _ h i).trans (le_abs_self M)
    have h₂ : dist x (round b x) ≤ 1 := by
      rw [dist_comm]
      exact (dist_round hb x).trans (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hb))
    have hx : x ∈ s := by
      apply Metric.mem_closedBall.mpr
      refine (dist_triangle x (round b x) 0).trans (add_le_add h₂ ?_)
      rwa [dist_zero_right]
    rw [ite_eq_left h, indicator_of_mem hx, Real.norm_eq_abs]
    exact hg _
  · rw [ite_eq_right h, norm_zero]
    exact indicator_nonneg (fun _ _ => zero_le_one) _

theorem integrable_sample (hb : 1 ≤ b) (hD : ∃ M : ℝ, ∀ x ∈ D, ∀ i, |x i| ≤ M)
    (hg : ∀ x, |g x| ≤ 1) :
    Integrable (fun x => if round b x ∈ D then g (round b x) else 0) := by
  obtain ⟨B,hi,le⟩ := envelope hD
  exact hi.mono' (measurable_sample _ _ _).aestronglyMeasurable (.of_forall (le b hb g hg))

def box (b : ℝ) (z : X d) := {x : Y d | cell b x = z}

theorem measurable_box (b : ℝ) (z : X d) : MeasurableSet (box b z) :=
  measurable_cell b (measurableSet_singleton z)

theorem box_volume (hb : 1 ≤ b) (z : X d) :
    volume.real (box b z) = (Real.sqrt b)^(-(d:ℝ)) := by
  let lo : Y d := shrink b z
  let hi : Y d := fun i => ((z i : ℝ)+1)/Real.sqrt b
  have he : box b z = Set.pi univ (fun i => Ico (lo i) (hi i)) := by
    ext x
    change cell b x = z ↔ _
    simp only [cell_iff hb, Set.mem_pi, mem_univ, forall_true_left, mem_Ico, lo, hi, shrink]
  have hd (i : Fin d) : hi i - lo i = (Real.sqrt b)⁻¹ := by
    dsimp only [hi,lo,shrink]
    rw [add_div, one_div, add_sub_cancel_left]
  have hle : lo ≤ hi := fun i =>
    sub_nonneg.mp ((inv_nonneg.mpr (sqrt_pos hb).le).trans_eq (hd i).symm)
  rw [Measure.real, he, Real.volume_pi_Ico_toReal hle, Real.rpow_neg (sqrt_pos hb).le,
    Real.rpow_natCast]
  simp only [hd, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]

private theorem box_partition (b : ℝ) : (⋃ z : X d, box b z) = univ :=
  eq_univ_of_forall fun x => mem_iUnion.mpr ⟨cell b x,rfl⟩

private theorem box_disjoint (b : ℝ) :
    Pairwise (fun z w : X d => Disjoint (box b z) (box b w)) := by
  intro z w h
  exact disjoint_left.mpr fun _ hz hw => h (Eq.trans (Eq.symm hz) hw)

/-- Exact counting identity, including absolute summability, for every
integrable observable that is constant on mesh boxes. -/
theorem hasSum_round (hb : 1 ≤ b) (f : Y d → ℝ)
    (hf : Integrable (fun x => f (round b x))) :
    HasSum (fun z : X d => (Real.sqrt b)^(-(d:ℝ)) * f (shrink b z))
      (∫ x, f (round b x)) := by
  have part := hasSum_integral_iUnion (measurable_box (d := d) b) (box_disjoint b)
    hf.integrableOn
  have h (z : X d) : (∫ x in box b z, f (round b x)) =
      (Real.sqrt b)^(-(d:ℝ)) * f (shrink b z) := by
    calc
      _ = ∫ _ in box b z, f (shrink b z) := by
        refine setIntegral_congr_fun (measurable_box b z) ?_
        intro x hx
        exact congrArg (fun w => f (shrink b w)) (show cell b x = z from hx)
      _ = _ := by rw [setIntegral_const,box_volume hb,smul_eq_mul]
  simp_rw [h,box_partition,setIntegral_univ] at part
  exact part

theorem integral_round (hb : 1 ≤ b) (f : Y d → ℝ) (hf : Integrable (fun x => f (round b x))) :
    (∫ x, f (round b x)) = (Real.sqrt b)^(-(d:ℝ)) * ∑' z : X d, f (shrink b z) := by
  rw [← tsum_mul_left]
  exact (hasSum_round hb f hf).tsum_eq.symm

theorem integral_sample (hb : 1 ≤ b) (hD : ∃ M : ℝ, ∀ x ∈ D, ∀ i, |x i| ≤ M)
    (hg : ∀ x, |g x| ≤ 1) :
    (∫ x, if round b x ∈ D then g (round b x) else 0) =
      (Real.sqrt b)^(-(d:ℝ)) * ∑' z : X d, if shrink b z ∈ D then g (shrink b z) else 0 :=
  integral_round hb (fun x => if x ∈ D then g x else 0) (integrable_sample hb hD hg)

theorem summable_sample (hb : 1 ≤ b) (hD : ∃ M : ℝ, ∀ x ∈ D, ∀ i, |x i| ≤ M)
    (hg : ∀ x, |g x| ≤ 1) :
    Summable (fun z : X d => if shrink b z ∈ D then g (shrink b z) else 0) := by
  have hn := (Real.rpow_pos_of_pos (sqrt_pos hb) (-(d:ℝ))).ne'
  exact (summable_mul_left_iff hn).mp
    (hasSum_round hb (fun x => if x ∈ D then g x else 0) (integrable_sample hb hD hg)).summable

end
end HeatSpace


namespace HeatSpace
open MeasureTheory Filter Set
open scoped Classical Topology

variable {d : ℕ} {D : Set (Y d)} {b : ℕ → ℝ} {g : ℕ → Y d → ℝ} {G : Y d → ℝ}

/-- The expanded box supplies a common bound for all the normalized sums,
independent of both the mesh and the observable. -/
theorem integral_sample_bound (hD : ∃ M : ℝ, ∀ x ∈ D, ∀ i, |x i| ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 1 ≤ b → ∀ g : Y d → ℝ, (∀ x, |g x| ≤ 1) →
      |(Real.sqrt b)^(-(d:ℝ)) *
        ∑' z : X d, if shrink b z ∈ D then g (shrink b z) else 0| ≤ C := by
  obtain ⟨B,hi,le⟩ := envelope hD
  refine ⟨|∫ x, B x|, abs_nonneg _, ?_⟩
  intro b hb g hg
  rw [← integral_sample hb hD hg, ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le hi (.of_forall (le b hb g hg))).trans (le_abs_self _)

/-- Pointwise sampling convergence is needed only off the boundary.
No continuity or measurability hypothesis on the varying observables is needed. -/
theorem integral_sample_limit_of_round (hm : MeasurableSet D)
    (hD : ∃ M : ℝ, ∀ x ∈ D, ∀ i, |x i| ≤ M) (hf : volume (frontier D) = 0)
    (hb : Tendsto b atTop atTop) (hg : ∀ n x, |g n x| ≤ 1)
    (hG : ∀ᵐ x ∂volume, Tendsto (fun n => g n (round (b n) x)) atTop (𝓝 (G x))) :
    Tendsto (fun n => (Real.sqrt (b n))^(-(d:ℝ)) *
      ∑' z : X d, if shrink (b n) z ∈ D then g n (shrink (b n) z) else 0)
      atTop (𝓝 (∫ x in D, G x)) := by
  obtain ⟨B,hi,le⟩ := envelope hD
  let F := fun n x => if round (b n) x ∈ D then g n (round (b n) x) else 0
  have hb' : ∀ᶠ n in atTop, 1 ≤ b n := hb.eventually (eventually_ge_atTop _)
  have point : ∀ᵐ x ∂volume, Tendsto (fun n => F n x) atTop (𝓝 (D.indicator G x)) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hf,hG] with x hx h
    have hr : Tendsto (fun n => round (b n) x) atTop (𝓝 x) := (tendsto_round x).comp hb
    by_cases hd : x ∈ D
    · have hin : x ∈ interior D := by
        by_contra no
        exact hx ⟨subset_closure hd,no⟩
      rw [indicator_of_mem hd]
      refine h.congr' ?_
      filter_upwards [hr.eventually (mem_interior_iff_mem_nhds.mp hin)] with n hn
      exact (ite_eq_left hn).symm
    · have hout : x ∈ (closure D)ᶜ := fun hc => hx ⟨hc,fun hi => hd (interior_subset hi)⟩
      rw [indicator_of_notMem hd]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hr.eventually (isClosed_closure.isOpen_compl.mem_nhds hout)] with n hn
      have hn' : round (b n) x ∉ D := fun h => hn (subset_closure h)
      exact (ite_eq_right hn').symm
  have bound : ∀ᶠ n in atTop, ∀ᵐ x ∂volume, ‖F n x‖ ≤ B x :=
    hb'.mono fun n hn => .of_forall (le _ hn _ (hg n))
  have h := tendsto_integral_filter_of_dominated_convergence (F := F) (f := D.indicator G) B
    (.of_forall fun n => (measurable_sample (b n) D (g n)).aestronglyMeasurable) bound hi point
  rw [integral_indicator hm] at h
  exact h.congr' (hb'.mono fun n hn => integral_sample hn hD (hg n))

/-- A moving-point limit passes to the normalized lattice sums over a
bounded measurable window with null boundary. -/
theorem integral_sample_limit (hm : MeasurableSet D)
    (hD : ∃ M : ℝ, ∀ x ∈ D, ∀ i, |x i| ≤ M) (hf : volume (frontier D) = 0)
    (hb : Tendsto b atTop atTop) (hg : ∀ n x, |g n x| ≤ 1)
    (hG : ∀ᵐ x ∂volume, ∀ xn : ℕ → Y d, Tendsto xn atTop (𝓝 x) →
      Tendsto (fun n => g n (xn n)) atTop (𝓝 (G x))) :
    Tendsto (fun n => (Real.sqrt (b n))^(-(d:ℝ)) *
      ∑' z : X d, if shrink (b n) z ∈ D then g n (shrink (b n) z) else 0)
      atTop (𝓝 (∫ x in D, G x)) :=
  integral_sample_limit_of_round hm hD hf hb hg
    (hG.mono fun x hx => hx (fun n => round (b n) x) ((tendsto_round x).comp hb))

end HeatSpace

noncomputable section

open MeasureTheory Filter Topology
open scoped Classical

namespace HeatObs

abbrev Y (d : ℕ) := Fin d → ℝ
abbrev Path (d : ℕ) := ℚ → Y d

variable {d : ℕ}

def ty (x : Y d) (p : Path d) : Path d := fun q ↦ x + p q

def clamped (k : ℕ) (p : Path d) : Path d := fun q ↦ p (min (k : ℚ) (max 0 q))

private def turn (k j : ℕ) (q : ℚ) : ℚ :=
  let v := min (k : ℚ) (max 0 q) + j
  v - (⌊v / (k : ℚ)⌋₊ : ℚ) * k

private def visits (D : Set (Y d)) (k : ℕ) (p : Path d) : ℕ :=
  ((Finset.range k).filter fun i : ℕ ↦ p (i : ℚ) ∈ D).card

private def total (F : ℕ → Path d → ℝ) (k : ℕ) (p : Path d) : ℝ :=
  ∑ j ∈ Finset.range k, F k (fun q ↦ p (turn k j q))

def obs (D : Set (Y d)) (F : ℕ → Path d → ℝ) (k : ℕ) (p : Path d) : ℝ :=
  total F k p / ((k : ℝ) * visits D k p)

theorem abs_obs_le_one (D : Set (Y d)) (F : ℕ → Path d → ℝ) (k : ℕ)
    (hf : ∀ p, |F k p| ≤ 1) (p : Path d) : |obs D F k p| ≤ 1 := by
  have h : |total F k p| ≤ (k : ℝ) := by
    unfold total
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.range k)
      (fun j _ ↦ hf (fun q ↦ p (turn k j q)))
  unfold obs
  by_cases hk : k = 0
  · simp [hk]
  by_cases hv : visits D k p = 0
  · simp [hv]
  have hkr : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hvr : (1 : ℝ) ≤ visits D k p := by exact_mod_cast Nat.pos_of_ne_zero hv
  have hp : 0 < (k : ℝ) * visits D k p := mul_pos hkr (zero_lt_one.trans_le hvr)
  rw [abs_div, abs_of_pos hp, div_le_one hp]
  exact h.trans (le_mul_of_one_le_right hkr.le hvr)

private theorem turn_range (k : ℕ) (hk : 0 < k) (j : ℕ) (q : ℚ) :
    0 ≤ turn k j q ∧ turn k j q ≤ (k : ℚ) := by
  let v := min (k : ℚ) (max 0 q) + j
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  have hv : 0 ≤ v := add_nonneg (le_min hk'.le (le_max_left _ _)) (Nat.cast_nonneg _)
  have hlo := (le_div_iff₀ hk').mp (Nat.floor_le (div_nonneg hv hk'.le))
  have hhi := (div_lt_iff₀ hk').mp (Nat.lt_floor_add_one (v / k))
  refine ⟨sub_nonneg.mpr hlo, ?_⟩
  change v - (⌊v / (k : ℚ)⌋₊ : ℚ) * k ≤ k
  linarith only [hhi]

theorem obs_ty_clamped (D : Set (Y d)) (F : ℕ → Path d → ℝ) (k : ℕ)
    (hk : 0 < k) (x : Y d) (p : Path d) :
    obs D F k (ty x (clamped k p)) = obs D F k (ty x p) := by
  have he (q : ℚ) (hq : 0 ≤ q ∧ q ≤ k) : ty x (clamped k p) q = ty x p q := by
    simp only [ty, clamped, max_eq_right hq.1, min_eq_right hq.2]
  have hv : visits D k (ty x (clamped k p)) = visits D k (ty x p) := by
    unfold visits
    refine congrArg Finset.card (Finset.filter_congr fun i hi ↦ ?_)
    rw [he i ⟨Nat.cast_nonneg _, by exact_mod_cast (Finset.mem_range.mp hi).le⟩]
  unfold obs total
  rw [hv]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (F k) ?_
  exact funext fun q ↦ he _ (turn_range k hk j q)

private theorem visits_eq (D : Set (Y d)) (k : ℕ) :
    visits D k = fun p ↦ ∑ i ∈ Finset.range k, D.indicator (fun _ ↦ (1 : ℕ)) (p i) := by
  funext p
  simp [visits, Set.indicator]

private theorem continuous_total (F : ℕ → Path d → ℝ) (k : ℕ) (hc : Continuous (F k)) :
    Continuous (total F k) := by
  unfold total
  exact continuous_finsetSum _ fun j _ ↦ hc.comp (continuous_pi fun q ↦ continuous_apply (turn k j q))

theorem continuous_ty : Continuous (fun z : Y d × Path d ↦ ty z.1 z.2) :=
  continuous_pi fun q ↦ continuous_fst.add ((continuous_apply q).comp continuous_snd)

theorem measurable_obs (D : Set (Y d)) (F : ℕ → Path d → ℝ) (k : ℕ)
    (hD : MeasurableSet D) (hc : Continuous (F k)) : Measurable (obs D F k) := by
  have hm : Measurable (visits D k) := by
    rw [visits_eq]
    exact Finset.measurable_fun_sum _ fun i _ ↦
      (measurable_const.indicator hD).comp (measurable_pi_apply (i : ℚ))
  have hd : Measurable (fun m : ℕ ↦ (k : ℝ) * m) := measurable_of_countable _
  exact (continuous_total F k hc).measurable.div (hd.comp hm)

theorem measurable_obs_ty (D : Set (Y d)) (F : ℕ → Path d → ℝ) (k : ℕ)
    (hD : MeasurableSet D) (hc : Continuous (F k)) :
    Measurable (fun z : Y d × Path d ↦ obs D F k (ty z.1 z.2)) :=
  (measurable_obs D F k hD hc).comp continuous_ty.measurable

/-- The number of visits is continuous as a natural number away from the seams.
Taking its reciprocal through the discrete topology also covers zero visits. -/
private theorem continuousAt_obs (D : Set (Y d)) (F : ℕ → Path d → ℝ) (k : ℕ)
    (hc : Continuous (F k)) (p : Path d) (hp : ∀ i : ℕ, p i ∉ frontier D) :
    ContinuousAt (obs D F k) p := by
  have hv : ContinuousAt (visits D k) p := by
    rw [visits_eq]
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    have hi : ContinuousAt (D.indicator (fun _ ↦ (1 : ℕ))) (p i) :=
      continuousOn_const.continuousAt_indicator (hp i)
    exact hi.comp (f := fun r : Path d ↦ r (i : ℚ)) (x := p) (continuous_apply _).continuousAt
  have hd : Continuous (fun m : ℕ ↦ ((k : ℝ) * m)⁻¹) := continuous_of_discreteTopology
  unfold obs
  simp only [div_eq_mul_inv]
  exact (continuous_total F k hc).continuousAt.mul (hd.continuousAt.comp hv)

/-- A version of the continuous mapping theorem for bounded tests. Under the
limit measure the preimage of each open set agrees with its interior. -/
private theorem weak_integral {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] [HasOuterApproxClosed A]
    {μ : ProbabilityMeasure A} {μn : ℕ → ProbabilityMeasure A}
    (hμ : Tendsto μn atTop (𝓝 μ)) (f : A → ℝ) (hf : Measurable f)
    (hb : ∀ a, |f a| ≤ 1) (ha : ∀ᵐ a ∂(μ : Measure A), ContinuousAt f a) :
    Tendsto (fun n ↦ ∫ a, f a ∂(μn n : Measure A)) atTop (𝓝 (∫ a, f a ∂(μ : Measure A))) := by
  have hm : Tendsto (fun n ↦ (μn n).map f) atTop (𝓝 (μ.map f)) := by
    apply tendsto_of_forall_isOpen_le_liminf_nat'
    intro G hG
    have hin : (μ : Measure A) (f ⁻¹' G) ≤ (μ : Measure A) (interior (f ⁻¹' G)) := by
      refine measure_mono_ae (ha.mono fun x hx h ↦ ?_)
      exact mem_interior_iff_mem_nhds.mpr (hx (hG.mem_nhds h))
    rw [ProbabilityMeasure.map_apply' _ hf.aemeasurable hG.measurableSet]
    refine hin.trans ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ
      isOpen_interior).trans ?_)
    refine liminf_le_liminf (.of_forall fun n ↦ ?_)
    rw [ProbabilityMeasure.map_apply' _ hf.aemeasurable hG.measurableSet]
    exact measure_mono interior_subset
  let test : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : ℝ ↦ min 1 (max (-1) t)) (by fun_prop) 1 (by
      intro t
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩)
  have he (ν : ProbabilityMeasure A) :
      (∫ t, test t ∂(ν.map f : Measure ℝ)) = ∫ a, f a ∂(ν : Measure A) := by
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map_of_stronglyMeasurable hf test.continuous.stronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun a ↦ ?_)
    change min 1 (max (-1) (f a)) = f a
    rw [max_eq_right (abs_le.mp (hb a)).1, min_eq_right (abs_le.mp (hb a)).2]
  simpa only [he] using ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm test

private theorem ae_avoids (D : Set (Y d)) (hbd : volume (frontier D) = 0)
    (P : ProbabilityMeasure (Path d)) :
    ∀ᵐ x : Y d ∂volume, ∀ᵐ p ∂(P : Measure (Path d)), ∀ i : ℕ, x + p i ∉ frontier D := by
  have hi (i : ℕ) : ∀ᵐ x : Y d ∂volume, ∀ᵐ p ∂(P : Measure (Path d)),
      x + p i ∉ frontier D := by
    have hm : Measurable (fun z : Y d × Path d ↦ z.1 + z.2 (i : ℚ)) := by fun_prop
    have hs : MeasurableSet {z : Y d × Path d | z.1 + z.2 (i : ℚ) ∉ frontier D} :=
      hm isClosed_frontier.measurableSet.compl
    refine (Measure.ae_ae_comm (p := fun x (p : Path d) ↦ x + p i ∉ frontier D) hs).mpr
      (ae_of_all _ fun p ↦ ?_)
    rw [ae_iff]
    simp only [not_not]
    exact (measure_preimage_add_right volume (p i) (frontier D)).trans hbd
  filter_upwards [ae_all_iff.mpr hi] with x hx
  exact ae_all_iff.mpr hx

private theorem prod_at (x : Y d) (P : ProbabilityMeasure (Path d)) :
    ((diracProba x).prod P : Measure (Y d × Path d)) = (P : Measure (Path d)).map (Prod.mk x) :=
  Measure.dirac_prod x

/-- Almost every spatial translation avoids all the visit boundaries under the
limiting path law. Pairing that translation with the path allows arbitrary
converging sequences of spatial starting points. -/
theorem ae_tendsto_obs (D : Set (Y d)) (F : ℕ → Path d → ℝ) (k : ℕ)
    (_hk : 0 < k) (hD : MeasurableSet D) (hbd : volume (frontier D) = 0)
    (hc : Continuous (F k)) (hf : ∀ p, |F k p| ≤ 1)
    (P : ProbabilityMeasure (Path d)) (Pn : ℕ → ProbabilityMeasure (Path d))
    (hP : Tendsto Pn atTop (𝓝 P)) :
    ∀ᵐ x : Y d ∂volume, ∀ xn : ℕ → Y d, Tendsto xn atTop (𝓝 x) →
      Tendsto (fun n ↦ ∫ p, obs D F k (ty (xn n) p) ∂(Pn n : Measure (Path d))) atTop
        (𝓝 (∫ p, obs D F k (ty x p) ∂(P : Measure (Path d)))) := by
  filter_upwards [ae_avoids D hbd P] with x hx
  intro xn hxn
  let f : Y d × Path d → ℝ := fun z ↦ obs D F k (ty z.1 z.2)
  have hm : Measurable f := measurable_obs_ty D F k hD hc
  have hδ : Tendsto (fun n ↦ diracProba (xn n)) atTop (𝓝 (diracProba x)) :=
    continuous_diracProba.continuousAt.tendsto.comp hxn
  have hprod : Tendsto (fun n ↦ (diracProba (xn n)).prod (Pn n)) atTop
      (𝓝 ((diracProba x).prod P)) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hδ.prodMk_nhds hP)
  have ha : ∀ᵐ z ∂((diracProba x).prod P : Measure (Y d × Path d)), ContinuousAt f z := by
    rw [prod_at, ae_map_iff measurable_prodMk_left.aemeasurable (measurableSet_of_continuousAt f)]
    exact hx.mono fun p hp ↦ (continuousAt_obs D F k hc (ty x p) hp).comp
      (f := fun z : Y d × Path d ↦ ty z.1 z.2) (x := (x,p)) continuous_ty.continuousAt
  have he (y : Y d) (ν : ProbabilityMeasure (Path d)) :
      (∫ z, f z ∂((diracProba y).prod ν : Measure (Y d × Path d))) =
        ∫ p, obs D F k (ty y p) ∂(ν : Measure (Path d)) := by
    rw [prod_at, integral_map_of_stronglyMeasurable measurable_prodMk_left hm.stronglyMeasurable]
  simpa only [he] using weak_integral hprod f hm (fun z ↦ abs_obs_le_one D F k hf _) ha

end HeatObs

end


namespace WindowMix

open Filter MeasureTheory HeatObs TothHeatBridge
open scoped Classical Real Topology
noncomputable section

variable {d k : ℕ} {D : Set (Y d)} {F : ℕ → Path d → ℝ}

def mean (D : Set (Y d)) (F : ℕ → Path d → ℝ) (k : ℕ)
    (P : ProbabilityMeasure (Path d)) (x : Y d) : ℝ :=
  ∫ p, obs D F k (ty x p) ∂(P : Measure _)

lemma bounded (D : Set (Y d)) (hf : ∀ p, |F k p| ≤ 1)
    (P : ProbabilityMeasure (Path d)) (x : Y d) : |mean D F k P x| ≤ 1 := by
  have h : ∀ᵐ p ∂(P : Measure _), ‖obs D F k (ty x p)‖ ≤ 1 :=
    Eventually.of_forall fun p => by simpa using abs_obs_le_one D F k hf (ty x p)
  simpa [mean] using norm_integral_le_of_norm_le_const h

lemma obs_at (hm : MeasurableSet D) (hf : Continuous (F k)) (x : Y d) :
    Measurable (fun p => obs D F k (ty x p)) := by
  have ht : Continuous (fun p : Path d => ty x p) := by
    exact continuous_pi fun q => continuous_const.add (continuous_apply q)
  have ho := (measurable_obs D F k hm hf).comp ht.measurable
  exact ho

def sample (D : Set (Y d)) (F : ℕ → Path d → ℝ) (k : ℕ)
    (b : ℝ) (P : ProbabilityMeasure (Path d)) : ℝ :=
  (Real.sqrt b)^(-(d:ℝ)) * ∑' z : HeatSpace.X d,
    if HeatSpace.shrink b z ∈ D then mean D F k P (HeatSpace.shrink b z) else 0

lemma sample_limit (hk : 0 < k) (hm : MeasurableSet D)
    (hD : ∃ M : ℝ, ∀ x ∈ D, ∀ i, |x i| ≤ M) (hfr : volume (frontier D) = 0)
    (hc : Continuous (F k)) (hf : ∀ p, |F k p| ≤ 1)
    {b : ℕ → ℝ} (hb : Tendsto b atTop atTop)
    {P : ProbabilityMeasure (Path d)} {Pn : ℕ → ProbabilityMeasure (Path d)}
    (hP : Tendsto Pn atTop (𝓝 P)) :
    Tendsto (fun n => sample D F k (b n) (Pn n))
      atTop (𝓝 (∫ x in D, mean D F k P x)) := by
  exact HeatSpace.integral_sample_limit hm hD hfr hb (fun n => bounded D hf (Pn n))
    (ae_tendsto_obs D F k hk hm hfr hc hf P Pn hP)

variable {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {N : Dir d → ℝ → Ξ → ℕ} {b : ℝ}

def jumpAt (N : Dir d → ℝ → Ξ → ℕ) (z : HeatSpace.X d) (ξ : Ξ)
    (t : ℝ) (i : Fin d) : ℤ := z i + (N (i,true) t ξ:ℤ) - N (i,false) t ξ

omit [MeasurableSpace Ξ] in
lemma translate (N : Dir d → ℝ → Ξ → ℕ) (z : HeatSpace.X d) (ξ : Ξ) (t : ℝ) :
    jumpAt N z ξ t = z + disp N ξ t := by
  ext i
  simp only [jumpAt, Pi.add_apply, disp, add_sub_assoc]

omit [MeasurableSpace Ξ] in
lemma shift_path (N : Dir d → ℝ → Ξ → ℕ) (z : HeatSpace.X d) (ξ : Ξ) (b : ℝ) :
    (fun q : ℚ => HeatSpace.shrink b (jumpAt N z ξ ((q:ℝ)*b))) =
      ty (HeatSpace.shrink b z) (path N b ξ) := by
  ext q i
  simp only [translate, HeatSpace.shrink, Pi.add_apply, ty, path, Int.cast_add, add_div]

def lattice (D : Set (Y d)) (F : ℕ → Path d → ℝ) (k : ℕ) (b : ℝ)
    (ν : Measure Ξ) (N : Dir d → ℝ → Ξ → ℕ) : ℝ :=
  ∑' z : HeatSpace.X d, if HeatSpace.shrink b z ∈ D then ∫ ξ,
    if jumpAt N z ξ (k*b) = z then obs D F k
      (fun q => HeatSpace.shrink b (jumpAt N z ξ ((q:ℝ)*b))) else 0 ∂ν else 0

lemma row_identity (hm : MeasurableSet D) (hc : Continuous (F k))
    (hk : 0 < k) (hb : 0 < b) (hN : ∀ i t, Measurable (N i t))
    (h0 : ∀ i ξ, N i 0 ξ = 0) (hlaw : JointLaw ν N) (z : HeatSpace.X d) :
    (∫ ξ, if jumpAt N z ξ (k*b) = z then obs D F k
      (fun q => HeatSpace.shrink b (jumpAt N z ξ ((q:ℝ)*b))) else 0 ∂ν) =
      ν.real {ξ | disp N ξ (k*b) = 0} * mean D F k (law ν N b k) (HeatSpace.shrink b z) := by
  have hp : ν.real {ξ | disp N ξ (k*b) = 0} ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨return_ne_zero hk hb h0 hlaw, measure_ne_top _ _⟩
  have he (ξ : Ξ) : jumpAt N z ξ (k*b) = z ↔ disp N ξ (k*b) = 0 := by
    rw [translate, add_eq_left]
  rw [mean, law_integral hk hb hN h0 hlaw (obs_at hm hc (HeatSpace.shrink b z)),
    mul_div_cancel₀ _ hp]
  apply integral_congr_ae
  refine Eventually.of_forall fun ξ => ?_
  simp only [he, shift_path]
  exact congrArg (fun y : ℝ => if disp N ξ (k*b) = 0 then y else 0)
    (obs_ty_clamped D F k hk _ _).symm

lemma lattice_eq (hm : MeasurableSet D) (hc : Continuous (F k))
    (hk : 0 < k) (hb : 0 < b) (hN : ∀ i t, Measurable (N i t))
    (h0 : ∀ i ξ, N i 0 ξ = 0) (hmono : ∀ i ξ, Monotone (fun t => N i t ξ))
    (hlaw : JointLaw ν N) :
    lattice D F k b ν N =
      ((Real.sqrt b)^d * TothHeatLine.q (k*b) 0 ^ d) *
        sample D F k b (law ν N b k) := by
  have he := return_prob hk hb hN h0 hmono hlaw
  rw [lattice, sample, Real.rpow_neg (by positivity), Real.rpow_natCast,
    ← mul_assoc, mul_right_comm _ (TothHeatLine.q (k*b) 0 ^ d),
    mul_inv_cancel₀ (by positivity), one_mul, ← he, ← tsum_mul_left]
  refine tsum_congr fun z => ?_
  by_cases hx : HeatSpace.shrink b z ∈ D
  · rw [ite_eq_left hx, ite_eq_left hx, row_identity hm hc hk hb hN h0 hlaw]
  · rw [ite_eq_right hx, ite_eq_right hx, mul_zero]

variable {W : Type} [MeasurableSpace W] {κ : Measure W} [IsProbabilityMeasure κ]
  {B : W → Paths d}

lemma mean_limit (hm : MeasurableSet D) (hc : Continuous (F k)) (hk : 0 < k)
    (hB : ∀ q, Measurable (fun w => B w q)) (x : Y d) :
    mean D F k (limitLaw κ B k) x = ∫ w, obs D F k (ty x (B w)) ∂κ := by
  rw [mean, limitLaw_integral hB (obs_at hm hc x)]
  exact integral_congr_ae (Eventually.of_forall fun w => obs_ty_clamped D F k hk x (B w))

def window (D : Set (Y d)) (F : ℕ → Path d → ℝ) (k : ℕ) (κ : Measure W) (B : W → Paths d) : ℝ :=
  (∫ x in D, ∫ w, obs D F k (ty x (B w)) ∂κ)/(4*π*k)^((d:ℝ)/2)

variable {β : ℕ → ℝ} {Z : ℕ → Type} [∀ i, MeasurableSpace (Z i)]

lemma lattice_limit (hm : MeasurableSet D) (hk : 0 < k)
    (hD : ∃ M : ℝ, ∀ x ∈ D, ∀ i, |x i| ≤ M) (hfr : volume (frontier D) = 0)
    (hc : Continuous (F k)) (hf : ∀ p, |F k p| ≤ 1)
    (hB : ∀ q, Measurable (fun w => B w q))
    (hchar : ∀ (m : ℕ) (t : Fin m → ℚ) (u : Fin m → Y d),
      (∀ j, 0 ≤ t j ∧ t j ≤ k) →
      (∫ w, test t u (B w) ∂κ) = (gaussian k t u:ℂ))
    (hb : Tendsto β atTop atTop)
    (ν : ∀ i, Measure (Z i)) [∀ i, IsProbabilityMeasure (ν i)]
    (N : ∀ i, Dir d → ℝ → Z i → ℕ)
    (hN : ∀ i j t, Measurable (N i j t))
    (h0 : ∀ i j ξ, N i j 0 ξ = 0)
    (hmono : ∀ i j ξ, Monotone (fun s => N i j s ξ))
    (hlaw : ∀ i, JointLaw (ν i) (N i)) :
    Tendsto (fun i => lattice D F k (β i) (ν i) (N i)) atTop (𝓝 (window D F k κ B)) := by
  have hP := law_limit hk hB hchar hb ν N hN h0 hmono hlaw
  have h := ((prob_limit d hk).comp hb).mul (sample_limit hk hm hD hfr hc hf hb hP)
  rw [show window D F k κ B =
      (1 / (4*π*k)^((d:ℝ)/2)) * ∫ x in D, mean D F k (limitLaw κ B k) x by
        simp only [window, mean_limit hm hc hk hB, div_eq_inv_mul, mul_one]]
  refine h.congr' ?_
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with i hi
  exact (lattice_eq hm hc hk hi (hN i) (h0 i) (hmono i) (hlaw i)).symm

theorem window_limit (hd : 3 ≤ d) (hm : MeasurableSet D)
    (hD : ∃ M : ℝ, ∀ x ∈ D, ∀ i, |x i| ≤ M) (hfr : volume (frontier D) = 0)
    (hF : ∀ k, Continuous (F k) ∧ ∀ p, |F k p| ≤ 1)
    (G : ℕ → W → Paths d) (hB : ∀ k q, Measurable (fun w => G k w q))
    (hchar : ∀ (k m : ℕ) (t : Fin m → ℚ) (u : Fin m → Y d), 0 < k →
      (∀ j, 0 ≤ t j ∧ t j ≤ k) →
      (∫ w, test t u (G k w) ∂κ) = (gaussian k t u:ℂ))
    (hb : Tendsto β atTop atTop)
    (ν : ∀ i, Measure (Z i)) [∀ i, IsProbabilityMeasure (ν i)]
    (N : ∀ i, Dir d → ℝ → Z i → ℕ)
    (hN : ∀ i j t, Measurable (N i j t))
    (h0 : ∀ i j ξ, N i j 0 ξ = 0)
    (hmono : ∀ i j ξ, Monotone (fun s => N i j s ξ))
    (hlaw : ∀ i, JointLaw (ν i) (N i)) :
    Tendsto (fun i => ∑' j : ℕ, lattice D F (j+1) (β i) (ν i) (N i)) atTop
      (𝓝 (∑' j : ℕ, window D F (j+1) κ (G (j+1)))) := by
  obtain ⟨C, hC, hsum⟩ := HeatSpace.integral_sample_bound hD
  have hS : Summable (fun j : ℕ => (((j+1:ℕ):ℝ)^(-(d:ℝ)/2)) * C) := by
    apply Summable.mul_right
    apply (summable_nat_add_iff 1 (f := fun k : ℕ => (k:ℝ)^(-(d:ℝ)/2))).mpr
    exact Real.summable_nat_rpow.mpr (by
      have : (3:ℝ) ≤ d := by exact_mod_cast hd
      linarith)
  refine tendsto_tsum_of_dominated_convergence hS (fun j => ?_) ?_
  · exact lattice_limit hm (Nat.succ_pos _) hD hfr (hF _).1 (hF _).2 (hB _)
      (fun m t u => hchar _ m t u (Nat.succ_pos _)) hb ν N hN h0 hmono hlaw
  · filter_upwards [hb.eventually (eventually_ge_atTop 1)] with i hi j
    have hk := Nat.succ_pos j
    have hi' : 0 < β i := lt_of_lt_of_le zero_lt_one hi
    rw [Real.norm_eq_abs, lattice_eq hm (hF _).1 hk hi' (hN i) (h0 i) (hmono i) (hlaw i),
      abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
        (pow_nonneg (TothHeatLine.q_nonneg (by positivity) _) _))]
    exact mul_le_mul (prob_bound d hk hi)
      (hsum _ hi _ (bounded D (hF _).2 _)) (abs_nonneg _) (by positivity)

end
end WindowMix

theorem Conjectures.EdgePublic.TothBrownianWindowIntensity : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → 
let X := Fin d → ℤ
let Y := Fin d → ℝ
∀ D : Set Y, MeasurableSet D → (∃ M : ℝ, ∀ x ∈ D, ∀ i, |x i| ≤ M) →
 MeasureTheory.volume (frontier D) = 0 →
∀ (W : Type) [MeasurableSpace W] (κ : MeasureTheory.Measure W) [MeasureTheory.IsProbabilityMeasure κ]
 (B : ℕ → W → ℚ → Y), (∀ k q, Measurable (fun w => B k w q)) →
(∀ (k n : ℕ) (t : Fin n → ℚ) (u : Fin n → Y), 0 < k →
 (∀ j, 0 ≤ t j ∧ t j ≤ k) →
 (∫ w, Complex.exp (Complex.I*((∑ j, ∑ i, u j i * B k w (t j) i : ℝ):ℂ)) ∂κ) =
 ((Real.exp (-(∑ j, ∑ l, ∑ i, u j i*u l i*
   (min (t j:ℝ) (t l:ℝ)-(t j:ℝ)*(t l:ℝ)/k)))):ℂ)) →
∀ F : ℕ → (ℚ → Y) → ℝ, (∀ k, Continuous (F k) ∧ ∀ p, |F k p| ≤ 1) →
let obs := fun (k : ℕ) (p : ℚ → Y) =>
 let m := ((Finset.range k).filter (fun i : ℕ => p (i:ℚ) ∈ D)).card
 (∑ j ∈ Finset.range k, F k (fun q =>
   let v := min (k:ℚ) (max 0 q)+j
   p (v - (⌊v/(k:ℚ)⌋₊:ℚ)*k)))/((k:ℝ)*m)
let lim := ∑' n : ℕ, let k := n+1;
 (∫ x in D, ∫ w, obs k (fun q => x+B k w q) ∂κ)/(4*Real.pi*k)^((d:ℝ)/2)
∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 1 < b ∧ ∀ β : ℝ, b ≤ β →

let Dir := Fin d × Bool
∀ (Ξ : Type) [MeasurableSpace Ξ] (ν : MeasureTheory.Measure Ξ) [MeasureTheory.IsProbabilityMeasure ν]
 (N : Dir → ℝ → Ξ → ℕ),
(∀ i, Measurable (N i 0)) → (∀ i t, Measurable (N i t)) →
(∀ i ξ, N i 0 ξ = 0) → (∀ i ξ, Monotone (fun t => N i t ξ)) →
(∀ (n : ℕ) (e : Fin n → Dir) (a b : Fin n → ℝ) (k : Fin n → ℕ),
 (∀ i, 0 ≤ a i ∧ a i < b i) →
 (∀ i j, i ≠ j → e i = e j → b i ≤ a j ∨ b j ≤ a i) →
 (ν {ξ | ∀ i, N (e i) (b i) ξ - N (e i) (a i) ξ = k i}).toReal =
 ∏ i, Real.exp (-(b i - a i)) * (b i - a i) ^ k i / (Nat.factorial (k i) : ℝ)) →
let rw := fun (x : X) ξ t i => x i + (N (i,true) t ξ : ℤ) - N (i,false) t ξ
let G := fun (x y : X) => ∑' i : ℕ, (ν {ξ | rw x ξ (((i:ℝ)+1)*β) = y}).toReal

let shrink := fun (x : X) (i : Fin d) => (x i:ℝ)/Real.sqrt β
let act := ∑' n : ℕ, let k := n+1;
 ∑' x : X, if shrink x ∈ D then ∫ ξ,
  if rw x ξ (k*β) = x then obs k (fun q => shrink (rw x ξ ((q:ℝ)*β))) else 0 ∂ν else 0
|act-lim| ≤ ε)) := by
  classical
  intro d hd X Y D hm hD hfr W mw κ pk B hB hchar F hF ob lim ε hε
  by_contra! bad
  have H (n : ℕ) := bad ((n:ℝ)+2) (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
  choose β hβ q using H
  dsimp only at q
  push Not at q
  choose Z m ν pr N hm0 hN h0 hmono hlaw hbad using q
  let _ : ∀ n, MeasurableSpace (Z n) := m
  let _ : ∀ n, MeasureTheory.IsProbabilityMeasure (ν n) := pr
  have hb : Filter.Tendsto β Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun i => le_trans (le_add_of_nonneg_right (show (0:ℝ) ≤ 2 by norm_num)) (hβ i))
      tendsto_natCast_atTop_atTop
  have h := WindowMix.window_limit hd hm hD hfr hF B hB hchar hb ν N hN h0 hmono hlaw
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp h ε hε).exists
  rw [Real.dist_eq] at hn
  exact (not_lt.mpr (hbad n).le) hn
