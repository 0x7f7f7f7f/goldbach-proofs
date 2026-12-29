import Mathlib

/- Problem source: EDGE-Public, Toth cycles on periodic lattices, lines 2543–2565.
https://github.com/LUOLINGc325/EDGE-Public/blob/31ec557648be74e08b66dc5161cf6b9b536c6875/papers/toth-cycles-periodic-lattices/paper.md#L2543-L2565
We give a uniform lattice error and a separate integrable mesh bound for short times. -/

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

namespace HeatMesh

open Filter MeasureTheory Topology

/-- The right endpoint of the half-open mesh cell containing a nonnegative point. -/
noncomputable def right (h x : ℝ) : ℝ := h * ((⌊x / h⌋₊ : ℝ) + 1)

private def cell (h : ℝ) (j : ℕ) : Set ℝ :=
  Set.Ico ((j : ℝ) * h) (((j : ℝ) + 1) * h)

private theorem mem_cell_iff {h x : ℝ} (hh : 0 < h) (hx : 0 ≤ x) (j : ℕ) :
    x ∈ cell h j ↔ ⌊x / h⌋₊ = j := by
  rw [cell, Set.mem_Ico, Nat.floor_eq_iff (div_nonneg hx hh.le),
    le_div_iff₀ hh, div_lt_iff₀ hh]

theorem lt_right {h x : ℝ} (hh : 0 < h) (hx : 0 < x) : x < right h x := by
  rw [right, mul_comm]
  exact ((mem_cell_iff hh hx.le _).mpr rfl).2

theorem right_le_add {h x : ℝ} (hh : 0 < h) (hx : 0 < x) : right h x ≤ x + h := by
  rw [right, mul_comm, add_mul, one_mul]
  exact add_le_add ((mem_cell_iff hh hx.le _).mpr rfl).1 le_rfl

theorem tendsto_right {h : ℕ → ℝ} (h0 : Tendsto h atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < h n) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => right (h n) x) atTop (𝓝 x) := by
  have upper : Tendsto (fun n => x + h n) atTop (𝓝 x) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := x)).add h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    (hp.mono fun _ hn => (lt_right hn hx).le) (hp.mono fun _ hn => right_le_add hn hx)

/-- The sampled function factors through the countable index of its cell.
No regularity of the original function is necessary. -/
theorem measurable_sample (h : ℝ) (F : ℝ → ℝ) :
    Measurable (fun x => F (right h x)) :=
  (measurable_of_countable (fun j : ℕ => F (h * ((j : ℝ) + 1)))).comp
    (measurable_id.div_const h).nat_floor

theorem hasSum_mesh {h : ℝ} {F : ℝ → ℝ} (hh : 0 < h)
    (hi : IntegrableOn (fun x => F (right h x)) (Set.Ioi 0)) :
    HasSum (fun j : ℕ => h * F (h * ((j : ℝ) + 1)))
      (∫ x in Set.Ioi 0, F (right h x)) := by
  have nonneg {j : ℕ} {x : ℝ} (hx : x ∈ cell h j) : 0 ≤ x :=
    (mul_nonneg (Nat.cast_nonneg j) hh.le).trans hx.1
  have cover : (⋃ j : ℕ, cell h j) = Set.Ici 0 := by
    ext x
    rw [Set.mem_iUnion, Set.mem_Ici]
    exact ⟨fun ⟨_, hx⟩ => nonneg hx,
      fun hx => ⟨_, (mem_cell_iff hh hx _).mpr rfl⟩⟩
  have disjoint : Pairwise (fun i j => Disjoint (cell h i) (cell h j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hxi hxj => hij ?_
    exact ((mem_cell_iff hh (nonneg hxi) i).mp hxi).symm.trans
      ((mem_cell_iff hh (nonneg hxj) j).mp hxj)
  have single (j : ℕ) : (∫ x in cell h j, F (right h x)) =
      h * F (h * ((j : ℝ) + 1)) := by
    have eq : Set.EqOn (fun x => F (right h x))
        (fun _ => F (h * ((j : ℝ) + 1))) (cell h j) := by
      intro x hx
      dsimp only [right]
      rw [(mem_cell_iff hh (nonneg hx) j).mp hx]
    rw [setIntegral_congr_fun (show MeasurableSet (cell h j) from measurableSet_Ico) eq,
      setIntegral_const, cell,
      Real.volume_real_Ico, smul_eq_mul, show ((j : ℝ) + 1)*h - j*h = h by ring,
      max_eq_left hh.le]
  have hi' : IntegrableOn (fun x => F (right h x)) (⋃ j, cell h j) := by
    rw [cover, integrableOn_Ici_iff_integrableOn_Ioi]
    exact hi
  have hs := hasSum_integral_iUnion (s := cell h) (fun _ => measurableSet_Ico) disjoint hi'
  rw [cover, integral_Ici_eq_integral_Ioi] at hs
  simpa only [single] using hs

theorem integral_mesh {h : ℝ} {F : ℝ → ℝ} (hh : 0 < h)
    (hi : IntegrableOn (fun x => F (right h x)) (Set.Ioi 0)) :
    (∫ x in Set.Ioi 0, F (right h x)) = h * ∑' j : ℕ, F (h * ((j : ℝ) + 1)) := by
  simpa only [tsum_mul_left] using (hasSum_mesh hh hi).tsum_eq.symm

theorem summable_mesh {h : ℝ} {F : ℝ → ℝ} (hh : 0 < h)
    (hi : IntegrableOn (fun x => F (right h x)) (Set.Ioi 0)) :
    Summable (fun j : ℕ => F (h * ((j : ℝ) + 1))) :=
  (summable_mul_left_iff hh.ne').mp (hasSum_mesh hh hi).summable

/-- Dominated convergence for moving right-endpoint sums. The shrinking of the
width enters through pointwise convergence, typically via `tendsto_right`. -/
theorem tendsto_mesh {h : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {g D : ℝ → ℝ}
    (_h0 : Tendsto h atTop (𝓝 0)) (hp : ∀ᶠ n in atTop, 0 < h n)
    (hD : IntegrableOn D (Set.Ioi 0))
    (hbound : ∀ᶠ n in atTop, ∀ x : ℝ, 0 < x → |F n (right (h n) x)| ≤ D x)
    (hlim : ∀ x : ℝ, 0 < x →
      Tendsto (fun n => F n (right (h n) x)) atTop (𝓝 (g x))) :
    Tendsto (fun n => h n * ∑' j : ℕ, F n (h n * ((j : ℝ) + 1))) atTop
      (𝓝 (∫ x in Set.Ioi 0, g x)) := by
  let μ := volume.restrict (Set.Ioi (0 : ℝ))
  have hm : ∀ᵐ x ∂μ, 0 < x := ae_restrict_mem measurableSet_Ioi
  have bound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖F n (right (h n) x)‖ ≤ D x := by
    filter_upwards [hbound] with n hn
    filter_upwards [hm] with x hx
    rw [Real.norm_eq_abs]
    exact hn x hx
  have lim : Tendsto (fun n => ∫ x, F n (right (h n) x) ∂μ) atTop
      (𝓝 (∫ x, g x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence D
      (.of_forall fun n => (measurable_sample (h n) (F n)).aestronglyMeasurable)
      bound hD (hm.mono fun x hx => hlim x hx)
  apply lim.congr'
  filter_upwards [hp, bound] with n hn hb
  exact integral_mesh hn
    (hD.integrable.mono' (measurable_sample (h n) (F n)).aestronglyMeasurable hb)

end HeatMesh

namespace TothGreen
open MeasureTheory Filter Topology TothHeatLine
open scoped Real
noncomputable section

/-- Errors linear in the number of factors, with no division by any factor. -/
lemma product_error {ι : Type} (s : Finset ι) {f g : ι → ℝ} {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hf : ∀ i, |f i| ≤ a) (hg : ∀ i, |g i| ≤ a)
    (he : ∀ i, |f i - g i| ≤ c * a) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ s.card * c * a ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hprod : |∏ j ∈ s, g j| ≤ a ^ s.card := by
      rw [Finset.abs_prod]
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => hg j)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one, pow_succ]
    set x := ∏ j ∈ s, f j
    set y := ∏ j ∈ s, g j
    calc
      _ = |f i * (x - y) + (f i - g i) * y| := by congr 1; ring
      _ ≤ |f i * (x - y)| + |(f i - g i) * y| := abs_add_le _ _
      _ ≤ a * (s.card * c * a ^ s.card) + c * a * a ^ s.card := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul (hf i) ih (abs_nonneg _) ha)
          (mul_le_mul (he i) hprod (abs_nonneg _) (mul_nonneg hc ha))
      _ = _ := by ring

variable {d : ℕ}

def radius (z : Fin d → ℤ) := Real.sqrt (∑ i, (z i : ℝ)^2)
def kernel (t : ℝ) (z : Fin d → ℤ) := ∏ i, q t (z i).natAbs
def gaussian (t m : ℝ) := (4*π*t)^(-(1:ℝ)/2) * Real.exp (-(m^2)/(4*t))

lemma r_sq (z : Fin d → ℤ) : (radius z)^2 = ∑ i, (z i : ℝ)^2 :=
  Real.sq_sqrt (by positivity)

lemma kernel_nn {t : ℝ} (ht : 0 ≤ t) (z : Fin d → ℤ) : 0 ≤ kernel t z :=
  Finset.prod_nonneg fun _ _ => q_nonneg ht _

lemma dpower {t : ℝ} (ht : 0 ≤ t) (d : ℕ) :
    (t^(-(1:ℝ)/2))^d = t^(-(d:ℝ)/2) := by
  rw [← Real.rpow_mul_natCast ht]
  congr 1
  ring

lemma gaussian_le {t : ℝ} (ht : 0 < t) (m : ℝ) :
    |gaussian t m| ≤ t^(-(1:ℝ)/2) := by
  have hp : t ≤ 4*π*t := by
    apply le_mul_of_one_le_left ht.le
    linarith [Real.pi_gt_three]
  unfold gaussian
  rw [abs_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans
        (Real.rpow_le_rpow_of_nonpos ht hp (by norm_num))

lemma sum_norm_sq (z : Fin d → ℤ) : (∑ i, ((z i).natAbs:ℝ)^2) = radius z ^ 2 := by
  rw [r_sq]
  simp [Nat.cast_natAbs, sq_abs]

lemma gaussian_product {t : ℝ} (ht : 0 ≤ t) (z : Fin d → ℤ) :
    (∏ i, gaussian t (z i).natAbs) =
      (4*π*t)^(-(d:ℝ)/2) * Real.exp (-(radius z)^2/(4*t)) := by
  simp only [gaussian, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, dpower (by positivity : 0 ≤ 4*π*t), ← Real.exp_sum,
    ← Finset.sum_div, Finset.sum_neg_distrib, sum_norm_sq]

lemma approx {t : ℝ} (ht : 1 ≤ t) (z : Fin d → ℤ) :
    |kernel t z - (4*π*t)^(-(d:ℝ)/2) * Real.exp (-(radius z)^2/(4*t))| ≤
      11*d * t^(-(d:ℝ)/2 - 1) := by
  have ht' : 0 < t := by linarith
  rw [← gaussian_product ht'.le]
  have h := product_error Finset.univ (f := fun i => q t (z i).natAbs)
    (g := fun i => gaussian t (z i).natAbs)
    (by positivity : 0 ≤ t^(-(1:ℝ)/2)) (by positivity : 0 ≤ 11 * t^(-(1:ℝ)))
    (fun i => by rw [abs_of_nonneg (q_nonneg ht'.le _)]; exact q_le ht _)
    (fun _ => gaussian_le ht' _) (fun i => by
      rw [mul_assoc, ← Real.rpow_add ht', show -(1:ℝ) + -1/2 = -3/2 by norm_num]
      exact q_gaussian ht _)
  rw [Finset.card_univ, Fintype.card_fin, dpower ht'.le] at h
  rw [Real.rpow_sub ht', Real.rpow_one]
  rw [Real.rpow_neg ht'.le (1:ℝ), Real.rpow_one] at h
  exact h.trans_eq (by ring)

lemma tail {t : ℝ} (ht : 1 ≤ t) (z : Fin d → ℤ) :
    kernel t z ≤ Real.exp d * t^(-(d:ℝ)/2) *
      Real.exp (-radius z / (2 * Real.sqrt t)) := by
  have h : 0 < t := by linarith
  have hl : radius z ≤ ∑ i, ((z i).natAbs:ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← sum_norm_sq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => by positivity)
  refine (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => q t (z i).natAbs)
    (fun i _ => q_nonneg h.le _) (fun i _ => q_tail ht (z i).natAbs)).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow,
    dpower h.le, ← Real.exp_nat_mul, mul_one, ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (neg_le_neg hl) (by positivity))) (by positivity)

lemma kernel_le {t : ℝ} (ht : 1 ≤ t) (z : Fin d → ℤ) :
    kernel t z ≤ t^(-(d:ℝ)/2) := by
  have h : 0 ≤ t := by linarith
  refine (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => q t (z i).natAbs)
    (fun _ _ => q_nonneg h _) (fun _ _ => q_le ht _)).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, dpower h]

lemma gap_total {u v w : ℕ → ℝ} (hu : Summable u) (hw : Summable w)
    (he : ∀ j, |u j - v j| ≤ w j) :
    |(∑' j, u j) - ∑' j, v j| ≤ ∑' j, w j := by
  have ha : Summable (fun j => |u j - v j|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) he hw
  have hs : Summable (fun j => u j - v j) := ha.of_abs
  have hv : Summable v := (hu.sub hs).congr fun j => by simp
  rw [← hu.tsum_sub hv, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (by simpa using ha)).trans
    (ha.tsum_le_tsum he hw)

lemma powers {p : ℝ} (hp : p < -1) :
    Summable (fun j : ℕ => ((j:ℝ)+1)^p) := by
  simpa using (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hp)

lemma mesh_lower {β : ℝ} (hb : 1 ≤ β) (j : ℕ) : 1 ≤ ((j:ℝ)+1)*β :=
  one_le_mul_of_one_le_of_one_le (by simp) hb

lemma expansion (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 1 ≤ β → ∀ z : Fin d → ℤ,
      |(∑' j : ℕ, kernel (((j:ℝ)+1)*β) z) - β^(-(d:ℝ)/2) *
        ∑' j : ℕ, (4*π*((j:ℝ)+1))^(-(d:ℝ)/2) *
          Real.exp (-(radius z)^2/(4*((j:ℝ)+1)*β))| ≤ C*β^(-(d:ℝ)/2-1) := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0:ℝ) < d := by linarith
  let p := -(d:ℝ)/2
  have hp : p < -1 := by dsimp [p]; linarith
  have hs := powers (show p-1 < -1 by linarith)
  have hpos : 0 < ∑' j : ℕ, ((j:ℝ)+1)^(p-1) :=
    hs.tsum_pos (fun j => by positivity) 0 (by norm_num)
  refine ⟨11*d*(∑' j : ℕ, ((j:ℝ)+1)^(p-1)), by positivity, ?_⟩
  intro β hb z
  have hb' : 0 < β := by linarith
  have hsm : ∀ q : ℝ, q < -1 → Summable (fun j : ℕ => (((j:ℝ)+1)*β)^q) := by
    intro q hq
    exact ((powers hq).mul_right (β^q)).congr fun j => (Real.mul_rpow (by positivity) hb'.le).symm
  have hu : Summable (fun j : ℕ => kernel (((j:ℝ)+1)*β) z) :=
    Summable.of_nonneg_of_le (fun _ => kernel_nn (by positivity) z)
      (fun j => kernel_le (mesh_lower hb j) z) (hsm p hp)
  have hw := (hs.mul_left (11*(d:ℝ))).mul_right (β^(p-1))
  rw [← tsum_mul_left]
  apply le_trans (b := ∑' j : ℕ, (11*d * ((j:ℝ)+1)^(p-1)) * β^(p-1))
  · apply gap_total hu hw
    intro j
    have he := approx (mesh_lower hb j) z
    rw [← mul_assoc (4*π), ← mul_assoc (4:ℝ) ((j:ℝ)+1),
      Real.mul_rpow (by positivity : 0 ≤ 4*π*((j:ℝ)+1)) hb'.le,
      Real.mul_rpow (by positivity : 0 ≤ (j:ℝ)+1) hb'.le] at he
    dsimp [p]
    convert he using 1
    · congr 1
      ring
    · ring
  · rw [tsum_mul_right, tsum_mul_left]

lemma rescale_power {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) (d : ℕ) :
    r^d * (r^2*x)^(-(d:ℝ)/2) = x^(-(d:ℝ)/2) := by
  have h : (r^2)^(-(d:ℝ)/2) = (r^d)⁻¹ := by
    rw [← Real.rpow_natCast_mul hr.le, Nat.cast_ofNat,
      show (2:ℝ)*(-(d:ℝ)/2) = -(d:ℝ) by ring, Real.rpow_neg hr.le, Real.rpow_natCast]
  rw [Real.mul_rpow (by positivity) hx, h, mul_inv_cancel_left₀ (by positivity)]

def normalProfile (d : ℕ) (x : ℝ) := (4*π*x)^(-(d:ℝ)/2) * Real.exp (-1/(4*x))

lemma scaled_error (z : Fin d → ℤ) {x : ℝ} (hr : 0 < radius z) (hx : 0 < x)
    (ht : 1 ≤ radius z^2*x) :
    |radius z ^ d * kernel (radius z^2*x) z - normalProfile d x| ≤
      11*d * x^(-(d:ℝ)/2 - 1) / radius z^2 := by
  have hs := mul_le_mul_of_nonneg_left (approx ht z) (pow_nonneg hr.le d)
  rw [← abs_of_nonneg (pow_nonneg hr.le d), ← abs_mul, mul_sub] at hs
  have he : -(radius z)^2 / (4*(radius z^2*x)) = -1/(4*x) := by field_simp
  rw [he, show 4*π*(radius z^2*x) = radius z^2*(4*π*x) by ring,
    ← mul_assoc, rescale_power hr (by positivity)] at hs
  refine hs.trans_eq ?_
  rw [abs_of_nonneg (pow_nonneg hr.le d), Real.rpow_sub (by positivity : 0 < radius z^2*x),
    Real.rpow_one, Real.rpow_sub hx, Real.rpow_one]
  rw [← rescale_power hr hx.le d]
  ring

lemma small_time {x : ℝ} (hx : 0 < x) (d : ℕ) :
    x^(-(d:ℝ)/2) * Real.exp (-1/(2 * Real.sqrt x)) ≤ 2^d * d.factorial := by
  let u := 1/(2 * Real.sqrt x)
  have hu : 0 < u := by unfold u; positivity
  have he : u^d ≤ Real.exp u * d.factorial :=
    (div_le_iff₀ (by positivity : (0:ℝ) < d.factorial)).mp
      (Real.pow_div_factorial_le_exp u hu.le d)
  have hp : x^(-(d:ℝ)/2) = 2^d * u^d := by
    rw [← dpower hx.le, ← mul_pow]
    congr 1
    rw [neg_div, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
    dsimp [u]
    field_simp
  rw [hp, neg_div, Real.exp_neg]
  change 2^d * u^d * (Real.exp u)⁻¹ ≤ _
  rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
  exact (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2^d)).trans_eq (by ring)

def envelope (d : ℕ) (x : ℝ) : ℝ := min (2^d * d.factorial : ℝ) (x^(-(d:ℝ)/2))

lemma envelope_integrable (hd : 3 ≤ d) : IntegrableOn (envelope d) (Set.Ioi 0) := by
  have hdm : -(d:ℝ)/2 < -1 := by
    have : (3:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hs : Measurable (envelope d) := by unfold envelope; fun_prop
  have he (x : ℝ) (hx : 0 < x) : 0 ≤ envelope d x := by unfold envelope; positivity
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  constructor
  · have hc : IntegrableOn (fun _ : ℝ => (2:ℝ)^d * d.factorial) (Set.Ioc 0 1) :=
      integrableOn_const (by simp)
    apply hc.integrable.mono' hs.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (he x hx.1)]
    exact min_le_left _ _
  · apply (integrableOn_Ioi_rpow_of_lt hdm zero_lt_one).integrable.mono' hs.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (he x (zero_lt_one.trans hx))]
    exact min_le_right _ _

lemma scaled_bound (z : Fin d → ℤ) {x y : ℝ} (hr : 0 < radius z)
    (hx : 0 < x) (hle : x ≤ y) (ht : 1 ≤ radius z^2*y) :
    radius z ^ d * kernel (radius z^2*y) z ≤ Real.exp d * envelope d x := by
  have hy := hx.trans_le hle
  have h := mul_le_mul_of_nonneg_left (tail ht z) (pow_nonneg hr.le d)
  have he : -radius z / (2 * Real.sqrt (radius z^2*y)) = -1/(2*Real.sqrt y) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]
    field_simp
  rw [he, ← mul_assoc, mul_left_comm (radius z ^ d), rescale_power hr hy.le, mul_assoc] at h
  refine h.trans (mul_le_mul_of_nonneg_left (le_min (small_time hy d) ?_) (by positivity))
  have hp : y^(-(d:ℝ)/2) ≤ x^(-(d:ℝ)/2) :=
    Real.rpow_le_rpow_of_nonpos hx hle (div_nonpos_of_nonpos_of_nonneg (by simp) (by norm_num))
  exact (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (by norm_num) (by positivity)))).trans hp

def width (b r : ℝ) := b / r^2

lemma normalize_width {b r : ℝ} (hb : 0 < b) :
    width b r = ((r / Real.sqrt b)^2)⁻¹ := by
  rw [width, div_pow, Real.sq_sqrt hb.le, inv_div]

lemma scaled_limit {z : ℕ → Fin d → ℤ} {y : ℕ → ℝ} {x : ℝ} (hx : 0 < x)
    (hy : Tendsto y atTop (𝓝 x))
    (hr : Tendsto (fun n => radius (z n)^2) atTop atTop)
    (ht : ∀ᶠ n in atTop, 0 < radius (z n) ∧ 0 < y n ∧ 1 ≤ radius (z n)^2*y n) :
    Tendsto (fun n => radius (z n)^d * kernel (radius (z n)^2*y n) (z n))
      atTop (𝓝 (normalProfile d x)) := by
  have hc : ContinuousAt (normalProfile d) x := by
    unfold normalProfile
    fun_prop (disch := positivity)
  have h0 : Tendsto (fun n => 11*d * y n ^ (-(d:ℝ)/2 - 1) / radius (z n)^2)
      atTop (𝓝 0) := by
    exact (tendsto_const_nhds.mul (hy.rpow_const (Or.inl hx.ne'))).div_atTop hr
  have hp := hc.tendsto.comp hy
  have hlo := hp.sub h0
  have hhi := hp.add h0
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [ht] with n hn
    simp only [Function.comp_apply]
    linarith [(abs_le.mp (scaled_error (z n) hn.1 hn.2.1 hn.2.2)).1]
  · filter_upwards [ht] with n hn
    simp only [Function.comp_apply]
    linarith [(abs_le.mp (scaled_error (z n) hn.1 hn.2.1 hn.2.2)).2]

lemma step_scale {b r x : ℝ} (hb : 1 ≤ b) (hr : 0 < r) (_hx : 0 < x) :
    1 ≤ r^2 * HeatMesh.right (width b r) x := by
  unfold HeatMesh.right
  rw [← mul_assoc, width, mul_div_cancel₀ _ (by positivity)]
  exact one_le_mul_of_one_le_of_one_le hb (by simp)

lemma duration (hd : 3 ≤ d) (b : ℕ → ℝ) (z : ℕ → Fin d → ℤ)
    (hb : Tendsto b atTop atTop)
    (hz : Tendsto (fun n => radius (z n) / Real.sqrt (b n)) atTop atTop)
    (f : ℝ → ℝ) (hf : Continuous f) {M : ℝ} (hm : ∀ t, |f t| ≤ M) :
    Tendsto (fun n => b n * radius (z n)^(d-2) * ∑' j : ℕ,
      kernel (((j:ℝ)+1)*b n) (z n) * f (((j:ℝ)+1)*b n / radius (z n)^2))
      atTop (𝓝 (∫ x in Set.Ioi (0:ℝ), normalProfile d x * f x)) := by
  let r := fun n => radius (z n)
  let h := fun n => width (b n) (r n)
  have he : ∀ᶠ n in atTop, 1 ≤ b n ∧ 0 < r n ∧ b n ≤ r n ^ 2 ∧ 0 < h n := by
    filter_upwards [hb.eventually (eventually_ge_atTop 1),
      hz.eventually (eventually_ge_atTop 1)] with n h1 h2
    have pb : 0 < b n := by linarith
    have h3 : Real.sqrt (b n) ≤ r n := (one_le_div (by positivity)).mp h2
    have pr : 0 < r n := lt_of_lt_of_le (by positivity) h3
    exact ⟨h1, pr, (Real.sqrt_le_iff.mp h3).2, by dsimp [h, width]; positivity⟩
  have h0 : Tendsto h atTop (𝓝 0) := by
    refine ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hz).inv_tendsto_atTop.congr' ?_
    filter_upwards [he] with n hn
    exact (normalize_width (r := r n) (lt_of_lt_of_le zero_lt_one hn.1)).symm
  have hp : ∀ᶠ n in atTop, 0 < h n := he.mono fun _ hn => hn.2.2.2
  have hr : Tendsto (fun n => radius (z n)^2) atTop atTop :=
    tendsto_atTop_mono' atTop (he.mono fun _ hn => hn.2.2.1) hb
  let F := fun n x => r n ^ d * kernel (r n^2*x) (z n) * f x
  let D := fun x => Real.exp d * envelope d x * M
  have hD : IntegrableOn D (Set.Ioi 0) :=
    ((envelope_integrable hd).const_mul _).mul_const _
  have hbound : ∀ᶠ n in atTop, ∀ x : ℝ, 0 < x → |F n (HeatMesh.right (h n) x)| ≤ D x := by
    filter_upwards [he] with n hn
    intro x hx
    have hy := HeatMesh.lt_right hn.2.2.2 hx
    have ht := step_scale hn.1 hn.2.1 hx
    have hnn := kernel_nn (lt_of_lt_of_le zero_lt_one ht).le (z n)
    dsimp only [F, D]
    rw [abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hn.2.1.le d) hnn)]
    exact mul_le_mul (scaled_bound _ hn.2.1 hx hy.le ht) (hm _) (abs_nonneg _)
      (by unfold envelope; positivity)
  have hlim : ∀ x : ℝ, 0 < x → Tendsto (fun n => F n (HeatMesh.right (h n) x))
      atTop (𝓝 (normalProfile d x * f x)) := by
    intro x hx
    have hy := HeatMesh.tendsto_right h0 hp hx
    refine (scaled_limit hx hy hr ?_).mul ((hf.tendsto x).comp hy)
    filter_upwards [he] with n hn
    exact ⟨hn.2.1, hx.trans (HeatMesh.lt_right hn.2.2.2 hx), step_scale hn.1 hn.2.1 hx⟩
  refine (HeatMesh.tendsto_mesh h0 hp hD hbound hlim).congr' ?_
  filter_upwards [he] with n hn
  have hrn := hn.2.1
  have hfac : h n * r n ^ d = b n * r n ^ (d-2) := by
    dsimp [h, width]
    rw [show r n ^ d = r n^(d-2) * r n^2 by rw [← pow_add, Nat.sub_add_cancel (by omega)]]
    field_simp
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have heq : h n * ((j:ℝ)+1) = ((j:ℝ)+1)*b n / r n ^ 2 := by dsimp [h, width]; ring
  have ht : r n^2 * (h n * ((j:ℝ)+1)) = ((j:ℝ)+1)*b n := by
    rw [heq, mul_div_cancel₀ _ (by positivity)]
  dsimp only [F]
  rw [ht, heq, ← mul_assoc, ← mul_assoc, hfac, mul_assoc (b n * r n ^ (d-2))]

end
end TothGreen

theorem Conjectures.EdgePublic.TothGreenKernelDurationMixture : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → 
let s := (d:ℝ)/2
let X := Fin d → ℤ
let R := fun z : X => Real.sqrt (∑ i, (z i:ℝ)^2)
let p := fun (t : ℝ) (z : X) => ∏ i, Real.exp (-2*t) *
 (∑' k : ℕ, t^(2*k+(z i).natAbs) /
   ((k.factorial:ℝ)*(k+(z i).natAbs).factorial))
let G := fun (β : ℝ) z => ∑' j : ℕ, p (((j:ℝ)+1)*β) z
(∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 1 ≤ β → ∀ z,
 |G β z - β^(-s) * ∑' j : ℕ, (4*Real.pi*((j:ℝ)+1))^(-s) *
    Real.exp (-(R z)^2/(4*((j:ℝ)+1)*β))| ≤ C*β^(-s-1)) ∧
∀ (b : ℕ → ℝ) (z : ℕ → X), Filter.Tendsto b Filter.atTop Filter.atTop →
 Filter.Tendsto (fun n => R (z n) / Real.sqrt (b n)) Filter.atTop Filter.atTop →
 ∀ f : ℝ → ℝ, Continuous f → (∃ M, ∀ t, |f t| ≤ M) →
 Filter.Tendsto (fun n => b n * R (z n)^(d-2) * ∑' j : ℕ,
   p (((j:ℝ)+1)*b n) (z n) * f (((j:ℝ)+1)*b n / R (z n)^2))
 Filter.atTop (nhds (∫ t in Set.Ioi (0:ℝ),
    (4*Real.pi*t)^(-s) * Real.exp (-1/(4*t)) * f t)))) := by
  intro d hd s X R p G
  dsimp only [s]
  simp only [← neg_div]
  refine ⟨TothGreen.expansion hd, ?_⟩
  rintro b z hb hz f hf ⟨M, hm⟩
  exact TothGreen.duration hd b z hb hz f hf hm
