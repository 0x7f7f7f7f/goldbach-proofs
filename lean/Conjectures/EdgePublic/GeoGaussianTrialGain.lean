import Mathlib

namespace Data141

open MeasureTheory
noncomputable section

def U (a σ t y : ℝ) : ℂ := ∑' n : ℤ,
 Complex.exp (Complex.I*((Real.pi*σ*(n:ℝ)^2+(n:ℝ)*t : ℝ) : ℂ) -
  ((Real.pi*(y+(n:ℝ)*Real.sqrt a)^2:ℝ):ℂ))

def Z (p : ℝ × ℝ) : ℂ := (p.1:ℂ) + Complex.I*(p.2:ℂ)

def D (R : ℝ) := {p : ℝ × ℝ | p.1^2 + p.2^2 < R^2}

def rect (a : ℝ) := Set.Ioc 0 (2*Real.pi) ×ˢ Set.Ioc (-Real.sqrt a/2) (Real.sqrt a/2)

def shift (a : ℝ) (w v : ℝ × ℝ) : ℝ × ℝ :=
  (w.1 + 2*Real.pi*Real.sqrt a*v.1, w.2 + v.2)

def trial (β : ℝ) (f : ℂ → ℂ) (v : ℝ × ℝ) : ℝ :=
  ((‖f (Z v)‖ * Real.exp (-Real.pi*(v.1^2+v.2^2)/2))^β-1)^2

def poly (n : ℕ) (c : Fin n → ℂ) (z : ℂ) : ℂ := ∑ i, c i * z^i.val

def opt (β R : ℝ) : ℝ := sInf {u : ℝ | ∃ n : ℕ, ∃ c : Fin n → ℂ,
  u = (∫ v in D R, trial β (poly n c) v) / (Real.pi * R^2)}

end

end Data141

open Data141 MeasureTheory

namespace Jac141

noncomputable def z (a t y : ℝ) : ℂ :=
  ((t/(2*Real.pi) : ℝ) : ℂ) + ((y*Real.sqrt a : ℝ) : ℂ)*Complex.I

noncomputable def tau (a σ : ℝ) : ℂ := ⟨σ,a⟩

theorem term (a σ t y : ℝ) (ha : 0 < a) (n : ℤ) :
    Complex.exp (Complex.I*((Real.pi*σ*(n:ℝ)^2+(n:ℝ)*t : ℝ) : ℂ) -
      ((Real.pi*(y+(n:ℝ)*Real.sqrt a)^2:ℝ):ℂ)) =
      Complex.exp ((-Real.pi*y^2 : ℝ) : ℂ) * jacobiTheta₂_term n (z a t y) (tau a σ) := by
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  apply congrArg Complex.exp
  rw [sq (n:ℂ)]
  apply Complex.ext <;>
    simp only [z, tau, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re,
      Complex.intCast_im, Complex.I_re, Complex.I_im] <;> norm_num
  · linear_combination -Real.pi*(n:ℝ)^2 * Real.sq_sqrt ha.le
  · field_simp
    ring

theorem eqTheta (a σ t y : ℝ) (ha : 0 < a) :
    U a σ t y = Complex.exp ((-Real.pi*y^2 : ℝ) : ℂ) * jacobiTheta₂ (z a t y) (tau a σ) := by
  simp only [U, term a σ t y ha, tsum_mul_left, jacobiTheta₂]

theorem cont (a σ : ℝ) (ha : 0 < a) :
    Continuous (fun p : ℝ × ℝ => U a σ p.1 p.2) := by
  have hJ : Continuous (fun w : ℂ => jacobiTheta₂ w (tau a σ)) :=
    continuous_iff_continuousAt.mpr fun w =>
      (differentiableAt_jacobiTheta₂_fst w (τ := tau a σ) ha).continuousAt
  have hz : Continuous (fun p : ℝ × ℝ => z a p.1 p.2) := by
    unfold z
    fun_prop
  simp only [eqTheta a σ _ _ ha]
  exact Continuous.mul (by fun_prop) (hJ.comp hz)

noncomputable def scale (y : ℝ) (w : ℂ) : ℂ :=
  ((Real.pi/2:ℝ):ℂ) * w^2 + ((2*Real.pi*y:ℝ):ℂ) * Complex.I * w - ((Real.pi*y^2:ℝ):ℂ)

theorem scaleRe (y : ℝ) (v : ℝ × ℝ) :
    (scale y (Z v)).re + -Real.pi*(v.1^2+v.2^2)/2 = -Real.pi*(y+v.2)^2 := by
  rw [scale, sq (Z v)]
  simp only [Z, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem shiftZ (a t y : ℝ) (v : ℝ × ℝ) :
    z a (shift a (t,y) v).1 (shift a (t,y) v).2 = (Real.sqrt a:ℂ)*Z v + z a t y := by
  simp only [z, shift, Z]
  push_cast
  field_simp
  ring

theorem rep (a σ t y b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ v : ℝ × ℝ,
      ‖f (Z v)‖ * Real.exp (-Real.pi*(v.1^2+v.2^2)/2) =
        b * ‖U a σ (shift a (t,y) v).1 (shift a (t,y) v).2‖ := by
  have hJ : Differentiable ℂ (fun w : ℂ => jacobiTheta₂ w (tau a σ)) :=
    fun w => differentiableAt_jacobiTheta₂_fst w (τ := tau a σ) ha
  refine ⟨fun w => (b:ℂ) * Complex.exp (scale y w) *
    jacobiTheta₂ ((Real.sqrt a:ℂ)*w + z a t y) (tau a σ), ?_, ?_⟩
  · have hg : Differentiable ℂ (fun w : ℂ => (Real.sqrt a:ℂ)*w + z a t y) := by fun_prop
    apply Differentiable.mul _ (hJ.comp hg)
    unfold scale
    fun_prop
  · intro v
    rw [eqTheta _ _ _ _ ha, shiftZ]
    simp only [shift, norm_mul, Complex.norm_exp, Complex.ofReal_re, Complex.norm_real,
      Real.norm_of_nonneg hb.le]
    rw [← scaleRe, Real.exp_add]
    ring

theorem exists_nonzero (a σ : ℝ) (ha : 0 < a) :
    ∃ t ∈ Set.Ioo 0 (2*Real.pi), U a σ t 0 ≠ 0 := by
  have hT : 0 < 2 * Real.pi := by positivity
  let _ : Fact (0 < 2 * Real.pi) := ⟨hT⟩
  let d (n : ℤ) := jacobiTheta₂_term n 0 (tau a σ)
  have hd : Summable (fun n => ‖d n‖) :=
    ((summable_jacobiTheta₂_term_iff 0 (tau a σ)).mpr ha).norm
  let F (x : AddCircle (2 * Real.pi)) : ℂ := ∑' n, fourier n x • d n
  have hF : fourierCoeff F = d := fourierCoeff_tsum_fourier_smul hd
  have hv (t : ℝ) : F (t : AddCircle (2*Real.pi)) = U a σ t 0 := by
    rw [eqTheta _ _ _ _ ha]
    simp only [zero_pow two_ne_zero, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]
    unfold F jacobiTheta₂
    apply tsum_congr
    intro n
    unfold d
    rw [fourier_coe_apply, jacobiTheta₂_term, jacobiTheta₂_term, smul_eq_mul, ← Complex.exp_add]
    apply congrArg Complex.exp
    simp only [z, zero_mul, Complex.ofReal_zero, mul_zero, zero_add, add_zero,
      Complex.ofReal_div]
    ring
  by_contra! hzero
  have hcoeff : fourierCoeff F 0 = 0 := by
    rw [fourierCoeff_eq_intervalIntegral _ 0 0, zero_add]
    have hi : (∫ t in (0:ℝ)..(2*Real.pi),
        fourier (-(0 : ℤ)) (t : AddCircle (2*Real.pi)) • F t) =
        ∫ _t in (0:ℝ)..(2*Real.pi), (0 : ℂ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hT.le
      intro t ht
      dsimp only
      rw [hv, hzero t ht, smul_zero]
    rw [hi]
    simp
  rw [hF] at hcoeff
  simp [d, jacobiTheta₂_term] at hcoeff

end Jac141

namespace Cell141

theorem period (a σ t y : ℝ) : U a σ (t + 2 * Real.pi) y = U a σ t y := by
  unfold U
  apply tsum_congr
  intro n
  rw [← mul_one (Complex.exp (Complex.I * ((Real.pi*σ*(n:ℝ)^2+(n:ℝ)*t : ℝ) : ℂ) -
      ((Real.pi*(y+(n:ℝ)*Real.sqrt a)^2:ℝ):ℂ))),
      ← Complex.exp_int_mul_two_pi_mul_I n, ← Complex.exp_add]
  apply congrArg Complex.exp
  push_cast
  ring

theorem vertical (a σ t y : ℝ) :
    ‖U a σ t (y + Real.sqrt a)‖ = ‖U a σ (t + (-2 * Real.pi * σ)) y‖ := by
  have he : U a σ t (y + Real.sqrt a) =
      Complex.exp (((Real.pi * σ - t : ℝ) : ℂ) * Complex.I) *
        U a σ (t + (-2 * Real.pi * σ)) y := by
    unfold U
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq
      (fun n : ℤ => Complex.exp (Complex.I*((Real.pi*σ*(n:ℝ)^2+
        (n:ℝ)*(t + (-2 * Real.pi * σ)) : ℝ) : ℂ) -
        ((Real.pi*(y+(n:ℝ)*Real.sqrt a)^2:ℝ):ℂ))), ← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [← Complex.exp_add]
    apply congrArg Complex.exp
    simp only [Equiv.coe_addRight]
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem move (f : ℝ → ℝ) (l T b : ℝ) (hf : Function.Periodic f T) :
    (∫ t in l..l+T, f (t+b)) = ∫ t in l..l+T, f t := by
  rw [intervalIntegral.integral_comp_add_right, show l + T + b = l+b+T by ring]
  exact hf.intervalIntegral_add_eq _ _

theorem vol (R : ℝ) (hR : 0 < R) :
    volume.real (D R) = Real.pi * R^2 ∧ volume (D R) < ⊤ := by
  have hm : MeasurableSet (D R) :=
    isOpen_lt (by fun_prop) (by fun_prop) |>.measurableSet
  have hd : Complex.measurableEquivRealProd ⁻¹' D R = Metric.ball 0 R := by
    ext z
    change z.re^2 + z.im^2 < R^2 ↔ z ∈ Metric.ball (0 : ℂ) R
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg z) hR.le,
      Complex.sq_norm, Complex.normSq_apply, sq z.re, sq z.im]
  have hv := Complex.volume_preserving_equiv_real_prod.measure_preimage hm.nullMeasurableSet
  rw [hd, Complex.volume_ball] at hv
  constructor
  · rw [measureReal_def, ← hv, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hR.le, ENNReal.coe_toReal, mul_comm]
    rfl
  · rw [← hv]
    finiteness

end Cell141

namespace Period141

theorem int (a : ℝ) (F : ℝ × ℝ → ℝ) (hc : Continuous F) : IntegrableOn F (rect a) :=
  (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

theorem box (a : ℝ) (F : ℝ × ℝ → ℝ) (hc : Continuous F) :
    (∫ w in rect a, F w) =
      ∫ t in (0:ℝ)..(2*Real.pi), ∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2), F (t,y) := by
  have h : -Real.sqrt a / 2 ≤ Real.sqrt a / 2 := by linarith [Real.sqrt_nonneg a]
  rw [Measure.volume_eq_prod, rect, setIntegral_prod F (int a F hc),
    intervalIntegral.integral_of_le (by positivity)]
  simp_rw [intervalIntegral.integral_of_le h]

theorem flip (a : ℝ) (F : ℝ × ℝ → ℝ) (hc : Continuous F) :
    (∫ w in rect a, F w) =
      ∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2), ∫ t in (0:ℝ)..(0+2*Real.pi), F (t,y) := by
  have h : -Real.sqrt a / 2 ≤ Real.sqrt a / 2 := by linarith [Real.sqrt_nonneg a]
  have k := int a F hc
  unfold IntegrableOn rect at k
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at k
  rw [Measure.volume_eq_prod, rect, ← Measure.prod_restrict, integral_prod_symm F k,
    intervalIntegral.integral_of_le h, zero_add]
  simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

theorem avg (a σ : ℝ) (g : ℝ → ℝ)
    (h : Continuous (fun p : ℝ × ℝ => g ‖U a σ p.1 p.2‖)) (v : ℝ × ℝ) :
    (∫ w in rect a, g ‖U a σ (shift a w v).1 (shift a w v).2‖) =
      ∫ w in rect a, g ‖U a σ w.1 w.2‖ := by
  let f (y t : ℝ) := g ‖U a σ t y‖
  let H (y : ℝ) := ∫ t in (0:ℝ)..(0 + 2 * Real.pi), f y t
  have ht (y : ℝ) : Function.Periodic (f y) (2 * Real.pi) := by
    intro t
    unfold f
    rw [Cell141.period]
  have hy : Function.Periodic H (Real.sqrt a) := by
    intro y
    unfold H
    conv_lhs => enter [1,t]; unfold f; rw [Cell141.vertical]
    exact Cell141.move (f y) 0 (2 * Real.pi) (-2 * Real.pi * σ) (ht y)
  have hshift : Continuous (fun w => shift a w v) := by unfold shift; fun_prop
  rw [flip a (fun w => g ‖U a σ (shift a w v).1 (shift a w v).2‖) (h.comp hshift), flip a _ h]
  change (∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2), ∫ t in (0:ℝ)..(0 + 2 * Real.pi),
      f (y+v.2) (t + 2*Real.pi*Real.sqrt a*v.1)) =
        ∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2), H y
  simp_rw [Cell141.move _ _ _ _ (ht _)]
  rw [show Real.sqrt a/2 = -Real.sqrt a/2 + Real.sqrt a by ring]
  exact Cell141.move H _ _ _ hy

end Period141

namespace Moment141

noncomputable def value (a σ p : ℝ) (w : ℝ × ℝ) := ‖U a σ w.1 w.2‖^p

noncomputable def mean (a σ p : ℝ) :=
  (∫ w in rect a, value a σ p w) / (2 * Real.pi * Real.sqrt a)

theorem cont (a σ p : ℝ) (ha : 0 < a) (hp : 0 < p) : Continuous (value a σ p) :=
  (Jac141.cont a σ ha).norm.rpow_const (fun _ => .inr hp.le)

theorem pos (a σ p : ℝ) (ha : 0 < a) (hp : 0 < p) :
    0 < mean a σ p := by
  unfold mean
  apply div_pos _ (by positivity)
  have hc := cont a σ p ha hp
  obtain ⟨t,ht,ht0⟩ := Jac141.exists_nonzero a σ ha
  have hn : 0 ≤ value a σ p := fun w => Real.rpow_nonneg (norm_nonneg _) _
  rw [integral_pos_iff_support_of_nonneg hn (Period141.int a _ hc),
    Measure.restrict_apply hc.isOpen_support.measurableSet]
  let S := Set.Ioo 0 (2*Real.pi) ×ˢ Set.Ioo (-Real.sqrt a/2) (Real.sqrt a/2)
  have hs : S ⊆ rect a := Set.prod_mono Set.Ioo_subset_Ioc_self Set.Ioo_subset_Ioc_self
  have ho : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
  refine lt_of_lt_of_le ?_ (measure_mono (Set.inter_subset_inter_right _ hs))
  apply (hc.isOpen_support.inter ho).measure_pos volume
  refine ⟨(t,0), ?_, ht, ?_⟩
  · exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr ht0) p).ne'
  · have h := Real.sqrt_pos.mpr ha
    change -Real.sqrt a / 2 < 0 ∧ 0 < Real.sqrt a / 2
    constructor <;> linarith

end Moment141

namespace Avg141

theorem area (a : ℝ) (ha : 0 < a) :
    volume.real (rect a) = 2 * Real.pi * Real.sqrt a := by
  have hs := Real.sqrt_pos.mpr ha
  unfold rect
  rw [Measure.volume_eq_prod, measureReal_prod_prod,
    Real.volume_real_Ioc_of_le (by positivity : (0:ℝ) ≤ 2*Real.pi),
    Real.volume_real_Ioc_of_le (by linarith : -Real.sqrt a/2 ≤ Real.sqrt a/2)]
  ring

theorem avg (a R m : ℝ) (ha : 0 < a) (hR : 0 < R)
    (hvol : volume.real (D R) = Real.pi * R^2) (F : ℝ × ℝ → ℝ) (hc : Continuous F)
    (hav : ∀ v, (∫ w in rect a, F (shift a w v)) = ∫ w in rect a, F w)
    (hm : ∀ w, m ≤ (∫ v in D R, F (shift a w v)) / (Real.pi * R^2)) :
    m ≤ (∫ w in rect a, F w) / (2 * Real.pi * Real.sqrt a) := by
  let S := Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc (-Real.sqrt a/2) (Real.sqrt a/2)
  let T := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hT : IsCompact T := isCompact_Icc.prod isCompact_Icc
  have hr : rect a ⊆ S := Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hd : D R ⊆ T := by
    rintro ⟨x,y⟩ h
    change x^2 + y^2 < R^2 at h
    change (-R ≤ x ∧ x ≤ R) ∧ (-R ≤ y ∧ y ≤ R)
    constructor <;> constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
  have hcont : Continuous (Function.uncurry (fun w v => F (shift a w v))) := by
    unfold Function.uncurry shift
    fun_prop
  have hi : Integrable (Function.uncurry (fun w v => F (shift a w v)))
      ((volume.restrict (rect a)).prod (volume.restrict (D R))) := by
    rw [Measure.prod_restrict]
    exact (hcont.continuousOn.integrableOn_compact (hS.prod hT)).mono_set (Set.prod_mono hr hd)
  have hp : 0 < Real.pi * R^2 := by positivity
  have hconst : IntegrableOn (fun _ => m * (Real.pi * R^2)) (rect a) :=
    integrableOn_const ((measure_mono hr).trans_lt hS.measure_lt_top).ne
  have hbound : (∫ _ in rect a, m * (Real.pi * R^2)) ≤
      ∫ w in rect a, ∫ v in D R, F (shift a w v) :=
    integral_mono hconst hi.integral_prod_left (fun w => (le_div_iff₀ hp).mp (hm w))
  rw [setIntegral_const, area a ha, smul_eq_mul, integral_integral_swap hi] at hbound
  simp_rw [hav, setIntegral_const, hvol, smul_eq_mul] at hbound
  apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi * Real.sqrt a)).mpr
  apply (mul_le_mul_iff_right₀ hp).mp
  convert hbound using 1
  ring

end Avg141

namespace Approx141

open Filter Topology

theorem nonneg (β R : ℝ) : 0 ≤ opt β R := by
  apply Real.sInf_nonneg
  rintro _ ⟨n, c, rfl⟩
  exact div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (by positivity)

theorem bound (β R : ℝ) (hβ : 0 < β) (hR : 0 < R) (f : ℂ → ℂ)
    (hf : Differentiable ℂ f) :
    opt β R ≤ (∫ v in D R, trial β f v) / (Real.pi * R^2) := by
  have hfin : volume (D R) < ⊤ := by
    apply measure_lt_top_mono (t := Set.Icc (-R, -R) (R, R)) _ measure_Icc_lt_top
    intro v hv
    change v.1^2 + v.2^2 < R^2 at hv
    have h₁ := abs_le.mp (abs_le_of_sq_le_sq
      (show v.1^2 ≤ R^2 by nlinarith [sq_nonneg v.2]) hR.le)
    have h₂ := abs_le.mp (abs_le_of_sq_le_sq
      (show v.2^2 ≤ R^2 by nlinarith [sq_nonneg v.1]) hR.le)
    exact ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩
  have hmeas : MeasurableSet (D R) :=
    (isOpen_lt (by fun_prop : Continuous (fun p : ℝ × ℝ => p.1^2 + p.2^2))
      (continuous_const (y := R^2))).measurableSet
  let a : ℕ → ℂ := fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0
  let P := fun n : ℕ => poly n (fun i => a i.val)
  have hP (n : ℕ) (z : ℂ) : P n z = ∑ i ∈ Finset.range n, a i * z^i :=
    Fin.sum_univ_eq_sum_range (fun i => a i * z^i) n
  have hsum (z : ℂ) : HasSum (fun n => a n * z^n) (f z) := by
    convert! Complex.hasSum_taylorSeries_of_entire hf 0 z using 1
    funext n
    simp only [a, sub_zero, smul_eq_mul]
    ring
  let M := ∑' i : ℕ, ‖a i * (R:ℂ)^i‖
  have hM : 0 ≤ M := tsum_nonneg (fun _ => norm_nonneg _)
  have hbound (n : ℕ) (v : ℝ × ℝ) (hv : v ∈ D R) : ‖P n (Z v)‖ ≤ M := by
    have hz : ‖Z v‖ ≤ R := by
      apply (sq_le_sq₀ (norm_nonneg _) hR.le).mp
      rw [Complex.sq_norm, Complex.normSq_apply]
      simpa [Z, sq] using (show v.1^2 + v.2^2 ≤ R^2 from le_of_lt hv)
    rw [hP]
    calc
      _ ≤ ∑ i ∈ Finset.range n, ‖a i * (Z v)^i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range n, ‖a i * (R:ℂ)^i‖ := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        rw [norm_mul (a i) ((Z v)^i), norm_mul (a i) ((R:ℂ)^i), norm_pow, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz i) (norm_nonneg _)
      _ ≤ M := (summable_norm_iff.mpr (hsum R).summable).sum_le_tsum _
        (fun _ _ => norm_nonneg _)
  have hlim : Tendsto (fun n => ∫ v in D R, trial β (P n) v)
      atTop (𝓝 (∫ v in D R, trial β f v)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (M^β+1)^2)
    · intro n
      have hc : Continuous (trial β (P n)) := by
        unfold trial P poly Z
        fun_prop (disch := positivity)
      exact hc.aestronglyMeasurable
    · exact integrableOn_const hfin.ne
    · intro n
      filter_upwards [ae_restrict_mem hmeas] with v hv
      have hex : Real.exp (-Real.pi*(v.1^2+v.2^2)/2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (by positivity))
          (by positivity)
      have hmul := (mul_le_of_le_one_right (norm_nonneg (P n (Z v))) hex).trans (hbound n v hv)
      have hp := Real.rpow_le_rpow (by positivity) hmul hβ.le
      unfold trial
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_le_sq,
        abs_of_nonneg (show 0 ≤ M^β + 1 by positivity)]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (by positivity), abs_of_pos zero_lt_one]
        exact add_le_add_left hp _)
    · apply ae_of_all
      intro v
      have hcv : Tendsto (fun n => P n (Z v)) atTop (𝓝 (f (Z v))) := by
        simp only [hP]
        exact (hsum (Z v)).tendsto_sum_nat
      exact ((((hcv.norm.mul_const (Real.exp (-Real.pi*(v.1^2+v.2^2)/2))).rpow_const
        (Or.inr hβ.le)).sub_const 1).pow 2)
  apply ge_of_tendsto (hlim.div_const (Real.pi * R^2))
  apply Eventually.of_forall
  intro n
  unfold opt
  refine csInf_le ?_ ⟨n, fun i => a i.val, rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨m, b, rfl⟩
  exact div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (by positivity)

end Approx141

namespace Loss141

theorem conv (β R : ℝ) (hβ : 0 < β) (hR : 0 < R) (n : ℕ) (c : Fin n → ℂ) :
    (∫ x in (-R)..R, ∫ y in (-R)..R, if x^2+y^2 < R^2 then trial β (poly n c) (x,y) else 0) =
      ∫ v in D R, trial β (poly n c) v := by
  let F := trial β (poly n c)
  let I := Set.Ioc (-R) R
  have hD : MeasurableSet (D R) :=
    (isOpen_lt (f := fun p : ℝ × ℝ => p.1^2 + p.2^2) (by fun_prop)
      (continuous_const (y := R^2))).measurableSet
  have hsub : D R ⊆ I ×ˢ I := by
    rintro ⟨x, y⟩ h
    change x^2+y^2 < R^2 at h
    change (-R < x ∧ x ≤ R) ∧ (-R < y ∧ y ≤ R)
    constructor <;> constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
  have hF : Continuous F := by
    unfold F trial poly Z
    fun_prop (disch := first | exact fun _ => Or.inr hβ.le | positivity)
  have hi : IntegrableOn ((D R).indicator F) (I ×ˢ I) (volume.prod volume) := by
    apply IntegrableOn.indicator _ hD
    exact (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have he := setIntegral_prod _ hi
  rw [setIntegral_indicator hD, Set.inter_eq_right.mpr hsub, ← Measure.volume_eq_prod] at he
  simp_rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  rw [he]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : x^2+y^2 < R^2 <;> simp [Set.indicator, D, h, F]

end Loss141

namespace Bound141
open Moment141

theorem square (a σ β b : ℝ) (ha : 0 < a) (hp : 0 < β) :
    (∫ w in rect a, (b * value a σ β w - 1)^2) / (2 * Real.pi * Real.sqrt a) =
      b^2 * mean a σ (2*β) - 2*b * mean a σ β + 1 := by
  have hh : 0 < 2 * β := by positivity
  have h1 : Integrable (value a σ β) (volume.restrict (rect a)) :=
    Period141.int a _ (cont a σ β ha hp)
  have h2 : Integrable (value a σ (2*β)) (volume.restrict (rect a)) :=
    Period141.int a _ (cont a σ _ ha hh)
  have h3 : Integrable (fun _ : ℝ × ℝ => (1:ℝ)) (volume.restrict (rect a)) :=
    Period141.int a _ continuous_const
  have he (w : ℝ × ℝ) : (b * value a σ β w - 1)^2 =
      b^2 * value a σ (2*β) w - 2*b * value a σ β w + 1 := by
    unfold value
    rw [show (2:ℝ) * β = β * ↑(2:ℕ) by push_cast; ring,
      Real.rpow_mul_natCast (norm_nonneg _)]
    ring
  simp_rw [he]
  have hs : Integrable (fun w => b^2 * value a σ (2*β) w - 2*b * value a σ β w)
      (volume.restrict (rect a)) := (h2.const_mul (b^2)).sub (h1.const_mul (2*b))
  rw [integral_add hs h3,
    integral_sub (h2.const_mul _) (h1.const_mul _),
    integral_const_mul, integral_const_mul, setIntegral_const, Avg141.area a ha,
    smul_eq_mul]
  unfold mean
  have hA : 0 < 2 * Real.pi * Real.sqrt a := by positivity
  field_simp

theorem unscale (a σ β b R : ℝ) (ha : 0 < a) (hp : 0 < β) (hb : 0 < b) (hr : 0 < R) :
    opt β R ≤ b^2 * mean a σ (2*β) - 2*b * mean a σ β + 1 := by
  rw [← square a σ β b ha hp]
  let F := fun w => (b * value a σ β w - 1)^2
  have hF : Continuous F :=
    ((continuous_const.mul (cont a σ β ha hp)).sub continuous_const).pow 2
  have hh : ∀ v, (∫ w in rect a, F (shift a w v)) = ∫ w in rect a, F w :=
    Period141.avg a σ (fun u => (b*u^β - 1)^2) hF
  apply Avg141.avg a R (opt β R) ha hr (Cell141.vol R hr).1 F hF hh
  rintro ⟨t,y⟩
  obtain ⟨f,hf,he⟩ := Jac141.rep a σ t y (b ^ β⁻¹) ha (Real.rpow_pos_of_pos hb _)
  have heq (v : ℝ × ℝ) : F (shift a (t,y) v) = trial β f v := by
    unfold F value trial
    rw [he, Real.mul_rpow (Real.rpow_nonneg hb.le _) (norm_nonneg _),
      Real.rpow_inv_rpow hb.le hp.ne']
  simp_rw [heq]
  exact Approx141.bound β R hp hr f hf

theorem optimal (a σ β R : ℝ) (ha : 0 < a) (hp : 0 < β) (hr : 0 < R) :
    opt β R ≤ 1 - mean a σ β ^ 2 / mean a σ (2*β) := by
  have hh := pos a σ (2*β) ha (by positivity)
  apply le_trans (unscale a σ β (mean a σ β / mean a σ (2*β)) R ha hp
    (div_pos (pos a σ β ha hp) hh) hr)
  apply le_of_eq
  field_simp
  ring

end Bound141

theorem Conjectures.EdgePublic.GeoGaussianTrialGain : (by
  classical
  exact (let U := fun (a σ t y : ℝ) => ∑' n : ℤ,
 Complex.exp (Complex.I*((Real.pi*σ*(n:ℝ)^2+(n:ℝ)*t : ℝ) : ℂ) -
  ((Real.pi*(y+(n:ℝ)*Real.sqrt a)^2:ℝ):ℂ))
let I := fun (a σ p : ℝ) =>
 (∫ t in (0:ℝ)..(2*Real.pi), ∫ y in (-Real.sqrt a/2)..(Real.sqrt a/2),
    ‖U a σ t y‖^p)/(2*Real.pi*Real.sqrt a)
let G := fun (a σ p : ℝ) => I a σ p ^ 2 / I a σ (2*p)
let tri := Real.sqrt 3/2
let reduced := fun a σ : ℝ => 0 < a ∧ |σ| ≤ 1/2 ∧ 1 ≤ σ^2+a^2

let Z := fun (x y : ℝ) => (x:ℂ)+Complex.I*(y:ℂ)
let loss := fun (β R : ℝ) (n : ℕ) (c : Fin n → ℂ) =>
 (∫ x in (-R)..R, ∫ y in (-R)..R, if x^2+y^2 < R^2 then
    ((‖∑ i, c i*(Z x y)^i.val‖ * Real.exp (-Real.pi*(x^2+y^2)/2))^β-1)^2 else 0)/
    (Real.pi*R^2)
let plane := fun β : ℝ => 1-Filter.liminf (fun R => sInf {u : ℝ |
  ∃ n : ℕ, ∃ c : Fin n → ℂ, u = loss β R n c}) Filter.atTop

∀ β a σ : ℝ, 0 < β → reduced a σ → 0 < I a σ (2*β) ∧ G a σ β ≤ plane β)) := by
  classical
  intro U I G _tri reduced Z loss plane β a σ hp ha
  have hmean (p : ℝ) (h : 0 < p) : I a σ p = Moment141.mean a σ p := by
    unfold Moment141.mean
    rw [Period141.box a _ (Moment141.cont a σ p ha.1 h)]
    rfl
  have hh : 0 < 2 * β := by positivity
  have hlim : Filter.liminf (fun R => sInf {u : ℝ |
      ∃ n : ℕ, ∃ c : Fin n → ℂ, u = loss β R n c}) Filter.atTop =
      Filter.liminf (opt β) Filter.atTop := by
    apply Filter.liminf_congr
    filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with R hR
    have he (n : ℕ) (c : Fin n → ℂ) : loss β R n c =
        (∫ v in D R, trial β (poly n c) v) / (Real.pi * R^2) :=
      congrArg (fun x : ℝ => x / (Real.pi * R^2)) (Loss141.conv β R hp hR n c)
    unfold opt
    simp_rw [he]
  constructor
  · rw [hmean _ hh]
    exact Moment141.pos a σ _ ha.1 hh
  · unfold G plane
    rw [hlim, hmean _ hp, hmean _ hh, le_sub_comm]
    apply Filter.liminf_le_of_frequently_le
    · apply Filter.Eventually.frequently
      filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with R hr
      exact Bound141.optimal a σ β R ha.1 hp hr
    · exact Filter.isBoundedUnder_of_eventually_ge
        (Filter.Eventually.of_forall (Approx141.nonneg β))
