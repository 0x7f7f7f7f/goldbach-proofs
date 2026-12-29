import Conjectures.TriangleLogSaving.Ze02.Axis.Subtraction

/- The logarithmic Gaussian and its subtracted Mellin transform are from
   ZE02, GridStability.Axis. Multiplication by the reflected Gamma factor
   changes the oscillatory kernel below into that subtracted Gaussian. -/
noncomputable section
open MeasureTheory Set GridStability.Axis
open scoped Real

namespace OneSide

def wave (v : ℝ) := 2 * (Real.cos (2 * π * Real.exp v) - 1)

def row (s : ℂ) (v : ℝ) := Complex.exp (s*v) * wave v

theorem wave_small (v : ℝ) : |wave v| ≤ 4 * π * Real.exp v := by
  have h := Real.abs_cos_sub_cos_le (2 * π * Real.exp v) 0
  rw [Real.cos_zero, sub_zero, abs_of_pos (show 0 < 2 * π * Real.exp v by positivity)] at h
  rw [wave, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

theorem wave_bounded (v : ℝ) : |wave v| ≤ 4 := by
  rw [wave, abs_le]
  constructor <;> linarith [Real.neg_one_le_cos (2 * π * Real.exp v),
    Real.cos_le_one (2 * π * Real.exp v)]

lemma integrable_row {s : ℂ} (hl : -1 < s.re) (hr : s.re < 0) : Integrable (row s) := by
  have hc : Continuous (row s) := by unfold row wave; fun_prop
  have h (v : ℝ) : ‖row s v‖ = Real.exp (s.re*v) * |wave v| := by
    simp [row, Complex.norm_exp]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  constructor
  · have hi := integrableOn_exp_mul_Iic (show 0 < s.re+1 by linarith) 0
    unfold IntegrableOn at hi ⊢
    refine (hi.mul_const (4*π)).mono' hc.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [h, add_mul, one_mul, Real.exp_add, mul_right_comm _ (Real.exp v)]
    exact (mul_le_mul_of_nonneg_left (wave_small v) (Real.exp_pos _).le).trans_eq
      (mul_assoc _ _ _).symm
  · have hi := integrableOn_exp_mul_Ioi hr 0
    unfold IntegrableOn at hi ⊢
    refine (hi.mul_const 4).mono' hc.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [h]
    exact mul_le_mul_of_nonneg_left (wave_bounded v) (Real.exp_pos _).le

private def unitG (x : ℝ) := Real.exp (-π * x^2)

private lemma g_cos (b : ℝ) :
    Integrable (fun x : ℝ => Real.cos (2*π*b*x) * unitG x) ∧
    (∫ x : ℝ, Real.cos (2*π*b*x) * unitG x) = unitG b := by
  let F := fun x : ℝ => Complex.exp (Complex.I * ((2*π*b:ℝ):ℂ) * x) *
    Complex.exp (-(π : ℂ) * x^2)
  have hf : Integrable F := by
    apply (integrable_exp_neg_mul_sq Real.pi_pos).mono'
      (by unfold F; fun_prop : Continuous F).aestronglyMeasurable
    refine ae_of_all _ fun x => ?_
    have h : (-(π : ℂ) * (x:ℂ)^2).re = -π * x^2 := by
      exact (congrArg Complex.re (show -(π : ℂ) * (x:ℂ)^2 = ((-π*x^2:ℝ):ℂ) by push_cast; rfl)).trans rfl
    dsimp only [F]
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp, h]
    simp
  have hr (x : ℝ) : (F x).re = Real.cos (2*π*b*x) * unitG x := by
    unfold F unitG
    rw [show Complex.I * ((2*π*b:ℝ):ℂ) * x = ((2*π*b*x:ℝ):ℂ) * Complex.I by push_cast; ring,
      show -(π : ℂ) * (x:ℂ)^2 = ((-π*x^2:ℝ):ℂ) by push_cast; rfl,
      ← Complex.ofReal_exp, Complex.mul_re, Complex.exp_re]
    rw [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    simp
  have he : (∫ x, F x) = (unitG b : ℂ) := by
    have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    unfold F unitG
    rw [fourierIntegral_gaussian (show 0 < (π:ℂ).re from Real.pi_pos),
      div_self hp, Complex.one_cpow, one_mul, Complex.ofReal_exp]
    congr 1
    push_cast
    field_simp
    ring
  simp_rw [← hr]
  exact ⟨hf.re, (integral_re hf).trans ((congrArg Complex.re he).trans (Complex.ofReal_re _))⟩

private lemma g_wave (x : ℝ) :
    (∫ u : ℝ, Real.exp u * damping u * wave (u+x)) = damping x - 1 := by
  let g (y : ℝ) := (Real.cos (2*π*Real.exp x*y) - 1) * unitG y
  have he : (∫ y : ℝ, g y) = damping x - 1 := by
    have hg : Integrable unitG := integrable_exp_neg_mul_sq Real.pi_pos
    have h1 : (∫ y : ℝ, unitG y) = 1 := by
      simpa [unitG] using (g_cos 0).2
    unfold g
    simp_rw [sub_mul, one_mul]
    rw [integral_sub (g_cos _).1 hg, (g_cos _).2, h1, damping, unitG, show Real.exp (2*x) = Real.exp x ^ 2 by rw [two_mul, Real.exp_add, sq]]
    ring_nf
  have hab (y : ℝ) : g |y| = g y := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
    · simp [g, unitG, abs_of_nonpos hy, Real.cos_neg]
  have h := integral_comp_abs (f := g)
  simp_rw [hab, ← integral_comp_exp] at h
  rw [← he, h, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only [g, damping, wave, unitG]
  rw [smul_eq_mul, Real.exp_add, show Real.exp (2*u) = Real.exp u ^ 2 by
    rw [two_mul, Real.exp_add, sq]]
  ring_nf

set_option maxHeartbeats 800000 in
private lemma reflected {s : ℂ} (hl : -1 < s.re) (hr : s.re < 0) :
    (Complex.Gammaℝ (1-s) / 2) * (∫ x : ℝ, row s x) = Complex.Gammaℝ s / 2 := by
  have hpos : 0 < (1-s).re := by simp; linarith
  have hg := integrable_gaussian hpos
  have hi := integrable_row hl hr
  have hm : Continuous (fun p : ℝ × ℝ => gaussian (1-s) p.1 * row s (p.1+p.2)) := by
    unfold gaussian row damping wave
    fun_prop
  have hp : Integrable (Function.uncurry fun u x : ℝ => gaussian (1-s) u * row s (u+x))
      (volume.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact ae_of_all _ fun u => (hi.comp_add_left u).const_mul (gaussian (1-s) u)
    · change Integrable (fun u : ℝ => ∫ x : ℝ, ‖gaussian (1-s) u * row s (u+x)‖)
      simp_rw [norm_mul, integral_const_mul, integral_add_left_eq_self (fun x => ‖row s x‖)]
      exact hg.norm.mul_const _
  have he (x : ℝ) : (∫ u : ℝ, gaussian (1-s) u * row s (u+x)) = subtracted s x := by
    have e (u : ℝ) : gaussian (1-s) u * row s (u+x) =
        Complex.exp (s*x) * ((Real.exp u * damping u * wave (u+x) : ℝ) : ℂ) := by
      rw [gaussian, row, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp,
        Complex.ofReal_add]
      have e' : Complex.exp ((1-s)*u) * Complex.exp (s*(u+x)) =
          Complex.exp (s*x) * Complex.exp u := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        ring
      linear_combination (damping u : ℂ) * (wave (u+x) : ℂ) * e'
    simp_rw [e, integral_const_mul, integral_complex_ofReal, g_wave, Complex.ofReal_sub,
      Complex.ofReal_one, subtracted]
  have hh := integral_integral_swap hp
  simp_rw [he, integral_const_mul, integral_add_left_eq_self (row s), integral_mul_const,
    GridStability.Axis.integral_gaussian hpos, integral_subtracted (by linarith : 0 < s.re + 2) hr] at hh
  exact hh

theorem wave_factor {s : ℂ} (hs : s.re = -1/4) :
    (∫ v : ℝ, row s v) * riemannZeta s = riemannZeta (1-s) := by
  have hpos : 0 < (1-s).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  have hne := Complex.Gammaℝ_ne_zero_of_re_pos hpos
  have h0 : s ≠ 0 := by intro he; norm_num [he] at hs
  have h1 : 1-s ≠ 0 := Complex.ne_zero_of_re_pos hpos
  have h := reflected (s := s) (by linarith) (by linarith)
  have hx : Complex.Gammaℝ s * riemannZeta s = Complex.Gammaℝ (1-s) * riemannZeta (1-s) := by
    rw [riemannZeta_def_of_ne_zero h0, riemannZeta_def_of_ne_zero h1,
      completedRiemannZeta_one_sub]
    have h2 : Complex.Gammaℝ s ≠ 0 := by
      have h3 := Complex.Gammaℝ_ne_zero_of_re_pos
        (show 0 < (s+2).re by norm_num; linarith)
      rw [Complex.Gammaℝ_add_two h0] at h3
      exact fun hz => h3 (by simp [hz])
    field_simp
  apply mul_left_cancel₀ hne
  linear_combination 2 * riemannZeta s * h + hx

end OneSide
