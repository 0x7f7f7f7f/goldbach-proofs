import Mathlib
import Conjectures.Goldbach.RoughShiftExceptionalSet.Window

/-
以下辅助引理节选并改编自研究台官方证明仓库。
来源 https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/f2c997a61645ec38b09bbebaa1357c0f20103dbd/lean
原模块 Conjectures.Goldbach.FrontierSqrtModulusArcBand。许可证 Apache-2.0，见仓库根目录 LICENSE。
仅保留例外集证明所需声明。复用已验证的等差数列误差，分离命名空间，调整辅助引理的可见性和名称。
-/

namespace RoughShiftExceptionalLibrary

namespace SqrtBandGRH
open MeasureTheory Filter

/-- GRH for Dirichlet L-functions in the form used by the verified medium-zones module. -/
theorem grh : Goldbach.GRH := fun q _ χ s h1 h2 h3 => LFunction_eq_zero_re q χ s h1 h2 h3



/-- Sharp twisted Chebyshev sum minus its main term. -/
noncomputable def errTw {q : ℕ} (χ : DirichletCharacter ℂ q) (y : ℝ) : ℂ :=
  (∑ k ∈ Finset.range (⌊y⌋₊ + 1), GoldbachSmoothing.twistedCoefficient χ k) -
    Goldbach.principalFlag χ * (y : ℂ)

/-- Smoothed twisted Chebyshev sum minus its main term, relative smoothing width `η`. -/
noncomputable def smErr {q : ℕ} (χ : DirichletCharacter ℂ q) (η x : ℝ) : ℂ :=
  (∑' k : ℕ, GoldbachSmoothing.twistedCoefficient χ k * GoldbachSmoothing.cutoff x (η * x) k) -
    Goldbach.principalFlag χ * GoldbachSmoothing.kernel x (η * x) 1

/-- The function on the line of real part `σ` whose Fourier integral is the multiplicative
difference of the smoothed error. -/
noncomputable def lineG {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ η θ t : ℝ) : ℂ :=
  Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I) *
    GoldbachSmoothing.kernel 1 η ((σ : ℂ) + (t : ℂ) * Complex.I) *
    (1 - ((1 - θ : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I))

/-- Fourier integral with the plain exponential. -/
noncomputable def fourierLine (G : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ t : ℝ, G t * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))

/-- Gaussian kernel, the Fourier integral of `exp (-(ε u^2))`. -/
noncomputable def gaussK (ε s : ℝ) : ℝ := Real.sqrt (Real.pi / ε) * Real.exp (-(s ^ 2) / (4 * ε))

/-- Convolution with the Gaussian kernel. -/
noncomputable def gaussSmooth (G : ℝ → ℂ) (ε t : ℝ) : ℂ :=
  ∫ r : ℝ, G r * ((gaussK ε (t - r) : ℝ) : ℂ)

open Classical in
/-- Character-twisted window sum minus its main term. -/
noncomputable def winErr {q : ℕ} (w : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (I : Finset ℕ) : ℂ :=
  (∑ k ∈ I, w k * χ (k : ZMod q)) - (if χ = 1 then (I.card : ℂ) else 0)






theorem contourLog_line_continuous {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ : ℝ)
    (hσ : 1 / 2 < σ) (hσ1 : σ < 1) :
    Continuous (fun t : ℝ => Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  let z (t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hcz : Continuous z := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hzr (t : ℝ) : (z t).re = σ := by
    simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  have hnz (t : ℝ) : Goldbach.regularizedL χ (z t) ≠ 0 := by
    intro hz
    have h := Goldbach.regularizedL_zero_line χ grh (by rw [hzr]; linarith) hz
    rw [hzr] at h
    linarith
  have ho (t : ℝ) : z t - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have hh := congrArg Complex.re h
    rw [hzr, Complex.one_re] at hh
    linarith
  apply continuous_iff_continuousAt.mpr
  intro t
  have hF : AnalyticAt ℂ (Goldbach.regularizedL χ) (z t) :=
    Goldbach.analytic_regularizedL χ (z t) (Set.mem_univ _)
  have hLog : AnalyticAt ℂ (logDeriv (Goldbach.regularizedL χ)) (z t) := by
    simpa only [logDeriv, Pi.div_apply] using hF.deriv.div hF (hnz t)
  have hDen : AnalyticAt ℂ (fun w : ℂ => w - 1) (z t) := analyticAt_id.sub analyticAt_const
  have hFlag : AnalyticAt ℂ (fun _ : ℂ => Goldbach.principalFlag χ) (z t) := analyticAt_const
  have hPole : AnalyticAt ℂ (fun w : ℂ => Goldbach.principalFlag χ / (w - 1)) (z t) :=
    hFlag.div hDen (ho t)
  have hContour : AnalyticAt ℂ (Goldbach.contourLog χ) (z t) := hLog.neg.add hPole
  exact hContour.continuousAt.comp (hcz.continuousAt : ContinuousAt z t)

theorem contourLog_strip_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ₀ σ t : ℝ),
      1 / 2 < σ₀ → σ₀ ≤ σ → σ ≤ 2 → (σ ≤ 3 / 4 ∨ 1 ≤ |t|) →
      ‖Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * Goldbach.logHeight q t / (σ₀ - 1 / 2) := by
  obtain ⟨C, hC, hLog⟩ := Goldbach.uniform_dirichlet_log_control
  refine ⟨5 / 2 * C + 6, by positivity, ?_⟩
  intro q _ χ σ₀ σ t h0 h1 h2 h3
  let z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hzr : z.re = σ := by simp [z]
  have hzi : z.im = t := by simp [z]
  have hd : 0 < σ₀ - 1 / 2 := by linarith
  have hDist (ρ : ℂ) (hρ : 0 < ρ.re) (hZ : Goldbach.regularizedL χ ρ = 0) :
      σ₀ - 1 / 2 ≤ ‖z - ρ‖ := by
    have h := Complex.re_le_norm (z - ρ)
    rw [Complex.sub_re, Goldbach.regularizedL_zero_line χ grh hρ hZ, hzr] at h
    linarith
  have hld := hLog q χ σ t (σ₀ - 1 / 2) ⟨by linarith, h2⟩ hd hDist
  have hFlag : ‖Goldbach.principalFlag χ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [Goldbach.principalFlag, hχ]
  have hPole : (1 / 4 : ℝ) ≤ ‖z - 1‖ := by
    rcases h3 with h | h
    · have h' := Complex.re_le_norm (1 - z)
      rw [Complex.sub_re, Complex.one_re, hzr, norm_sub_rev] at h'
      linarith
    · have h' := Complex.abs_im_le_norm (z - 1)
      rw [Complex.sub_im, Complex.one_im, hzi, sub_zero] at h'
      linarith
  have hpd : ‖Goldbach.principalFlag χ / (z - 1)‖ ≤ 4 := by
    rw [norm_div, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg (Goldbach.principalFlag χ)]
  have hl := Goldbach.logHeight_ge_one q t
  have hinv : 1 + (σ₀ - 1 / 2)⁻¹ ≤ (5 / 2) / (σ₀ - 1 / 2) := by
    rw [le_div_iff₀ hd, add_mul, inv_mul_cancel₀ hd.ne']
    linarith
  have h4 : (4 : ℝ) ≤ 6 * Goldbach.logHeight q t / (σ₀ - 1 / 2) := by
    rw [le_div_iff₀ hd]
    linarith
  calc
    _ ≤ ‖logDeriv (Goldbach.regularizedL χ) z‖ + ‖Goldbach.principalFlag χ / (z - 1)‖ := by
      simpa only [Goldbach.contourLog, norm_neg, z] using
        norm_add_le (-logDeriv (Goldbach.regularizedL χ) z) (Goldbach.principalFlag χ / (z - 1))
    _ ≤ C * Goldbach.logHeight q t * (1 + (σ₀ - 1 / 2)⁻¹) + 4 := (add_le_add hld hpd)
    _ ≤ C * Goldbach.logHeight q t * ((5 / 2) / (σ₀ - 1 / 2)) +
        6 * Goldbach.logHeight q t / (σ₀ - 1 / 2) := (add_le_add
          (mul_le_mul_of_nonneg_left hinv (mul_nonneg hC.le (zero_le_one.trans hl))) h4)
    _ = _ := by ring

theorem line_integrand_integrable_aux1 (q : ℕ) [NeZero q] (t : ℝ) :
    Goldbach.logHeight q t ≤
      2 * (32 * (q : ℝ) ^ 2) ^ (1 / 4 : ℝ) * (1 + t ^ 2) ^ (1 / 4 : ℝ) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h1 : (2 + |t|) ^ 2 ≤ 8 * (1 + t ^ 2) := by
    nlinarith [sq_nonneg (|t| - 2), sq_abs t, sq_nonneg t]
  have hu : 0 < 2 * (q : ℝ) * (2 + |t|) := by positivity
  have h2 : (2 * (q : ℝ) * (2 + |t|)) ^ 2 ≤ 32 * (q : ℝ) ^ 2 * (1 + t ^ 2) := by
    calc (2 * (q : ℝ) * (2 + |t|)) ^ 2 = 4 * (q : ℝ) ^ 2 * (2 + |t|) ^ 2 := by ring
      _ ≤ 4 * (q : ℝ) ^ 2 * (8 * (1 + t ^ 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have h3 := Real.log_le_log (pow_pos hu 2) h2
  rw [Real.log_pow] at h3
  have h4 := Real.log_le_rpow_div (x := 32 * (q : ℝ) ^ 2 * (1 + t ^ 2)) (ε := 1 / 4)
    (by positivity) (by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity)] at h4
  have h5 : (32 * (q : ℝ) ^ 2) ^ (1 / 4 : ℝ) * (1 + t ^ 2) ^ (1 / 4 : ℝ) / (1 / 4) =
      4 * ((32 * (q : ℝ) ^ 2) ^ (1 / 4 : ℝ) * (1 + t ^ 2) ^ (1 / 4 : ℝ)) := by ring
  rw [h5] at h4
  unfold Goldbach.logHeight
  push_cast at h3
  linarith

theorem line_integrand_integrable_aux2 (x h σ t : ℝ) (hx : 0 < x) (hh : 0 < h)
    (hσ : 1 / 2 < σ) :
    ‖GoldbachSmoothing.kernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      4 * ((x + h) ^ (σ + 1) + x ^ (σ + 1)) / (h * (1 + t ^ 2)) := by
  have hA : 0 ≤ (x + h) ^ (σ + 1) + x ^ (σ + 1) := by positivity
  have hzRe : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
  have hzIm : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  have hz2 : ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = σ ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hzRe, hzIm]
    ring
  have hz3 : ‖(σ : ℂ) + (t : ℂ) * Complex.I + 1‖ ^ 2 = (σ + 1) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero,
      hzRe, hzIm]
    ring
  have hn : ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I + 1‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hz2, hz3]
    nlinarith
  have hs : (1 + t ^ 2) / 4 ≤ σ ^ 2 + t ^ 2 := by
    nlinarith [sq_nonneg t, mul_pos (sub_pos.mpr hσ) (sub_pos.mpr hσ)]
  have hden : h * (1 + t ^ 2) / 4 ≤
      h * ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ * ‖(σ : ℂ) + (t : ℂ) * Complex.I + 1‖ := by
    calc h * (1 + t ^ 2) / 4 = h * ((1 + t ^ 2) / 4) := by ring
      _ ≤ h * (σ ^ 2 + t ^ 2) := mul_le_mul_of_nonneg_left hs hh.le
      _ = h * (‖(σ : ℂ) + (t : ℂ) * Complex.I‖ * ‖(σ : ℂ) + (t : ℂ) * Complex.I‖) := by
        rw [← hz2, pow_two]
      _ ≤ h * (‖(σ : ℂ) + (t : ℂ) * Complex.I‖ * ‖(σ : ℂ) + (t : ℂ) * Complex.I + 1‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn (norm_nonneg _)) hh.le
      _ = _ := by ring
  have hk := GoldbachSmoothing.norm_kernel_le_tail hx hh (s := (σ : ℂ) + (t : ℂ) * Complex.I)
  rw [hzRe] at hk
  calc _ ≤ _ := hk
    _ ≤ ((x + h) ^ (σ + 1) + x ^ (σ + 1)) / (h * (1 + t ^ 2) / 4) :=
      div_le_div_of_nonneg_left hA (by positivity) hden
    _ = _ := by field_simp

theorem line_integrand_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ x h : ℝ)
    (hσ : 1 / 2 < σ) (hσ1 : σ ≤ 3 / 4) (hx : 0 < x) (hh : 0 < h) :
    Integrable (fun t : ℝ => Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I) *
      GoldbachSmoothing.kernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  obtain ⟨C, hC, hb⟩ := contourLog_strip_bound
  have hd : 0 < σ - 1 / 2 := by linarith
  have hk : Integrable (fun t : ℝ =>
      GoldbachSmoothing.kernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    GoldbachSmoothing.kernel_verticalIntegrable hx hh (by linarith)
  have hdom := (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 3 / 2)
    (by rw [Module.finrank_self]; norm_num)).const_mul
    (C / (σ - 1 / 2) * (2 * (32 * (q : ℝ) ^ 2) ^ (1 / 4 : ℝ)) *
      (4 * ((x + h) ^ (σ + 1) + x ^ (σ + 1)) / h))
  refine hdom.mono' ((contourLog_line_continuous χ σ hσ (by linarith)).aestronglyMeasurable.mul
    hk.aestronglyMeasurable) (Eventually.of_forall fun t => ?_)
  have hw : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have hpw : ((1 : ℝ) + ‖t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) =
      (1 + t ^ 2) ^ (1 / 4 : ℝ) / (1 + t ^ 2) := by
    rw [Real.norm_eq_abs, sq_abs, show (-(3 / 2 : ℝ) / 2) = 1 / 4 - 1 by norm_num,
      Real.rpow_sub hw, Real.rpow_one]
  have hc := hb q χ σ σ t hσ le_rfl (by linarith) (Or.inl hσ1)
  have hl := line_integrand_integrable_aux1 q t
  have hkb := line_integrand_integrable_aux2 x h σ t hx hh hσ
  have hA : 0 ≤ (x + h) ^ (σ + 1) + x ^ (σ + 1) := by positivity
  rw [norm_mul, hpw]
  calc ‖Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
        ‖GoldbachSmoothing.kernel x h ((σ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ (C * (2 * (32 * (q : ℝ) ^ 2) ^ (1 / 4 : ℝ) * (1 + t ^ 2) ^ (1 / 4 : ℝ)) /
          (σ - 1 / 2)) * (4 * ((x + h) ^ (σ + 1) + x ^ (σ + 1)) / (h * (1 + t ^ 2))) := by
        refine mul_le_mul (hc.trans ?_) hkb (norm_nonneg _) (by positivity)
        gcongr
    _ = _ := by field_simp

theorem smoothed_contour_identity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ x h : ℝ)
    (hσ : 1 / 2 < σ) (hσ1 : σ ≤ 3 / 4) (hx : 2 ≤ x) (hh : 0 < h) :
    (∑' k : ℕ, GoldbachSmoothing.twistedCoefficient χ k * GoldbachSmoothing.cutoff x h k) -
        Goldbach.principalFlag χ * GoldbachSmoothing.kernel x h 1 =
      (1 / (2 * Real.pi)) • ∫ t : ℝ, Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I) *
        GoldbachSmoothing.kernel x h ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  classical
  obtain ⟨C, hC, hB⟩ := contourLog_strip_bound
  have hx0 : 0 < x := by linarith
  have hd0 : 0 < σ - 1 / 2 := by linarith
  have hq : 1 ≤ (q : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  let K := GoldbachSmoothing.kernel x h
  let F := Goldbach.regularizedL χ
  let δ := Goldbach.principalFlag χ
  let G (z : ℂ) : ℂ := Goldbach.contourLog χ z * K z
  let left (t : ℝ) : ℂ := G ((σ : ℂ) + (t : ℂ) * Complex.I)
  let right (t : ℝ) : ℂ :=
    (-logDeriv (DirichletCharacter.LFunction χ) (2 + (t : ℂ) * Complex.I)) *
      K (2 + (t : ℂ) * Complex.I)
  let horizontal (u : ℝ) : ℂ := ∫ s : ℝ in σ..2, G ((s : ℂ) + (u : ℂ) * Complex.I)
  let lo (n : ℕ) : ℝ := -((n : ℝ) + 1)
  let up (n : ℕ) : ℝ := (n : ℝ) + 1
  have hRight (t : ℝ) : G (2 + (t : ℂ) * Complex.I) = right t := by
    let s : ℂ := 2 + (t : ℂ) * Complex.I
    have hsr : s.re = 2 := by simp [s]
    have hne : s ≠ 1 := by
      intro hs
      have e := congrArg Complex.re hs
      rw [hsr, Complex.one_re] at e
      norm_num at e
    have hLne := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inr hne)
      (by rw [hsr]; norm_num)
    change (-logDeriv F s + δ / (s - 1)) * K s =
      (-logDeriv (DirichletCharacter.LFunction χ) s) * K s
    rw [Goldbach.logDeriv_regularizedL_eq χ hne hLne]
    ring
  have hRint : Integrable right := GoldbachSmoothing.integrable_twist_vertical χ hx0 hh
  have hLint : Integrable left := line_integrand_integrable χ σ x h hσ hσ1 hx0 hh
  have hup : Tendsto up atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  have hlo : Tendsto lo atTop atBot := tendsto_neg_atTop_atBot.comp hup
  have hup1 (n : ℕ) : 1 ≤ |up n| := by
    have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 : up n ≤ |up n| := le_abs_self _
    have h2 : up n = (n : ℝ) + 1 := rfl
    linarith
  have hlo1 (n : ℕ) : 1 ≤ |lo n| := by
    have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h1 : -lo n ≤ |lo n| := neg_le_abs _
    have h2 : lo n = -((n : ℝ) + 1) := rfl
    linarith
  have hHor (u : ℕ → ℝ) (hu1 : ∀ n, 1 ≤ |u n|) (hu : Tendsto (fun n => |u n|) atTop atTop) :
      Tendsto (fun n => horizontal (u n)) atTop (nhds 0) := by
    refine Goldbach.tendsto_horizontal_kernel_integral_zero hx hh (by linarith) hq
      (A := C / (σ - 1 / 2)) (div_pos hC hd0).le (Goldbach.contourLog χ) u hu
      (Eventually.of_forall fun n s hs => ?_)
    have hb := hB q χ σ s (u n) hσ hs.1 hs.2 (Or.inr (hu1 n))
    have h1 := Goldbach.logHeight_ge_one q (u n)
    have h2 : Goldbach.logHeight q (u n) ≤ Goldbach.logHeight q (u n) ^ 2 := by nlinarith
    have h3 : Goldbach.logHeight q (u n) = Real.log (2 * (q : ℝ) * (2 + |u n|)) := rfl
    rw [← h3]
    calc _ ≤ C * Goldbach.logHeight q (u n) / (σ - 1 / 2) := hb
      _ = C / (σ - 1 / 2) * Goldbach.logHeight q (u n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (div_pos hC hd0).le
  have hRect (c d : ℝ) (hc : c < 0) (hd : 0 < d) : (∫ t : ℝ in c..d, right t) =
      (∫ t : ℝ in c..d, left t) + (2 * Real.pi) • (δ * K 1) +
        Complex.I * (horizontal c - horizontal d) := by
    have hFa : AnalyticOnNhd ℂ F (Complex.reProdIm (Set.Icc σ 2) (Set.Icc c d)) :=
      (Goldbach.analytic_regularizedL χ).mono (Set.subset_univ _)
    have hKa : AnalyticOnNhd ℂ K (Complex.reProdIm (Set.Icc σ 2) (Set.Icc c d)) := by
      refine (GoldbachSmoothing.kernel_analytic hx0 hh).mono ?_
      intro z hz
      exact (by linarith : (0 : ℝ) < σ).trans_le hz.1.1
    have hr := Goldbach.rectBoundaryIntegral_neg_logDeriv_add_pole_mul F K ∅ δ
      (by linarith) (by norm_num) hc hd hFa hKa
      (fun z hz => ⟨fun hz0 => by
        have hre : σ ≤ z.re := hz.1.1
        have h12 := Goldbach.regularizedL_zero_line χ grh (by linarith) hz0
        linarith, fun hz0 => absurd hz0 (Finset.notMem_empty z)⟩)
      (fun z hz => absurd hz (Finset.notMem_empty z))
      (fun z _ => Goldbach.regularizedL_analyticOrder_ne_top χ z)
      (Goldbach.regularizedL_ne_zero_at_one χ)
    have hr' := Goldbach.right_vertical_integral_of_rect hr
    change (∫ t : ℝ in c..d, G (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) = _ at hr'
    have hI : (∫ t : ℝ in c..d, G (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
        ∫ t : ℝ in c..d, right t := by
      simp only [Complex.ofReal_ofNat, hRight]
    rw [hI] at hr'
    simpa only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, left, horizontal,
      Finset.sum_empty, sub_zero, G, Goldbach.contourLog] using hr'
  have hR := intervalIntegral_tendsto_integral hRint hlo hup
  have hL := intervalIntegral_tendsto_integral hLint hlo hup
  have hErr : Tendsto (fun n : ℕ => Complex.I * (horizontal (lo n) - horizontal (up n))) atTop
      (nhds 0) := by
    simpa only [sub_zero, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => Complex.I) atTop (nhds Complex.I)).mul
        ((hHor lo hlo1 (tendsto_abs_atBot_atTop.comp hlo)).sub
          (hHor up hup1 (tendsto_abs_atTop_atTop.comp hup)))
  have hlim : Tendsto (fun n : ℕ => (∫ t : ℝ in lo n..up n, left t) +
      (2 * Real.pi) • (δ * K 1) + Complex.I * (horizontal (lo n) - horizontal (up n))) atTop
      (nhds ((∫ t : ℝ, left t) + (2 * Real.pi) • (δ * K 1) + 0)) :=
    (hL.add tendsto_const_nhds).add hErr
  have hlo0 (n : ℕ) : lo n < 0 := by
    have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h2 : lo n = -((n : ℝ) + 1) := rfl
    linarith
  have hup0 (n : ℕ) : 0 < up n := by
    have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have h2 : up n = (n : ℝ) + 1 := rfl
    linarith
  have hEq : (∫ t : ℝ, right t) = (∫ t : ℝ, left t) + (2 * Real.pi) • (δ * K 1) + 0 :=
    tendsto_nhds_unique (hR.congr fun n => hRect (lo n) (up n) (hlo0 n) (hup0 n)) hlim
  rw [GoldbachSmoothing.smoothed_twist_eq_vertical χ hx0 hh]
  change (1 / (2 * Real.pi)) • (∫ t : ℝ, right t) - δ * K 1 =
    (1 / (2 * Real.pi)) • ∫ t : ℝ, left t
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [hEq, add_zero, smul_add, smul_smul, one_div_mul_cancel hpi, one_smul, add_sub_cancel_right]

theorem kernel_scale (x η : ℝ) (hx : 0 < x) (hη : 0 < η) (s : ℂ) :
    GoldbachSmoothing.kernel x (η * x) s = (x : ℂ) ^ s * GoldbachSmoothing.kernel 1 η s := by
  unfold GoldbachSmoothing.kernel
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have h1 : ((x + η * x : ℝ) : ℂ) ^ (s + 1) =
      (x : ℂ) ^ (s + 1) * ((1 + η : ℝ) : ℂ) ^ (s + 1) := by
    rw [show x + η * x = x * (1 + η) by ring, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hx.le (by positivity)]
  have h2 : (x : ℂ) ^ (s + 1) = (x : ℂ) ^ s * (x : ℂ) := by
    rw [Complex.cpow_add _ _ hx0, Complex.cpow_one]
  rw [h1, h2]
  simp only [Complex.ofReal_one, Complex.one_cpow, Complex.ofReal_mul]
  by_cases hs : s = 0
  · subst hs; simp
  by_cases hs1 : s + 1 = 0
  · simp [hs1]
  have hη0 : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
  field_simp

theorem lineG_continuous {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ η θ : ℝ)
    (hσ : 1 / 2 < σ) (hσ1 : σ ≤ 3 / 4) (hη : 0 < η) (hθ : 0 < θ) (hθ1 : θ < 1) :
    Continuous (lineG χ σ η θ) := by
  have _ := hθ
  have hz : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have h1 := contourLog_line_continuous χ σ hσ (by linarith)
  have h2 : Continuous (fun t : ℝ =>
      GoldbachSmoothing.kernel 1 η ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    have ha := (GoldbachSmoothing.kernel_analytic (x := 1) (h := η) one_pos hη).continuousOn
    refine ha.comp_continuous hz (fun t => ?_)
    have hr : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
    show 0 < ((σ : ℂ) + (t : ℂ) * Complex.I).re
    rw [hr]
    linarith
  have hb : ((1 - θ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have h3 : Continuous (fun t : ℝ =>
      (1 : ℂ) - ((1 - θ : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
    simp_rw [Complex.cpow_def_of_ne_zero hb]
    exact continuous_const.sub (continuous_const.mul hz).cexp
  exact ((h1.mul h2).mul h3).congr (fun t => rfl)

theorem lineG_integrable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ η θ : ℝ)
    (hσ : 1 / 2 < σ) (hσ1 : σ ≤ 3 / 4) (hη : 0 < η) (hθ : 0 < θ) (hθ1 : θ < 1) :
    Integrable (lineG χ σ η θ) := by
  have h1 : (0 : ℝ) < 1 - θ := by linarith
  have hi := line_integrand_integrable χ σ 1 η hσ hσ1 one_pos hη
  have hs : Continuous (fun t : ℝ => (σ : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hc : Continuous (fun t : ℝ =>
      (1 : ℂ) - ((1 - θ : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_const.sub (hs.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr h1.ne')))
  have hb : ∀ t : ℝ,
      ‖(1 : ℂ) - ((1 - θ : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 2 := by
    intro t
    have h2 : ‖((1 - θ : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos h1]
      have h3 : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
      rw [h3]
      exact Real.rpow_le_one h1.le (by linarith) (by linarith)
    calc _ ≤ ‖(1 : ℂ)‖ + ‖((1 - θ : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ :=
          norm_sub_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  exact hi.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall hb)

theorem lineG_norm_le_aux1 (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2) (s : ℂ) (hs : 0 ≤ s.re) :
    ‖1 - ((1 - θ : ℝ) : ℂ) ^ s‖ ≤ 2 ∧ ‖1 - ((1 - θ : ℝ) : ℂ) ^ s‖ ≤ 4 * θ * ‖s‖ := by
  have h1 : (0 : ℝ) < 1 - θ := by linarith
  have hn : ‖((1 - θ : ℝ) : ℂ) ^ s‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos h1]
    exact Real.rpow_le_one h1.le (by linarith) hs
  have h2 : ‖1 - ((1 - θ : ℝ) : ℂ) ^ s‖ ≤ 2 := by
    have h := norm_sub_le (1 : ℂ) (((1 - θ : ℝ) : ℂ) ^ s)
    rw [norm_one] at h
    linarith
  refine ⟨h2, ?_⟩
  have hlog : |Real.log (1 - θ)| ≤ 2 * θ := by
    have ha : Real.log (1 - θ) ≤ 0 := Real.log_nonpos h1.le (by linarith)
    have hb := Real.one_sub_inv_le_log_of_pos h1
    have hc : (1 - θ)⁻¹ ≤ 1 + 2 * θ := by
      rw [inv_le_iff_one_le_mul₀ h1]
      nlinarith [mul_nonneg hθ.le (sub_nonneg.mpr hθ1)]
    rw [abs_of_nonpos ha]
    linarith
  have hcp : ((1 - θ : ℝ) : ℂ) ^ s = Complex.exp (((Real.log (1 - θ) : ℝ) : ℂ) * s) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr h1.ne'), Complex.ofReal_log h1.le]
  have hwn : ‖((Real.log (1 - θ) : ℝ) : ℂ) * s‖ ≤ 2 * θ * ‖s‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hlog (norm_nonneg _)
  by_cases hw1 : ‖((Real.log (1 - θ) : ℝ) : ℂ) * s‖ ≤ 1
  · have h3 := Complex.norm_exp_sub_one_le hw1
    rw [hcp, norm_sub_rev]
    linarith
  · rw [not_le] at hw1
    linarith

theorem lineG_norm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ η θ t : ℝ),
      1 / 2 < σ → σ ≤ 3 / 4 → 0 < η → η ≤ 1 → 0 < θ → θ ≤ 1 / 2 →
      ‖lineG χ σ η θ t‖ ≤
        C * Goldbach.logHeight q t / (σ - 1 / 2) * (θ / (1 + θ * |t|)) := by
  obtain ⟨C0, hC0, hb⟩ := contourLog_strip_bound
  refine ⟨16 * C0, by positivity, ?_⟩
  intro q _ χ σ η θ t hσ hσ1 hη hη1 hθ hθ1
  have hd : 0 < σ - 1 / 2 := by linarith
  have hL := Goldbach.logHeight_ge_one q t
  have h1 := hb q χ σ σ t hσ le_rfl (by linarith) (Or.inl hσ1)
  unfold lineG
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = (σ : ℂ) + (t : ℂ) * Complex.I := ⟨_, rfl⟩
  rw [← hs] at h1 ⊢
  have hre : s.re = σ := by simp [hs]
  have him : s.im = t := by simp [hs]
  have hsσ : σ ≤ ‖s‖ := by
    have h := Complex.abs_re_le_norm s
    rw [hre] at h
    exact (le_abs_self σ).trans h
  have hst : |t| ≤ ‖s‖ := by
    have h := Complex.abs_im_le_norm s
    rwa [him] at h
  have hs0 : 0 < ‖s‖ := by linarith
  have h2 : ‖GoldbachSmoothing.kernel 1 η s‖ ≤ 2 / ‖s‖ := by
    have h := GoldbachSmoothing.norm_kernel_le (x := 1) (h := η) one_pos hη (s := s)
      (by rw [hre]; linarith)
    rw [hre] at h
    refine h.trans (div_le_div_of_nonneg_right ?_ hs0.le)
    calc (1 + η) ^ σ ≤ (1 + η) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = 1 + η := Real.rpow_one _
      _ ≤ 2 := by linarith
  obtain ⟨h3, h4⟩ := lineG_norm_le_aux1 θ hθ hθ1 s (by rw [hre]; linarith)
  have hθt : 0 ≤ θ * |t| := mul_nonneg hθ.le (abs_nonneg t)
  have hden : 0 < 1 + θ * |t| := by linarith
  have h5 : ‖GoldbachSmoothing.kernel 1 η s‖ * ‖1 - ((1 - θ : ℝ) : ℂ) ^ s‖ ≤
      16 * (θ / (1 + θ * |t|)) := by
    by_cases hc : θ * |t| ≤ 1
    · calc _ ≤ 2 / ‖s‖ * (4 * θ * ‖s‖) :=
            mul_le_mul h2 h4 (norm_nonneg _) (div_nonneg (by norm_num) hs0.le)
        _ = 8 * θ := by
            rw [div_mul_eq_mul_div, div_eq_iff hs0.ne']
            ring
        _ ≤ 16 * (θ / (1 + θ * |t|)) := by
            rw [← mul_div_assoc, le_div_iff₀ hden]
            nlinarith [mul_nonneg hθ.le (sub_nonneg.mpr hc)]
    · rw [not_le] at hc
      have ht0 : 0 < |t| := by
        rcases (abs_nonneg t).lt_or_eq with h | h
        · exact h
        · rw [← h] at hc
          linarith
      calc _ ≤ 2 / ‖s‖ * 2 :=
            mul_le_mul h2 h3 (norm_nonneg _) (div_nonneg (by norm_num) hs0.le)
        _ ≤ 2 / |t| * 2 :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) ht0 hst)
              (by norm_num)
        _ = 4 / |t| := by ring
        _ ≤ 16 * (θ / (1 + θ * |t|)) := by
            rw [← mul_div_assoc, div_le_div_iff₀ ht0 hden]
            nlinarith
  have hA : 0 ≤ C0 * Goldbach.logHeight q t / (σ - 1 / 2) :=
    div_nonneg (mul_nonneg hC0.le (by linarith)) hd.le
  rw [norm_mul, norm_mul, mul_assoc]
  calc _ ≤ (C0 * Goldbach.logHeight q t / (σ - 1 / 2)) * (16 * (θ / (1 + θ * |t|))) :=
        mul_le_mul h1 h5 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hA
    _ = _ := by ring

theorem logHeight_weight_integral_aux1 (y : ℝ) (hy : 0 ≤ y) :
    ∃ a : ℝ, 1 ≤ a ∧ a ^ 4 = 1 + y ∧ 1 + Real.log (1 + y) ≤ 4 * a := by
  have h1 : (1 : ℝ) ≤ (1 + y) ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
  have h4 : ((1 + y) ^ ((1 : ℝ) / 4)) ^ 4 = 1 + y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (1 + y) ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
  rw [← ha] at h1 h4
  refine ⟨a, h1, h4, ?_⟩
  have h := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos h1)
  rw [← h4, Real.log_pow]
  push_cast
  linarith

theorem logHeight_weight_integral_aux2 (q : ℕ) [NeZero q] (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 2)
    (t : ℝ) :
    (Goldbach.logHeight q t * (θ / (1 + θ * |t|))) ^ 2 ≤
      16 * (Real.log (4 * (q : ℝ) / θ)) ^ 2 * θ ^ 2 *
        (1 + ‖θ * t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) := by
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hq0 : (0 : ℝ) < q := by linarith
  have hy : 0 ≤ θ * |t| := by positivity
  obtain ⟨a, ha1, ha4, hal⟩ := logHeight_weight_integral_aux1 (θ * |t|) hy
  have ha : 0 < a := by linarith
  have hQ : (8 : ℝ) ≤ 4 * (q : ℝ) / θ := by
    rw [le_div_iff₀ hθ]; linarith
  have hL : 1 ≤ Real.log (4 * (q : ℝ) / θ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hlu : 0 ≤ Real.log (1 + θ * |t|) := Real.log_nonneg (by linarith)
  have hA1 : 1 ≤ Goldbach.logHeight q t := Goldbach.logHeight_ge_one q t
  have hA : Goldbach.logHeight q t ≤
      Real.log (4 * (q : ℝ) / θ) + Real.log (1 + θ * |t|) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    unfold Goldbach.logHeight
    apply Real.log_le_log (by positivity)
    have h1 : 4 * (q : ℝ) / θ * (1 + θ * |t|) = 4 * q / θ + 4 * q * |t| := by field_simp
    rw [h1]
    have h2 : 4 * (q : ℝ) ≤ 4 * q / θ := by
      rw [le_div_iff₀ hθ]
      nlinarith [mul_nonneg hq0.le (by linarith : (0 : ℝ) ≤ 1 / 2 - θ)]
    nlinarith [mul_nonneg hq0.le (abs_nonneg t)]
  have hA2 : Goldbach.logHeight q t ≤ Real.log (4 * (q : ℝ) / θ) * (4 * a) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.log (4 * (q : ℝ) / θ)) (sub_nonneg.2 hal),
      mul_nonneg (sub_nonneg.2 hL) hlu]
  have hw : (a ^ 6)⁻¹ ≤ (1 + ‖θ * t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) := by
    have h8 : 1 + ‖θ * t‖ ^ 2 ≤ a ^ 8 := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hθ, show a ^ 8 = (a ^ 4) ^ 2 by ring, ha4]
      nlinarith
    have h6 : (a ^ 8) ^ (-(3 / 2 : ℝ) / 2) = (a ^ 6)⁻¹ := by
      rw [← Real.rpow_natCast a 8, ← Real.rpow_mul ha.le, ← Real.rpow_natCast a 6,
        ← Real.rpow_neg ha.le]
      congr 1
      norm_num
    rw [← h6]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h8 (by norm_num)
  have hA0 : 0 ≤ Goldbach.logHeight q t := by linarith
  have hsq : Goldbach.logHeight q t ^ 2 ≤ (Real.log (4 * (q : ℝ) / θ) * (4 * a)) ^ 2 :=
    pow_le_pow_left₀ hA0 hA2 2
  have ha0 : a ≠ 0 := ha.ne'
  rw [← ha4]
  calc (Goldbach.logHeight q t * (θ / a ^ 4)) ^ 2
      = Goldbach.logHeight q t ^ 2 * (θ ^ 2 / a ^ 8) := by ring
    _ ≤ (Real.log (4 * (q : ℝ) / θ) * (4 * a)) ^ 2 * (θ ^ 2 / a ^ 8) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = 16 * (Real.log (4 * (q : ℝ) / θ)) ^ 2 * θ ^ 2 * (a ^ 6)⁻¹ := by
        field_simp
        norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)

theorem logHeight_weight_integral :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (θ : ℝ), 0 < θ → θ ≤ 1 / 2 →
      Integrable (fun t : ℝ => (Goldbach.logHeight q t * (θ / (1 + θ * |t|))) ^ 2) ∧
      ∫ t : ℝ, (Goldbach.logHeight q t * (θ / (1 + θ * |t|))) ^ 2 ≤
        C * θ * (Real.log (4 * (q : ℝ) / θ)) ^ 2 := by
  have hg : Integrable (fun x : ℝ => ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by rw [Module.finrank_self]; norm_num)
  have hI : 0 ≤ ∫ x : ℝ, ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) :=
    integral_nonneg fun x => by positivity
  refine ⟨16 * (∫ x : ℝ, ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)) + 1, by linarith, ?_⟩
  intro q _ θ hθ hθ1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hdom : Integrable (fun t : ℝ => 16 * (Real.log (4 * (q : ℝ) / θ)) ^ 2 * θ ^ 2 *
      (1 + ‖θ * t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)) := (hg.comp_mul_left' hθ.ne').const_mul _
  have hpt := logHeight_weight_integral_aux2 q θ hθ hθ1
  have hcont : Continuous (fun t : ℝ => (Goldbach.logHeight q t * (θ / (1 + θ * |t|))) ^ 2) := by
    unfold Goldbach.logHeight
    have h1 : Continuous (fun t : ℝ => Real.log (2 * (q : ℝ) * (2 + |t|))) :=
      Continuous.log (by fun_prop) (fun t => by positivity)
    have h3 : Continuous (fun t : ℝ => 1 + θ * |t|) := by fun_prop
    have h2 : Continuous (fun t : ℝ => θ / (1 + θ * |t|)) :=
      continuous_const.div h3 (fun t => (by positivity : (0 : ℝ) < 1 + θ * |t|).ne')
    exact (h1.mul h2).pow 2
  have hint : Integrable (fun t : ℝ => (Goldbach.logHeight q t * (θ / (1 + θ * |t|))) ^ 2) := by
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt t
  have hsc : ∫ t : ℝ, (1 + ‖θ * t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) =
      |θ⁻¹| • ∫ x : ℝ, ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) :=
    MeasureTheory.Measure.integral_comp_mul_left
      (fun x : ℝ => ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)) θ
  refine ⟨hint, ?_⟩
  calc ∫ t : ℝ, (Goldbach.logHeight q t * (θ / (1 + θ * |t|))) ^ 2
      ≤ ∫ t : ℝ, 16 * (Real.log (4 * (q : ℝ) / θ)) ^ 2 * θ ^ 2 *
          (1 + ‖θ * t‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) := integral_mono hint hdom hpt
    _ = 16 * (∫ x : ℝ, ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2)) * θ *
          (Real.log (4 * (q : ℝ) / θ)) ^ 2 := by
        rw [integral_const_mul, hsc, smul_eq_mul, abs_of_pos (inv_pos.2 hθ)]
        field_simp
    _ ≤ _ := by
        nlinarith [mul_nonneg hθ.le (sq_nonneg (Real.log (4 * (q : ℝ) / θ)))]

theorem lineG_sq_integral_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (σ η θ : ℝ),
      1 / 2 < σ → σ ≤ 3 / 4 → 0 < η → η ≤ 1 → 0 < θ → θ ≤ 1 / 2 →
      Integrable (fun t : ℝ => ‖lineG χ σ η θ t‖ ^ 2) ∧
      ∫ t : ℝ, ‖lineG χ σ η θ t‖ ^ 2 ≤
        C * θ * (Real.log (4 * (q : ℝ) / θ)) ^ 2 / (σ - 1 / 2) ^ 2 := by
  obtain ⟨C1, hC1, hn⟩ := lineG_norm_le
  obtain ⟨C2, hC2, hw⟩ := logHeight_weight_integral
  refine ⟨C1 ^ 2 * C2, by positivity, ?_⟩
  intro q _ χ σ η θ hσ hσ1 hη hη1 hθ hθ1
  obtain ⟨hwi, hwb⟩ := hw q θ hθ hθ1
  have hd : 0 < σ - 1 / 2 := by linarith
  have hpt : ∀ t : ℝ, ‖lineG χ σ η θ t‖ ^ 2 ≤
      (C1 / (σ - 1 / 2)) ^ 2 * (Goldbach.logHeight q t * (θ / (1 + θ * |t|))) ^ 2 := by
    intro t
    have h := hn q χ σ η θ t hσ hσ1 hη hη1 hθ hθ1
    have h' : ‖lineG χ σ η θ t‖ ≤
        (C1 / (σ - 1 / 2)) * (Goldbach.logHeight q t * (θ / (1 + θ * |t|))) := by
      calc _ ≤ _ := h
        _ = _ := by ring
    calc _ ≤ ((C1 / (σ - 1 / 2)) * (Goldbach.logHeight q t * (θ / (1 + θ * |t|)))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h' 2
      _ = _ := by ring
  have hcont := lineG_continuous χ σ η θ hσ hσ1 hη hθ (by linarith)
  have hdom : Integrable (fun t : ℝ => (C1 / (σ - 1 / 2)) ^ 2 *
      (Goldbach.logHeight q t * (θ / (1 + θ * |t|))) ^ 2) := hwi.const_mul _
  have hint : Integrable (fun t : ℝ => ‖lineG χ σ η θ t‖ ^ 2) := by
    refine hdom.mono' (hcont.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hpt t
  refine ⟨hint, ?_⟩
  calc ∫ t : ℝ, ‖lineG χ σ η θ t‖ ^ 2
      ≤ ∫ t : ℝ, (C1 / (σ - 1 / 2)) ^ 2 *
          (Goldbach.logHeight q t * (θ / (1 + θ * |t|))) ^ 2 := integral_mono hint hdom hpt
    _ = (C1 / (σ - 1 / 2)) ^ 2 *
          ∫ t : ℝ, (Goldbach.logHeight q t * (θ / (1 + θ * |t|))) ^ 2 := integral_const_mul _ _
    _ ≤ (C1 / (σ - 1 / 2)) ^ 2 * (C2 * θ * (Real.log (4 * (q : ℝ) / θ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hwb (by positivity)
    _ = _ := by
        rw [div_pow]
        field_simp

theorem smErr_diff_eq_fourier {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (σ η θ u : ℝ)
    (hσ : 1 / 2 < σ) (hσ1 : σ ≤ 3 / 4) (hη : 0 < η) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hu : 2 ≤ (1 - θ) * Real.exp u) :
    smErr χ η (Real.exp u) - smErr χ η ((1 - θ) * Real.exp u) =
      ((1 / (2 * Real.pi) * Real.exp (σ * u) : ℝ) : ℂ) * fourierLine (lineG χ σ η θ) u := by
  have he : 0 < Real.exp u := Real.exp_pos u
  have h1 : 0 < 1 - θ := by linarith
  have hx : 0 < (1 - θ) * Real.exp u := mul_pos h1 he
  have hx2 : 2 ≤ Real.exp u := by nlinarith [mul_pos hθ he]
  have hI1 := line_integrand_integrable χ σ (Real.exp u) (η * Real.exp u) hσ hσ1 he (mul_pos hη he)
  have hI2 := line_integrand_integrable χ σ ((1 - θ) * Real.exp u) (η * ((1 - θ) * Real.exp u))
    hσ hσ1 hx (mul_pos hη hx)
  have hpt : ∀ t : ℝ, Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I) *
        GoldbachSmoothing.kernel (Real.exp u) (η * Real.exp u) ((σ : ℂ) + (t : ℂ) * Complex.I) -
      Goldbach.contourLog χ ((σ : ℂ) + (t : ℂ) * Complex.I) *
        GoldbachSmoothing.kernel ((1 - θ) * Real.exp u) (η * ((1 - θ) * Real.exp u))
          ((σ : ℂ) + (t : ℂ) * Complex.I) =
      ((Real.exp (σ * u) : ℝ) : ℂ) *
        (lineG χ σ η θ t * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) := by
    intro t
    have hc : ((Real.exp u : ℝ) : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) =
        ((Real.exp (σ * u) : ℝ) : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr he.ne'),
        ← Complex.ofReal_log he.le, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [kernel_scale _ _ he hη, kernel_scale _ _ hx hη, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg h1.le he.le, hc]
    unfold lineG
    ring
  unfold smErr
  rw [smoothed_contour_identity χ σ (Real.exp u) (η * Real.exp u) hσ hσ1 hx2 (mul_pos hη he),
    smoothed_contour_identity χ σ ((1 - θ) * Real.exp u) (η * ((1 - θ) * Real.exp u)) hσ hσ1 hu
      (mul_pos hη hx), ← smul_sub, ← integral_sub hI1 hI2]
  unfold fourierLine
  simp_rw [hpt]
  rw [integral_const_mul, Complex.real_smul]
  push_cast
  ring


theorem gauss_fourier (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    ∫ u : ℝ, Complex.exp (Complex.I * (s : ℂ) * (u : ℂ)) * ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ) =
      ((gaussK ε s : ℝ) : ℂ) := by
  have h := fourierIntegral_gaussian (b := (ε : ℂ)) (by simpa using hε) (s : ℂ)
  have hL : ∀ u : ℝ, Complex.exp (Complex.I * (s : ℂ) * (u : ℂ)) *
      ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (s : ℂ) * (u : ℂ)) * Complex.exp (-(ε : ℂ) * (u : ℂ) ^ 2) := by
    intro u
    congr 1
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  simp_rw [hL]
  rw [h]
  unfold gaussK
  have hpos : (0 : ℝ) ≤ Real.pi / ε := by positivity
  rw [Complex.ofReal_mul, Complex.ofReal_exp, Real.sqrt_eq_rpow, Complex.ofReal_cpow hpos]
  congr 1
  · push_cast
    rfl
  · congr 1
    push_cast
    ring

theorem gaussK_integral (ε : ℝ) (hε : 0 < ε) :
    Integrable (gaussK ε) ∧ ∫ s : ℝ, gaussK ε s = 2 * Real.pi := by
  have hb : (0 : ℝ) < 1 / (4 * ε) := by positivity
  have hp : (0 : ℝ) ≤ Real.pi / ε := by positivity
  have h3 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hf : gaussK ε =
      fun s : ℝ => Real.sqrt (Real.pi / ε) * Real.exp (-(1 / (4 * ε)) * s ^ 2) := by
    funext s
    simp only [gaussK]
    congr 2
    ring
  have h2 : Real.pi / ε * (Real.pi / (1 / (4 * ε))) = (2 * Real.pi) ^ 2 := by
    rw [div_div_eq_mul_div, div_one, div_mul_eq_mul_div, div_eq_iff hε.ne']
    ring
  refine ⟨?_, ?_⟩
  · rw [hf]
    exact (integrable_exp_neg_mul_sq hb).const_mul _
  · rw [hf, integral_const_mul, integral_gaussian, ← Real.sqrt_mul hp, h2, Real.sqrt_sq h3]

theorem fourierLine_norm_le (G : ℝ → ℂ) (u : ℝ) :
    ‖fourierLine G u‖ ≤ ∫ t : ℝ, ‖G t‖ := by
  have h : ∀ t : ℝ, ‖G t * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))‖ = ‖G t‖ := by
    intro t
    have e : Complex.I * (t : ℂ) * (u : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [norm_mul, e, Complex.norm_exp_ofReal_mul_I, mul_one]
  unfold fourierLine
  calc ‖∫ t : ℝ, G t * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))‖
      ≤ ∫ t : ℝ, ‖G t * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, ‖G t‖ := by simp_rw [h]

theorem fourierLine_continuous (G : ℝ → ℂ) (hG : Integrable G) :
    Continuous (fourierLine G) := by
  have hn : ∀ t u : ℝ, ‖Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))‖ = 1 := by
    intro t u
    have h : Complex.I * (t : ℂ) * (u : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hc : ∀ u : ℝ, Continuous (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) :=
    fun u => ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).cexp
  have hd : ∀ t : ℝ, Continuous (fun u : ℝ => G t * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))) :=
    fun t => continuous_const.mul (continuous_const.mul Complex.continuous_ofReal).cexp
  show Continuous (fun u : ℝ => ∫ t : ℝ, G t * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)))
  refine MeasureTheory.continuous_of_dominated (bound := fun t => ‖G t‖) (fun u => ?_) (fun u => ?_)
    hG.norm ?_
  · exact hG.aestronglyMeasurable.mul (hc u).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun t => by rw [norm_mul, hn, mul_one])
  · exact Filter.Eventually.of_forall hd

theorem gauss_inner_swap_aux1 (G : ℝ → ℂ) (ε t u : ℝ) :
    (starRingEnd ℂ) (fourierLine G u) *
        Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ) =
      ∫ r : ℝ, (starRingEnd ℂ) (G r) *
        (Complex.exp (Complex.I * ((t - r : ℝ) : ℂ) * (u : ℂ)) *
          ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ)) := by
  unfold fourierLine
  rw [← integral_conj, ← integral_mul_const, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  have e1 : (starRingEnd ℂ) (Complex.exp (Complex.I * (r : ℂ) * (u : ℂ))) *
      Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) =
      Complex.exp (Complex.I * ((t - r : ℝ) : ℂ) * (u : ℂ)) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_sub]
    ring
  simp only [map_mul]
  rw [← e1]
  ring

theorem gauss_inner_swap_aux2 (G : ℝ → ℂ) (hG : Integrable G) (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    Integrable (Function.uncurry (fun (u r : ℝ) => (starRingEnd ℂ) (G r) *
      (Complex.exp (Complex.I * ((t - r : ℝ) : ℂ) * (u : ℂ)) *
        ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ)))) (volume.prod volume) := by
  have h0 : Integrable (fun u : ℝ => ((Real.exp (-ε * u ^ 2) : ℝ) : ℂ)) :=
    (integrable_exp_neg_mul_sq hε).ofReal
  have hg : Integrable (fun u : ℝ => ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ)) := by
    simp only [neg_mul] at h0
    exact h0
  have hp := hg.mul_prod hG
  have e2 : ∀ a b : ℝ, ‖Complex.exp (Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
    intro a b
    rw [show Complex.I * (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have m1 : AEStronglyMeasurable (fun z : ℝ × ℝ => (starRingEnd ℂ) (G z.2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    Complex.continuous_conj.comp_aestronglyMeasurable hG.aestronglyMeasurable.comp_snd
  have m2 : Continuous (fun z : ℝ × ℝ =>
      Complex.exp (Complex.I * ((t - z.2 : ℝ) : ℂ) * (z.1 : ℂ)) *
        ((Real.exp (-(ε * z.1 ^ 2)) : ℝ) : ℂ)) := by fun_prop
  refine hp.mono ?_ (Filter.Eventually.of_forall fun z => le_of_eq ?_)
  · exact m1.mul m2.aestronglyMeasurable
  · simp only [Function.uncurry, norm_mul, Complex.norm_conj, e2, one_mul]
    ring

theorem gauss_inner_swap (G : ℝ → ℂ) (hG : Integrable G) (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    ∫ u : ℝ, (starRingEnd ℂ) (fourierLine G u) *
        Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ) =
      (starRingEnd ℂ) (gaussSmooth G ε t) := by
  have h2 : ∀ r : ℝ, ∫ u : ℝ, (starRingEnd ℂ) (G r) *
      (Complex.exp (Complex.I * ((t - r : ℝ) : ℂ) * (u : ℂ)) *
        ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ)) =
      (starRingEnd ℂ) (G r * ((gaussK ε (t - r) : ℝ) : ℂ)) := by
    intro r
    rw [integral_const_mul, gauss_fourier ε hε (t - r), map_mul, Complex.conj_ofReal]
  calc ∫ u : ℝ, (starRingEnd ℂ) (fourierLine G u) *
        Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ)
      = ∫ u : ℝ, ∫ r : ℝ, (starRingEnd ℂ) (G r) *
          (Complex.exp (Complex.I * ((t - r : ℝ) : ℂ) * (u : ℂ)) *
            ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ)) :=
        integral_congr_ae (Filter.Eventually.of_forall (gauss_inner_swap_aux1 G ε t))
    _ = ∫ r : ℝ, ∫ u : ℝ, (starRingEnd ℂ) (G r) *
          (Complex.exp (Complex.I * ((t - r : ℝ) : ℂ) * (u : ℂ)) *
            ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ)) :=
        integral_integral_swap (gauss_inner_swap_aux2 G hG ε hε t)
    _ = ∫ r : ℝ, (starRingEnd ℂ) (G r * ((gaussK ε (t - r) : ℝ) : ℂ)) :=
        integral_congr_ae (Filter.Eventually.of_forall h2)
    _ = (starRingEnd ℂ) (gaussSmooth G ε t) := by
        unfold gaussSmooth
        exact integral_conj

theorem gauss_outer_swap (G : ℝ → ℂ) (hG : Integrable G) (ε : ℝ) (hε : 0 < ε) :
    ∫ u : ℝ, ((‖fourierLine G u‖ ^ 2 * Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ) =
      ∫ t : ℝ, G t * ∫ u : ℝ, (starRingEnd ℂ) (fourierLine G u) *
        Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ) := by
  have hn : ∀ t u : ℝ, ‖Complex.exp (Complex.I * (t : ℂ) * (u : ℂ))‖ = 1 := by
    intro t u
    have h : Complex.I * (t : ℂ) * (u : ℂ) = ((t * u : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hF := fourierLine_continuous G hG
  have hint : Integrable (Function.uncurry (fun t u : ℝ => G t *
      ((starRingEnd ℂ) (fourierLine G u) * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) *
        ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ))))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
    have hdom : Integrable (fun z : ℝ × ℝ => ‖G z.1‖ *
        ((∫ t : ℝ, ‖G t‖) * Real.exp (-ε * z.2 ^ 2)))
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      hG.norm.mul_prod ((integrable_exp_neg_mul_sq hε).const_mul _)
    refine hdom.mono' ?_ ?_
    · have h1 : AEStronglyMeasurable (fun z : ℝ × ℝ => G z.1)
          ((volume : Measure ℝ).prod (volume : Measure ℝ)) := hG.aestronglyMeasurable.comp_fst
      have c1 : Continuous (fun z : ℝ × ℝ => (starRingEnd ℂ) (fourierLine G z.2)) :=
        Complex.continuous_conj.comp (hF.comp continuous_snd)
      have c2 : Continuous (fun z : ℝ × ℝ => Complex.exp (Complex.I * (z.1 : ℂ) * (z.2 : ℂ))) :=
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
          (Complex.continuous_ofReal.comp continuous_snd)).cexp
      have c3 : Continuous (fun z : ℝ × ℝ => ((Real.exp (-(ε * z.2 ^ 2)) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul (continuous_snd.pow 2)).neg)
      exact h1.mul ((c1.mul c2).mul c3).aestronglyMeasurable
    · filter_upwards with z
      show ‖G z.1 * ((starRingEnd ℂ) (fourierLine G z.2) *
          Complex.exp (Complex.I * (z.1 : ℂ) * (z.2 : ℂ)) *
          ((Real.exp (-(ε * z.2 ^ 2)) : ℝ) : ℂ))‖ ≤
        ‖G z.1‖ * ((∫ t : ℝ, ‖G t‖) * Real.exp (-ε * z.2 ^ 2))
      rw [norm_mul, norm_mul, norm_mul, hn, mul_one, Complex.norm_conj, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), neg_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (fourierLine_norm_le G z.2)
        (Real.exp_pos _).le) (norm_nonneg _)
  have hL : ∀ u : ℝ, ((‖fourierLine G u‖ ^ 2 * Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ) =
      ∫ t : ℝ, G t * ((starRingEnd ℂ) (fourierLine G u) *
        Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ)) := by
    intro u
    have h1 : ∀ t : ℝ, G t * ((starRingEnd ℂ) (fourierLine G u) *
        Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ)) =
        G t * Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) *
          ((starRingEnd ℂ) (fourierLine G u) * ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ)) := by
      intro t
      ring
    simp_rw [h1]
    rw [integral_mul_const]
    show _ = fourierLine G u * _
    rw [← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact Complex.ofReal_mul _ _
  have hR : ∀ t : ℝ, G t * ∫ u : ℝ, (starRingEnd ℂ) (fourierLine G u) *
        Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ) =
      ∫ u : ℝ, G t * ((starRingEnd ℂ) (fourierLine G u) *
        Complex.exp (Complex.I * (t : ℂ) * (u : ℂ)) * ((Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ)) :=
    fun t => (integral_const_mul _ _).symm
  simp_rw [hL, hR]
  exact (integral_integral_swap hint).symm

theorem gauss_schur_aux1 (ε : ℝ) (s : ℝ) : 0 ≤ gaussK ε s := by
  unfold gaussK; positivity

theorem gauss_schur_aux2 (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    gaussK ε s ≤ Real.sqrt (Real.pi / ε) := by
  unfold gaussK
  have h : Real.exp (-(s ^ 2) / (4 * ε)) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_div]
    have : 0 ≤ s ^ 2 / (4 * ε) := by positivity
    linarith
  calc Real.sqrt (Real.pi / ε) * Real.exp (-(s ^ 2) / (4 * ε))
      ≤ Real.sqrt (Real.pi / ε) * 1 := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
    _ = _ := mul_one _

theorem gauss_schur_aux3 (ε t : ℝ) : Continuous (fun r : ℝ => gaussK ε (t - r)) := by
  unfold gaussK; fun_prop

theorem gauss_schur_aux4 (G : ℝ → ℂ) (hG2 : Integrable (fun t : ℝ => ‖G t‖ ^ 2))
    (ε : ℝ) (hε : 0 < ε) (t : ℝ) :
    ‖G t‖ * ‖gaussSmooth G ε t‖ ≤
      Real.pi * ‖G t‖ ^ 2 + (1 / 2) * ∫ r : ℝ, ‖G r‖ ^ 2 * gaussK ε (t - r) := by
  obtain ⟨hK, hKi⟩ := gaussK_integral ε hε
  have hK0 := gauss_schur_aux1 ε
  have hKt : Integrable (fun r : ℝ => gaussK ε (t - r)) := hK.comp_sub_left t
  have hKti : ∫ r : ℝ, gaussK ε (t - r) = 2 * Real.pi := by
    rw [integral_sub_left_eq_self (gaussK ε) volume t, hKi]
  have h2 : Integrable (fun r : ℝ => ‖G r‖ ^ 2 * gaussK ε (t - r)) := by
    refine (hG2.const_mul (Real.sqrt (Real.pi / ε))).mono'
      (hG2.aestronglyMeasurable.mul (gauss_schur_aux3 ε t).aestronglyMeasurable)
      (Eventually.of_forall fun r => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hK0 _)), mul_comm]
    exact mul_le_mul_of_nonneg_right (gauss_schur_aux2 ε hε _) (by positivity)
  have h1 : ‖gaussSmooth G ε t‖ ≤ ∫ r : ℝ, ‖G r‖ * gaussK ε (t - r) := by
    unfold gaussSmooth
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hK0 _)]
  have hR : Integrable (fun r : ℝ => (1 / 2) * (‖G t‖ ^ 2 * gaussK ε (t - r)) +
      (1 / 2) * (‖G r‖ ^ 2 * gaussK ε (t - r))) :=
    ((hKt.const_mul _).const_mul _).add (h2.const_mul _)
  calc ‖G t‖ * ‖gaussSmooth G ε t‖ ≤ ‖G t‖ * ∫ r : ℝ, ‖G r‖ * gaussK ε (t - r) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = ∫ r : ℝ, ‖G t‖ * (‖G r‖ * gaussK ε (t - r)) := (integral_const_mul _ _).symm
    _ ≤ ∫ r : ℝ, ((1 / 2) * (‖G t‖ ^ 2 * gaussK ε (t - r)) +
          (1 / 2) * (‖G r‖ ^ 2 * gaussK ε (t - r))) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun r => ?_) hR
          (Eventually.of_forall fun r => ?_)
        · exact mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (hK0 _))
        · have h3 := mul_nonneg (hK0 (t - r)) (sq_nonneg (‖G t‖ - ‖G r‖))
          show ‖G t‖ * (‖G r‖ * gaussK ε (t - r)) ≤
            (1 / 2) * (‖G t‖ ^ 2 * gaussK ε (t - r)) + (1 / 2) * (‖G r‖ ^ 2 * gaussK ε (t - r))
          nlinarith
    _ = Real.pi * ‖G t‖ ^ 2 + (1 / 2) * ∫ r : ℝ, ‖G r‖ ^ 2 * gaussK ε (t - r) := by
        rw [integral_add ((hKt.const_mul _).const_mul _) (h2.const_mul _), integral_const_mul,
          integral_const_mul, integral_const_mul, hKti]
        ring

theorem gauss_schur_aux5 (f g : ℝ → ℝ) (c : ℝ) (hf : Integrable f) (hg : Integrable g)
    (hc : ∫ r : ℝ, g r = c) :
    Integrable (fun t : ℝ => ∫ r : ℝ, f r * g (t - r)) ∧
      ∫ t : ℝ, ∫ r : ℝ, f r * g (t - r) = (∫ r : ℝ, f r) * c := by
  have h := hf.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg
  simp only [ContinuousLinearMap.mul_apply'] at h
  refine ⟨h.integral_prod_left, ?_⟩
  rw [integral_integral_swap h]
  simp only [integral_const_mul, integral_sub_right_eq_self, integral_mul_const, hc]

theorem gauss_schur (G : ℝ → ℂ) (hG : Integrable G) (hG2 : Integrable (fun t : ℝ => ‖G t‖ ^ 2))
    (ε : ℝ) (hε : 0 < ε) :
    ‖∫ t : ℝ, G t * (starRingEnd ℂ) (gaussSmooth G ε t)‖ ≤
      2 * Real.pi * ∫ t : ℝ, ‖G t‖ ^ 2 := by
  have _ := hG
  obtain ⟨hK, hKi⟩ := gaussK_integral ε hε
  obtain ⟨hB, hBi⟩ := gauss_schur_aux5 (fun t : ℝ => ‖G t‖ ^ 2) (gaussK ε) (2 * Real.pi) hG2 hK hKi
  have hR : Integrable (fun t : ℝ => Real.pi * ‖G t‖ ^ 2 +
      (1 / 2) * ∫ r : ℝ, ‖G r‖ ^ 2 * gaussK ε (t - r)) :=
    (hG2.const_mul _).add (hB.const_mul _)
  calc ‖∫ t : ℝ, G t * (starRingEnd ℂ) (gaussSmooth G ε t)‖
      ≤ ∫ t : ℝ, ‖G t * (starRingEnd ℂ) (gaussSmooth G ε t)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, (Real.pi * ‖G t‖ ^ 2 +
          (1 / 2) * ∫ r : ℝ, ‖G r‖ ^ 2 * gaussK ε (t - r)) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _) hR
          (Eventually.of_forall fun t => ?_)
        have h4 := gauss_schur_aux4 G hG2 ε hε t
        rw [← Complex.norm_conj (gaussSmooth G ε t), ← norm_mul] at h4
        exact h4
    _ = 2 * Real.pi * ∫ t : ℝ, ‖G t‖ ^ 2 := by
        rw [integral_add (hG2.const_mul _) (hB.const_mul _), integral_const_mul,
          integral_const_mul, hBi]
        ring

theorem fourier_gauss_weighted_le (G : ℝ → ℂ) (hG : Integrable G)
    (hG2 : Integrable (fun t : ℝ => ‖G t‖ ^ 2)) (ε : ℝ) (hε : 0 < ε) :
    ∫ u : ℝ, ‖fourierLine G u‖ ^ 2 * Real.exp (-(ε * u ^ 2)) ≤
      2 * Real.pi * ∫ t : ℝ, ‖G t‖ ^ 2 := by
  have h1 := gauss_outer_swap G hG ε hε
  simp_rw [gauss_inner_swap G hG ε hε] at h1
  have h2 := gauss_schur G hG hG2 ε hε
  rw [← h1] at h2
  have h3 : (∫ u : ℝ, ((‖fourierLine G u‖ ^ 2 * Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ)) =
      ((∫ u : ℝ, ‖fourierLine G u‖ ^ 2 * Real.exp (-(ε * u ^ 2)) : ℝ) : ℂ) := integral_ofReal
  rw [h3, Complex.norm_real] at h2
  exact (Real.le_norm_self _).trans h2

theorem fourier_sq_interval_le (G : ℝ → ℂ) (hG : Integrable G)
    (hG2 : Integrable (fun t : ℝ => ‖G t‖ ^ 2)) (a b : ℝ) (hab : a ≤ b) :
    ∫ u in a..b, ‖fourierLine G u‖ ^ 2 ≤ 2 * Real.pi * ∫ t : ℝ, ‖G t‖ ^ 2 := by
  have hc : Continuous (fun u : ℝ => ‖fourierLine G u‖ ^ 2) :=
    (fourierLine_continuous G hG).norm.pow 2
  have hK : ∀ u : ℝ, ‖fourierLine G u‖ ^ 2 ≤ (∫ t : ℝ, ‖G t‖) ^ 2 := fun u =>
    pow_le_pow_left₀ (norm_nonneg _) (fourierLine_norm_le G u) 2
  obtain ⟨M, hMa, hMb⟩ : ∃ M : ℝ, a ^ 2 ≤ M ∧ b ^ 2 ≤ M :=
    ⟨max (a ^ 2) (b ^ 2), le_max_left _ _, le_max_right _ _⟩
  have key : ∀ ε : ℝ, 0 < ε → ∫ u in a..b, ‖fourierLine G u‖ ^ 2 ≤
      Real.exp (ε * M) * (2 * Real.pi * ∫ t : ℝ, ‖G t‖ ^ 2) := by
    intro ε hε
    have hgi : Integrable (fun u : ℝ => Real.exp (-(ε * u ^ 2))) := by
      simpa only [neg_mul] using integrable_exp_neg_mul_sq hε
    have hce : Continuous (fun u : ℝ => Real.exp (-(ε * u ^ 2))) := by fun_prop
    have hnn : ∀ u : ℝ, 0 ≤ ‖fourierLine G u‖ ^ 2 * Real.exp (-(ε * u ^ 2)) :=
      fun u => by positivity
    have hint : Integrable (fun u : ℝ => ‖fourierLine G u‖ ^ 2 * Real.exp (-(ε * u ^ 2))) :=
      Integrable.mono' (hgi.const_mul ((∫ t : ℝ, ‖G t‖) ^ 2)) (hc.mul hce).aestronglyMeasurable
        (Eventually.of_forall fun u => (Real.norm_of_nonneg (hnn u)).le.trans
          (mul_le_mul_of_nonneg_right (hK u) (Real.exp_pos _).le))
    have hpt : ∀ u ∈ Set.Ioc a b, ‖fourierLine G u‖ ^ 2 ≤
        Real.exp (ε * M) * (‖fourierLine G u‖ ^ 2 * Real.exp (-(ε * u ^ 2))) := by
      intro u hu
      have hu2 : u ^ 2 ≤ M := by
        rcases le_total 0 u with h | h
        · exact (pow_le_pow_left₀ h hu.2 2).trans hMb
        · nlinarith [mul_nonneg (sub_nonneg.2 hu.1.le) (neg_nonneg.2 (add_nonpos (hu.1.le.trans h) h))]
      have h1 : 1 ≤ Real.exp (ε * M) * Real.exp (-(ε * u ^ 2)) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      calc ‖fourierLine G u‖ ^ 2 = ‖fourierLine G u‖ ^ 2 * 1 := (mul_one _).symm
        _ ≤ ‖fourierLine G u‖ ^ 2 * (Real.exp (ε * M) * Real.exp (-(ε * u ^ 2))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
    calc ∫ u in a..b, ‖fourierLine G u‖ ^ 2
        = ∫ u in Set.Ioc a b, ‖fourierLine G u‖ ^ 2 := intervalIntegral.integral_of_le hab
      _ ≤ ∫ u in Set.Ioc a b,
            Real.exp (ε * M) * (‖fourierLine G u‖ ^ 2 * Real.exp (-(ε * u ^ 2))) :=
          setIntegral_mono_on hc.integrableOn_Ioc (hint.const_mul _).integrableOn
            measurableSet_Ioc hpt
      _ = Real.exp (ε * M) *
            ∫ u in Set.Ioc a b, ‖fourierLine G u‖ ^ 2 * Real.exp (-(ε * u ^ 2)) :=
          integral_const_mul _ _
      _ ≤ Real.exp (ε * M) * ∫ u : ℝ, ‖fourierLine G u‖ ^ 2 * Real.exp (-(ε * u ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hint (Eventually.of_forall hnn)) (Real.exp_pos _).le
      _ ≤ Real.exp (ε * M) * (2 * Real.pi * ∫ t : ℝ, ‖G t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (fourier_gauss_weighted_le G hG hG2 ε hε) (Real.exp_pos _).le
  have hlim : Tendsto (fun ε : ℝ => Real.exp (ε * M) * (2 * Real.pi * ∫ t : ℝ, ‖G t‖ ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.pi * ∫ t : ℝ, ‖G t‖ ^ 2)) := by
    have h : Tendsto (fun ε : ℝ => Real.exp (ε * M) * (2 * Real.pi * ∫ t : ℝ, ‖G t‖ ^ 2))
        (nhds 0) (nhds (Real.exp (0 * M) * (2 * Real.pi * ∫ t : ℝ, ‖G t‖ ^ 2))) :=
      Continuous.tendsto (by fun_prop) 0
    rw [zero_mul, Real.exp_zero, one_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)

end SqrtBandGRH

end RoughShiftExceptionalLibrary
