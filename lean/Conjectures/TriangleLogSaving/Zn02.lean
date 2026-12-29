import Mathlib
import Conjectures.TriangleLogSaving.Zk01.Lower
import Conjectures.TriangleLogSaving.Zk01.Repair
import Conjectures.TriangleLogSaving.Zk01.Tools
import Conjectures.TriangleLogSaving.Ze01.Convolve

noncomputable section
open MeasureTheory ZE SharpZ Filter FourierTransform Set
open scoped Real ComplexConjugate ContDiff Topology

namespace Zn02Aux

def profR (η t : ℝ) : ℝ :=
  Real.cos (π * t / 2) + η * Real.cos (3 * π * t / 2)

def prof (η t : ℝ) : ℂ := (profR η t : ℂ)

def slopR (η t : ℝ) : ℝ :=
  -Real.sin (π * t / 2) * (π / 2) - η * Real.sin (3 * π * t / 2) * (3 * π / 2)

def slop (η t : ℝ) : ℂ := (slopR η t : ℂ)

def win (g : ℝ → ℂ) : ℝ → ℂ := (Ioc (-1 : ℝ) 1).indicator g

def spec (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in Ioc (-1 : ℝ) 1, g t * Complex.exp (Complex.I * ↑x * ↑t)

def waveP (η x : ℝ) : ℂ := spec (prof η) x

def KP (η x : ℝ) : ℝ := ‖waveP η x‖ ^ 2

def rawP (η a x : ℝ) : ℝ := Real.exp (-(x ^ 2)) * KP η (a * x)

lemma ft_ae {f : ℝ → ℂ} (hi : Integrable f) (h2 : MemLp f 2) :
    ∀ᵐ x, (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) x = 𝓕 f x := by
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ))).locallyIntegrable (by norm_num))
    hc.locallyIntegrable
  intro g hg hg'
  have h₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg'.comp_left rfl
  have h₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ := h₁.toSchwartzMap h₂
  calc
    _ = Lp.toTemperedDistribution (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) φ := by simp [φ]
    _ = ∫ x, 𝓕 (⇑φ) x • f x := by
      rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
        Lp.toTemperedDistribution_apply, SchwartzMap.fourier_coe]
      exact integral_congr_ae (h2.coeFn_toLp.mono fun x hx => by simp only [hx])
    _ = ∫ x, φ x • 𝓕 f x := by
      simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner (φ.integrable (μ := volume)) hi)
    _ = _ := by simp [φ]

lemma energy (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ x, ‖u x‖ ^ 2) = ‖u‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_pow]
  have h := L2.inner_def (𝕜 := ℂ) u u
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  simpa using h.symm

lemma plancherel {f : ℝ → ℂ} (hi : Integrable f) (h2 : MemLp f 2) :
    (∫ x, ‖𝓕 f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  calc
    _ = ∫ x, ‖(𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) x‖ ^ 2 :=
      integral_congr_ae ((ft_ae hi h2).mono fun x hx => by simp only [hx])
    _ = ∫ x, ‖(h2.toLp f) x‖ ^ 2 := by rw [energy, energy, Lp.norm_fourier_eq]
    _ = _ := integral_congr_ae (h2.coeFn_toLp.mono fun x hx => by simp only [hx])

lemma win_int {g : ℝ → ℂ} (hg : Continuous g) : Integrable (win g) := by
  rw [win, integrable_indicator_iff measurableSet_Ioc]
  exact (hg.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self

lemma win_memLp {g : ℝ → ℂ} (hg : Continuous g) : MemLp (win g) 2 := by
  have hi := win_int hg
  have hs : (fun x => ‖win g x‖ ^ 2) = (Ioc (-1 : ℝ) 1).indicator (fun x => ‖g x‖ ^ 2) := by
    ext x
    by_cases hx : x ∈ Ioc (-1 : ℝ) 1 <;> simp [win, hx]
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable, hs,
    integrable_indicator_iff measurableSet_Ioc]
  exact ((hg.norm.pow 2).integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self

lemma spec_eq (g : ℝ → ℂ) (x : ℝ) :
    spec g x = 𝓕 (win g) ((-2 * π)⁻¹ * x) := by
  rw [spec, ← integral_indicator measurableSet_Ioc, Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only [win, smul_eq_mul]
  by_cases h : t ∈ Ioc (-1 : ℝ) 1
  · rw [indicator_of_mem h, indicator_of_mem h, mul_comm (g t)]
    congr 2
    rw [show -2 * π * t * ((-2 * π)⁻¹ * x) = x * t by field_simp]
    push_cast
    ring
  · simp [h]

lemma spec_cont {g : ℝ → ℂ} (hg : Continuous g) : Continuous (spec g) := by
  have h : Continuous (𝓕 (win g)) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ (win_int hg)
  exact (funext (spec_eq g)) ▸ h.comp (continuous_const.mul continuous_id')

lemma spec_energy {g : ℝ → ℂ} (hg : Continuous g) :
    (∫ x, ‖spec g x‖ ^ 2) = 2 * π * ∫ t in (-1 : ℝ)..1, ‖g t‖ ^ 2 := by
  have hi := win_int hg
  have h2 := win_memLp hg
  have hs : (fun x => ‖win g x‖ ^ 2) = (Ioc (-1 : ℝ) 1).indicator (fun x => ‖g x‖ ^ 2) := by
    ext x
    by_cases hx : x ∈ Ioc (-1 : ℝ) 1 <;> simp [win, hx]
  simp_rw [spec_eq]
  rw [Measure.integral_comp_mul_left (fun x => ‖𝓕 (win g) x‖ ^ 2),
    plancherel hi h2, hs, integral_indicator measurableSet_Ioc,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    inv_inv, neg_mul, abs_neg, abs_of_pos (by positivity), smul_eq_mul]

lemma ft_sq_int {f : ℝ → ℂ} (hi : Integrable f) (h2 : MemLp f 2) :
    Integrable (fun x => ‖𝓕 f x‖ ^ 2) := by
  have hlp : Integrable (fun x => ‖(𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) x‖ ^ 2) := by
    simpa using (Lp.memLp (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ))).integrable_norm_rpow
      (by norm_num) (by norm_num)
  exact hlp.congr ((ft_ae hi h2).mono fun x hx => by simp only [hx])

lemma polar_re (z w : ℂ) : ‖z + w‖ ^ 2 - ‖z - w‖ ^ 2 = 4 * (z * conj w).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

def shiftWin (g : ℝ → ℂ) (u t : ℝ) : ℂ := win g (t - u)

lemma shiftWin_int {g : ℝ → ℂ} (hg : Continuous g) (u : ℝ) :
    Integrable (shiftWin g u) :=
  (win_int hg).comp_sub_right u

lemma shiftWin_memLp {g : ℝ → ℂ} (hg : Continuous g) (u : ℝ) :
    MemLp (shiftWin g u) 2 := by
  have hi := shiftWin_int hg u
  have hs : Integrable (fun t => ‖win g t‖ ^ 2) := by
    have h2 := win_memLp hg
    simpa [memLp_two_iff_integrable_sq_norm (win_int hg).aestronglyMeasurable] using h2
  rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable]
  exact hs.comp_sub_right u

lemma ft_shiftWin {g : ℝ → ℂ} (hg : Continuous g) (u ξ : ℝ) :
    𝓕 (shiftWin g u) ξ = Complex.exp ((-2 * π * u * ξ : ℝ) * Complex.I) * 𝓕 (win g) ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_const_mul]
  have h := integral_sub_right_eq_self (μ := volume) (f := fun t =>
    Complex.exp ((-2 * π * (t + u) * ξ : ℝ) * Complex.I) • win g t) u
  have h1 : (fun t => Complex.exp ((-2 * π * t * ξ : ℝ) * Complex.I) • shiftWin g u t) =
      (fun t => Complex.exp ((-2 * π * ((t - u) + u) * ξ : ℝ) * Complex.I) • win g (t - u)) := by
    ext t
    simp only [shiftWin, sub_add_cancel]
  rw [h1, h]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma cont_cexp_fourier (ξ : ℝ) :
    Continuous (fun t : ℝ => Complex.exp ((-2 * π * t * ξ : ℝ) * Complex.I)) := by
  have h1 : Continuous (fun t : ℝ => (-2 * π * t * ξ : ℝ)) :=
    ((continuous_const.mul continuous_id').mul continuous_const)
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp h1).mul continuous_const)

lemma ft_add {f₁ f₂ : ℝ → ℂ} (h₁ : Integrable f₁) (h₂ : Integrable f₂) (ξ : ℝ) :
    𝓕 (fun t => f₁ t + f₂ t) ξ = 𝓕 f₁ ξ + 𝓕 f₂ ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  have hc : AEStronglyMeasurable (fun t : ℝ => Complex.exp ((-2 * π * t * ξ : ℝ) * Complex.I)) volume :=
    (cont_cexp_fourier ξ).aestronglyMeasurable
  have hi₁ : Integrable (fun t => Complex.exp ((-2 * π * t * ξ : ℝ) * Complex.I) • f₁ t) :=
    h₁.norm.mono' (hc.smul h₁.aestronglyMeasurable)
      (ae_of_all _ fun t => by simp [Complex.norm_exp])
  have hi₂ : Integrable (fun t => Complex.exp ((-2 * π * t * ξ : ℝ) * Complex.I) • f₂ t) :=
    h₂.norm.mono' (hc.smul h₂.aestronglyMeasurable)
      (ae_of_all _ fun t => by simp [Complex.norm_exp])
  rw [← integral_add hi₁ hi₂]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [smul_add]

lemma ft_sub {f₁ f₂ : ℝ → ℂ} (h₁ : Integrable f₁) (h₂ : Integrable f₂) (ξ : ℝ) :
    𝓕 (fun t => f₁ t - f₂ t) ξ = 𝓕 f₁ ξ - 𝓕 f₂ ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    Real.fourier_real_eq_integral_exp_smul]
  have hc : AEStronglyMeasurable (fun t : ℝ => Complex.exp ((-2 * π * t * ξ : ℝ) * Complex.I)) volume :=
    (cont_cexp_fourier ξ).aestronglyMeasurable
  have hi₁ : Integrable (fun t => Complex.exp ((-2 * π * t * ξ : ℝ) * Complex.I) • f₁ t) :=
    h₁.norm.mono' (hc.smul h₁.aestronglyMeasurable)
      (ae_of_all _ fun t => by simp [Complex.norm_exp])
  have hi₂ : Integrable (fun t => Complex.exp ((-2 * π * t * ξ : ℝ) * Complex.I) • f₂ t) :=
    h₂.norm.mono' (hc.smul h₂.aestronglyMeasurable)
      (ae_of_all _ fun t => by simp [Complex.norm_exp])
  rw [← integral_sub hi₁ hi₂]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only [smul_sub]

lemma spec_cos (η u : ℝ) (hu1 : 0 < u) (hu2 : u < 2) :
    (∫ x : ℝ, Real.cos (u * x) * KP η x) =
      2 * π * ∫ t in (u - 1)..1, profR η (t - u) * profR η t := by
  have hg : Continuous (prof η) := by unfold prof profR; fun_prop
  set f₁ := shiftWin (prof η) u
  set f₂ := win (prof η)
  have hi₁ : Integrable f₁ := shiftWin_int hg u
  have hi₂ : Integrable f₂ := win_int hg
  have h2₁ : MemLp f₁ 2 := shiftWin_memLp hg u
  have h2₂ : MemLp f₂ 2 := win_memLp hg
  set fp := fun t => f₁ t + f₂ t
  set fm := fun t => f₁ t - f₂ t
  have hip : Integrable fp := hi₁.add hi₂
  have him : Integrable fm := hi₁.sub hi₂
  have h2p : MemLp fp 2 := h2₁.add h2₂
  have h2m : MemLp fm 2 := h2₁.sub h2₂
  have hpol_t : (∫ t, ‖fp t‖ ^ 2 - ‖fm t‖ ^ 2) = 4 * ∫ t, (f₁ t * conj (f₂ t)).re := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => polar_re (f₁ t) (f₂ t))
  have hpol_f : (∫ ξ, ‖𝓕 fp ξ‖ ^ 2 - ‖𝓕 fm ξ‖ ^ 2) = 4 * ∫ t, (f₁ t * conj (f₂ t)).re := by
    rw [integral_sub (ft_sq_int hip h2p) (ft_sq_int him h2m),
      plancherel hip h2p, plancherel him h2m,
      ← integral_sub ((memLp_two_iff_integrable_sq_norm hip.aestronglyMeasurable).mp h2p)
        ((memLp_two_iff_integrable_sq_norm him.aestronglyMeasurable).mp h2m),
      hpol_t]
  have hpt (x : ℝ) :
      ‖𝓕 fp ((-2 * π)⁻¹ * x)‖ ^ 2 - ‖𝓕 fm ((-2 * π)⁻¹ * x)‖ ^ 2 =
        4 * (Real.cos (u * x) * KP η x) := by
    rw [ft_add hi₁ hi₂, ft_sub hi₁ hi₂, polar_re, ft_shiftWin hg u, ← spec_eq (prof η) x]
    have hexp : ((-2 * π * u * ((-2 * π)⁻¹ * x) : ℝ) : ℂ) * Complex.I = (u * x : ℝ) * Complex.I := by
      have hreal : -2 * π * u * ((-2 * π)⁻¹ * x) = u * x := by
        have hpi : (2 * π : ℝ) ≠ 0 := by positivity
        field_simp
      rw [hreal]
    rw [hexp, mul_assoc, Complex.mul_conj, ← Complex.sq_norm]
    change 4 * (Complex.exp ((u * x : ℝ) * Complex.I) * (KP η x : ℂ)).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  have hscale : (∫ x : ℝ, 4 * (Real.cos (u * x) * KP η x)) =
      2 * π * (4 * ∫ t, (f₁ t * conj (f₂ t)).re) := by
    simp_rw [← hpt]
    rw [Measure.integral_comp_mul_left (fun ξ => ‖𝓕 fp ξ‖ ^ 2 - ‖𝓕 fm ξ‖ ^ 2),
      hpol_f, inv_inv, neg_mul, abs_neg, abs_of_pos (by positivity), smul_eq_mul]
  rw [integral_const_mul] at hscale
  have hre : (∫ t, (f₁ t * conj (f₂ t)).re) =
      ∫ t in (u - 1)..1, profR η (t - u) * profR η t := by
    have heq : (fun t => (f₁ t * conj (f₂ t)).re) =
        (Ioc (u - 1) 1).indicator (fun t => profR η (t - u) * profR η t) := by
      ext t
      dsimp only [f₁, f₂, shiftWin, win]
      by_cases ht : t ∈ Ioc (u - 1) 1
      · have h1 : t - u ∈ Ioc (-1 : ℝ) 1 := ⟨by linarith [ht.1, hu1], by linarith [ht.2, hu1]⟩
        have h2 : t ∈ Ioc (-1 : ℝ) 1 := ⟨by linarith [ht.1, hu1], ht.2⟩
        rw [indicator_of_mem ht, indicator_of_mem h1, indicator_of_mem h2]
        simp [prof]
      · rw [indicator_of_notMem ht]
        by_cases h1 : t - u ∈ Ioc (-1 : ℝ) 1
        · have h2 : t ∉ Ioc (-1 : ℝ) 1 := fun h2 => ht ⟨by linarith [h1.1], h2.2⟩
          simp [h1, h2]
        · simp [h1]
    rw [heq, integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le (by linarith : u - 1 ≤ 1)]
  rw [hre] at hscale
  linarith

lemma hasDerivAt_sin_div (k : ℝ) (hk : k ≠ 0) (t : ℝ) :
    HasDerivAt (fun x => Real.sin (k * x) / k) (Real.cos (k * t)) t := by
  have h1 : HasDerivAt (fun x => k * x) k t := by
    simpa using (hasDerivAt_id' t).const_mul k
  have h2 := (h1.sin).div_const k
  convert h2 using 1
  field_simp

lemma hasDerivAt_neg_cos_div (k : ℝ) (hk : k ≠ 0) (t : ℝ) :
    HasDerivAt (fun x => -(Real.cos (k * x) / k)) (Real.sin (k * t)) t := by
  have h1 : HasDerivAt (fun x => k * x) k t := by
    simpa using (hasDerivAt_id' t).const_mul k
  have h2 := ((h1.cos).div_const k).neg
  convert h2 using 1
  field_simp

lemma mass_int (η : ℝ) : (∫ t in (-1 : ℝ)..1, ‖prof η t‖ ^ 2) = 1 + η ^ 2 := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  let F : ℝ → ℝ := fun t =>
    (1 + η ^ 2) * (t / 2) + (1 / 2 + η) * (Real.sin (π * t) / π) +
    η * (Real.sin (2 * π * t) / (2 * π)) +
    (η ^ 2 / 2) * (Real.sin (3 * π * t) / (3 * π))
  have hd : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (‖prof η t‖ ^ 2) t := by
    intro t _
    have h0 : HasDerivAt (fun x : ℝ => (1 + η ^ 2) * (x / 2)) ((1 + η ^ 2) * (1 / 2)) t :=
      ((hasDerivAt_id' t).div_const 2).const_mul (1 + η ^ 2)
    have h1 := (hasDerivAt_sin_div π hpi t).const_mul (1 / 2 + η)
    have h2 := (hasDerivAt_sin_div (2 * π) (by positivity) t).const_mul η
    have h3 := (hasDerivAt_sin_div (3 * π) (by positivity) t).const_mul (η ^ 2 / 2)
    convert ((h0.add h1).add h2).add h3 using 1
    rw [prof, Complex.norm_real, Real.norm_eq_abs, sq_abs, profR]
    have hc1 : Real.cos (π * t) = 2 * Real.cos (π * t / 2) ^ 2 - 1 := by
      have h := Real.cos_two_mul (π * t / 2)
      rw [show 2 * (π * t / 2) = π * t by ring] at h
      exact h
    have hc3 : Real.cos (3 * π * t) = 2 * Real.cos (3 * π * t / 2) ^ 2 - 1 := by
      have h := Real.cos_two_mul (3 * π * t / 2)
      rw [show 2 * (3 * π * t / 2) = 3 * π * t by ring] at h
      exact h
    have hc2 : Real.cos (2 * π * t) + Real.cos (π * t) =
        2 * Real.cos (3 * π * t / 2) * Real.cos (π * t / 2) := by
      have ha := Real.cos_add (3 * π * t / 2) (π * t / 2)
      have hb := Real.cos_sub (3 * π * t / 2) (π * t / 2)
      rw [show 3 * π * t / 2 + π * t / 2 = 2 * π * t by ring] at ha
      rw [show 3 * π * t / 2 - π * t / 2 = π * t by ring] at hb
      linarith
    have hsplit : (1 + η ^ 2) * (1 / 2) + (1 / 2 + η) * Real.cos (π * t) +
        η * Real.cos (2 * π * t) + η ^ 2 / 2 * Real.cos (3 * π * t) =
        (1 + η ^ 2) * (1 / 2) + (1 / 2) * Real.cos (π * t) +
        η * (Real.cos (2 * π * t) + Real.cos (π * t)) + η ^ 2 / 2 * Real.cos (3 * π * t) := by
      ring
    rw [hsplit, hc2, hc1, hc3]
    ring
  have hi : IntervalIntegrable (fun t => ‖prof η t‖ ^ 2) volume (-1) 1 :=
    (Continuous.intervalIntegrable (by unfold prof profR; fun_prop) _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have hs2 : Real.sin (2 * π) = 0 := by simp
  have hs3 : Real.sin (3 * π) = 0 := by simpa using Real.sin_nat_mul_pi 3
  dsimp only [F]
  rw [mul_one, mul_one, mul_one, mul_neg_one, mul_neg_one, mul_neg_one,
    Real.sin_neg, Real.sin_neg, Real.sin_neg, Real.sin_pi, hs2, hs3]
  ring

lemma slop_int (η : ℝ) :
    (∫ t in (-1 : ℝ)..1, ‖slop η t‖ ^ 2) = (π ^ 2 / 4) * (1 + 9 * η ^ 2) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  let G : ℝ → ℝ := fun t =>
    (π ^ 2 / 4) * ((1 + 9 * η ^ 2) * (t / 2) + (-1 / 2 + 3 * η) * (Real.sin (π * t) / π) -
    (3 * η) * (Real.sin (2 * π * t) / (2 * π)) -
    (9 * η ^ 2 / 2) * (Real.sin (3 * π * t) / (3 * π)))
  have hd : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt G (‖slop η t‖ ^ 2) t := by
    intro t _
    have h0 : HasDerivAt (fun x : ℝ => (1 + 9 * η ^ 2) * (x / 2)) ((1 + 9 * η ^ 2) * (1 / 2)) t :=
      ((hasDerivAt_id' t).div_const 2).const_mul (1 + 9 * η ^ 2)
    have h1 := (hasDerivAt_sin_div π hpi t).const_mul (-1 / 2 + 3 * η)
    have h2 := (hasDerivAt_sin_div (2 * π) (by positivity) t).const_mul (3 * η)
    have h3 := (hasDerivAt_sin_div (3 * π) (by positivity) t).const_mul (9 * η ^ 2 / 2)
    convert (((h0.add h1).sub h2).sub h3).const_mul (π ^ 2 / 4) using 1
    rw [slop, Complex.norm_real, Real.norm_eq_abs, sq_abs, slopR]
    have hs1 : Real.cos (π * t) = 1 - 2 * Real.sin (π * t / 2) ^ 2 := by
      have h := Real.cos_two_mul' (π * t / 2)
      rw [show 2 * (π * t / 2) = π * t by ring] at h
      linarith [Real.sin_sq_add_cos_sq (π * t / 2)]
    have hs3 : Real.cos (3 * π * t) = 1 - 2 * Real.sin (3 * π * t / 2) ^ 2 := by
      have h := Real.cos_two_mul' (3 * π * t / 2)
      rw [show 2 * (3 * π * t / 2) = 3 * π * t by ring] at h
      linarith [Real.sin_sq_add_cos_sq (3 * π * t / 2)]
    have hs2 : Real.cos (π * t) - Real.cos (2 * π * t) =
        2 * Real.sin (3 * π * t / 2) * Real.sin (π * t / 2) := by
      have ha := Real.cos_add (3 * π * t / 2) (π * t / 2)
      have hb := Real.cos_sub (3 * π * t / 2) (π * t / 2)
      rw [show 3 * π * t / 2 + π * t / 2 = 2 * π * t by ring] at ha
      rw [show 3 * π * t / 2 - π * t / 2 = π * t by ring] at hb
      linarith
    have hcore : (1 + 9 * η ^ 2) * (1 / 2) + (-1 / 2 + 3 * η) * Real.cos (π * t) -
        3 * η * Real.cos (2 * π * t) - 9 * η ^ 2 / 2 * Real.cos (3 * π * t) =
        (Real.sin (π * t / 2) + 3 * η * Real.sin (3 * π * t / 2)) ^ 2 := by
      have hsp : (1 + 9 * η ^ 2) * (1 / 2) + (-1 / 2 + 3 * η) * Real.cos (π * t) -
          3 * η * Real.cos (2 * π * t) - 9 * η ^ 2 / 2 * Real.cos (3 * π * t) =
          (1 + 9 * η ^ 2) * (1 / 2) - (1 / 2) * Real.cos (π * t) +
          3 * η * (Real.cos (π * t) - Real.cos (2 * π * t)) -
          9 * η ^ 2 / 2 * Real.cos (3 * π * t) := by ring
      rw [hsp, hs2, hs1, hs3]
      ring
    rw [hcore]
    ring
  have hi : IntervalIntegrable (fun t => ‖slop η t‖ ^ 2) volume (-1) 1 :=
    (Continuous.intervalIntegrable (by unfold slop slopR; fun_prop) _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have hs2 : Real.sin (2 * π) = 0 := by simp
  have hs3 : Real.sin (3 * π) = 0 := by simpa using Real.sin_nat_mul_pi 3
  dsimp only [G]
  rw [mul_one, mul_one, mul_one, mul_neg_one, mul_neg_one, mul_neg_one,
    Real.sin_neg, Real.sin_neg, Real.sin_neg, Real.sin_pi, hs2, hs3]
  ring

lemma corr_at_one (η : ℝ) :
    (∫ t in (0 : ℝ)..1, profR η (t - 1) * profR η t) =
      1 / π - 2 * η / π - η ^ 2 / (3 * π) := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  let H : ℝ → ℝ := fun t =>
    (1 / 2 - η) * (-(Real.cos (π * t) / π)) -
    (η ^ 2 / 2) * (-(Real.cos (3 * π * t) / (3 * π)))
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt H (profR η (t - 1) * profR η t) t := by
    intro t _
    have h1 := (hasDerivAt_neg_cos_div π hpi t).const_mul (1 / 2 - η)
    have h2 := (hasDerivAt_neg_cos_div (3 * π) (by positivity) t).const_mul (η ^ 2 / 2)
    convert h1.sub h2 using 1
    unfold profR
    have hc1 : Real.cos (π * (t - 1) / 2) = Real.sin (π * t / 2) := by
      rw [show π * (t - 1) / 2 = π * t / 2 - π / 2 by ring, Real.cos_sub_pi_div_two]
    have hc3 : Real.cos (3 * π * (t - 1) / 2) = -Real.sin (3 * π * t / 2) := by
      rw [show 3 * π * (t - 1) / 2 = (3 * π * t / 2 - π / 2) - π by ring,
        Real.cos_sub_pi, Real.cos_sub_pi_div_two]
    rw [hc1, hc3]
    have hs1 : Real.sin (π * t / 2) * Real.cos (π * t / 2) = Real.sin (π * t) / 2 := by
      have h := Real.sin_two_mul (π * t / 2)
      rw [show 2 * (π * t / 2) = π * t by ring] at h
      linarith
    have hs3 : Real.sin (3 * π * t / 2) * Real.cos (3 * π * t / 2) = Real.sin (3 * π * t) / 2 := by
      have h := Real.sin_two_mul (3 * π * t / 2)
      rw [show 2 * (3 * π * t / 2) = 3 * π * t by ring] at h
      linarith
    have hsd : Real.sin (π * t / 2) * Real.cos (3 * π * t / 2) -
        Real.sin (3 * π * t / 2) * Real.cos (π * t / 2) = -Real.sin (π * t) := by
      have hs := Real.sin_sub (π * t / 2) (3 * π * t / 2)
      rw [show π * t / 2 - 3 * π * t / 2 = -(π * t) by ring, Real.sin_neg] at hs
      linarith
    have hexp : (Real.sin (π * t / 2) + η * -Real.sin (3 * π * t / 2)) *
        (Real.cos (π * t / 2) + η * Real.cos (3 * π * t / 2)) =
        Real.sin (π * t / 2) * Real.cos (π * t / 2) +
        η * (Real.sin (π * t / 2) * Real.cos (3 * π * t / 2) -
          Real.sin (3 * π * t / 2) * Real.cos (π * t / 2)) -
        η ^ 2 * (Real.sin (3 * π * t / 2) * Real.cos (3 * π * t / 2)) := by ring
    rw [hexp, hs1, hsd, hs3]
    ring
  have hi : IntervalIntegrable (fun t => profR η (t - 1) * profR η t) volume 0 1 :=
    (Continuous.intervalIntegrable (by unfold profR; fun_prop) _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  have hc3 : Real.cos (3 * π) = -1 := by
    rw [show (3 : ℝ) * π = 2 * π + π by ring, Real.cos_add_pi, Real.cos_two_pi]
  dsimp only [H]
  rw [mul_one, mul_one, mul_zero, mul_zero, Real.cos_pi, hc3, Real.cos_zero]
  field_simp
  ring

lemma abs_cos_sub_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  rw [Real.cos_sub_cos, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : |Real.sin ((a + b) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
  have h3 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
  linarith

lemma profR_abs_le (η t : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : |profR η t| ≤ 2 := by
  unfold profR
  have h1 : |Real.cos (π * t / 2)| ≤ 1 := Real.abs_cos_le_one _
  have h2 : |Real.cos (3 * π * t / 2)| ≤ 1 := Real.abs_cos_le_one _
  have h3 : |η * Real.cos (3 * π * t / 2)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hη0]
    exact (mul_le_mul_of_nonneg_left h2 hη0).trans (by linarith)
  linarith [abs_add_le (Real.cos (π * t / 2)) (η * Real.cos (3 * π * t / 2))]

lemma corr_lip (η u : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hu1 : 1 ≤ u) (hu2 : u ≤ 3 / 2) :
    |(∫ t in (u - 1)..1, profR η (t - u) * profR η t) -
      (∫ t in (0 : ℝ)..1, profR η (t - 1) * profR η t)| ≤ 20 * (u - 1) := by
  have hint1 : IntervalIntegrable (fun t => profR η (t - 1) * profR η t) volume 0 (u - 1) :=
    Continuous.intervalIntegrable (by unfold profR; fun_prop) _ _
  have hint2 : IntervalIntegrable (fun t => profR η (t - 1) * profR η t) volume (u - 1) 1 :=
    Continuous.intervalIntegrable (by unfold profR; fun_prop) _ _
  have hintu : IntervalIntegrable (fun t => profR η (t - u) * profR η t) volume (u - 1) 1 :=
    Continuous.intervalIntegrable (by unfold profR; fun_prop) _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hsplit : (∫ t in (u - 1)..1, profR η (t - u) * profR η t) -
      ((∫ t in (0 : ℝ)..(u - 1), profR η (t - 1) * profR η t) +
        ∫ t in (u - 1)..1, profR η (t - 1) * profR η t) =
      (∫ t in (u - 1)..1, (profR η (t - u) - profR η (t - 1)) * profR η t) -
      (∫ t in (0 : ℝ)..(u - 1), profR η (t - 1) * profR η t) := by
    have hsub := intervalIntegral.integral_sub hintu hint2
    have hcongr : (∫ t in (u - 1)..1, profR η (t - u) * profR η t - profR η (t - 1) * profR η t) =
        ∫ t in (u - 1)..1, (profR η (t - u) - profR η (t - 1)) * profR η t :=
      intervalIntegral.integral_congr fun t _ => by ring
    linarith
  rw [hsplit]
  have hA : |∫ t in (u - 1)..1, (profR η (t - u) - profR η (t - 1)) * profR η t| ≤
      16 * (u - 1) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := u - 1) (b := 1)
      (f := fun t => (profR η (t - u) - profR η (t - 1)) * profR η t) (C := 16 * (u - 1))
      (fun t _ => by
        rw [Real.norm_eq_abs, abs_mul]
        have hdiff : |profR η (t - u) - profR η (t - 1)| ≤ 8 * (u - 1) := by
          have heq : profR η (t - u) - profR η (t - 1) =
              (Real.cos (π * (t - u) / 2) - Real.cos (π * (t - 1) / 2)) +
              η * (Real.cos (3 * π * (t - u) / 2) - Real.cos (3 * π * (t - 1) / 2)) := by
            unfold profR; ring
          rw [heq]
          have hc1 : |Real.cos (π * (t - u) / 2) - Real.cos (π * (t - 1) / 2)| ≤
              (π / 2) * (u - 1) := by
            refine (abs_cos_sub_le _ _).trans_eq ?_
            rw [show π * (t - u) / 2 - π * (t - 1) / 2 = -((π / 2) * (u - 1)) by ring,
              abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
          have hc3 : |Real.cos (3 * π * (t - u) / 2) - Real.cos (3 * π * (t - 1) / 2)| ≤
              (3 * π / 2) * (u - 1) := by
            refine (abs_cos_sub_le _ _).trans_eq ?_
            rw [show 3 * π * (t - u) / 2 - 3 * π * (t - 1) / 2 = -((3 * π / 2) * (u - 1)) by ring,
              abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
          have h3 : |η * (Real.cos (3 * π * (t - u) / 2) - Real.cos (3 * π * (t - 1) / 2))| ≤
              (3 * π / 2) * (u - 1) := by
            rw [abs_mul, abs_of_nonneg hη0]
            exact (mul_le_mul_of_nonneg_left hc3 hη0).trans
              (mul_le_of_le_one_left (mul_nonneg (by positivity) (by linarith)) hη1)
          have htr := abs_add_le (Real.cos (π * (t - u) / 2) - Real.cos (π * (t - 1) / 2))
            (η * (Real.cos (3 * π * (t - u) / 2) - Real.cos (3 * π * (t - 1) / 2)))
          have hpi4 : π < 4 := Real.pi_lt_four
          nlinarith
        have hpr := profR_abs_le η t hη0 hη1
        have hm := mul_le_mul hdiff hpr (abs_nonneg _) (mul_nonneg (by norm_num) (by linarith))
        linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - (u - 1))] at hb
    exact hb.trans (by nlinarith)
  have hB : |∫ t in (0 : ℝ)..(u - 1), profR η (t - 1) * profR η t| ≤ 4 * (u - 1) := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u - 1)
      (f := fun t => profR η (t - 1) * profR η t) (C := 4)
      (fun t _ => by
        rw [Real.norm_eq_abs, abs_mul]
        have hm := mul_le_mul (profR_abs_le η (t - 1) hη0 hη1) (profR_abs_le η t hη0 hη1)
          (abs_nonneg _) (by norm_num)
        linarith)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (by linarith : 0 ≤ u - 1)] at hb
    linarith
  have htr := abs_sub (∫ t in (u - 1)..1, (profR η (t - u) - profR η (t - 1)) * profR η t)
    (∫ t in (0 : ℝ)..(u - 1), profR η (t - 1) * profR η t)
  linarith

lemma prof_deriv (η t : ℝ) : HasDerivAt (prof η) (slop η t) t := by
  have h1 : HasDerivAt (fun y => π * y / 2) (π / 2) t := by
    simpa using (((hasDerivAt_id' t).const_mul π).div_const 2)
  have h3 : HasDerivAt (fun y => 3 * π * y / 2) (3 * π / 2) t := by
    simpa using (((hasDerivAt_id' t).const_mul (3 * π)).div_const 2)
  have hr : HasDerivAt (profR η) (slopR η t) t := by
    unfold profR slopR
    convert (h1.cos).add ((h3.cos).const_mul η) using 1
    ring
  exact hr.ofReal_comp

lemma spec_derivP (η x : ℝ) : spec (slop η) x = -(Complex.I * x * waveP η x) := by
  let c := Complex.I * x
  let e := fun t : ℝ => Complex.exp (c * t)
  have hd (t : ℝ) : HasDerivAt e (e t * c) t := by
    have he : HasDerivAt (fun y : ℝ => c * y) c t := by
      simpa using ((hasDerivAt_id' t).ofReal_comp.const_mul c)
    exact he.cexp
  have he : Continuous (fun t => e t * c) :=
    (continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)).mul continuous_const
  have hs : Continuous (slop η) := by unfold slop slopR; fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -1) (b := 1)
    (u := e) (u' := fun t => e t * c) (v := prof η) (v' := slop η)
    (fun t _ => hd t) (fun t _ => prof_deriv η t)
    (he.intervalIntegrable _ _) (hs.intervalIntegrable _ _)
  have hc3 : Real.cos (3 * π / 2) = 0 := by
    rw [show (3 : ℝ) * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have h₁ : prof η 1 = 0 := by
    simp [prof, profR, Real.cos_pi_div_two, hc3]
  have h₂ : prof η (-1) = 0 := by
    have hr2 : profR η (-1) = 0 := by
      unfold profR
      rw [show π * (-1) / 2 = -(π / 2) by ring, show 3 * π * (-1) / 2 = -(3 * π / 2) by ring,
        Real.cos_neg, Real.cos_neg, Real.cos_pi_div_two, hc3]
      ring
    simp [prof, hr2]
  rw [h₁, h₂, mul_zero, mul_zero, sub_zero, zero_sub,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at h
  change (∫ t in Ioc (-1 : ℝ) 1, slop η t * e t) =
    -(c * ∫ t in Ioc (-1 : ℝ) 1, prof η t * e t)
  rw [← integral_const_mul]
  simp_rw [mul_comm (slop η _), h, show ∀ t, e t * c * prof η t = c * (prof η t * e t) by
    intro t; ring]

lemma modeP (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Continuous (KP η) ∧ (∀ x, 0 ≤ KP η x) ∧ sym (KP η) ∧ (∀ x, KP η x ≤ 16) ∧
    Integrable (KP η) ∧ Integrable (fun x => x ^ 2 * KP η x) ∧
    (∫ x, KP η x) = 2 * π * (1 + η ^ 2) ∧
    (∫ x, x ^ 2 * KP η x) = 2 * π * (π ^ 2 / 4) * (1 + 9 * η ^ 2) := by
  have hm_eq : (∫ x, KP η x) = 2 * π * (1 + η ^ 2) := by
    change (∫ x, ‖spec (prof η) x‖ ^ 2) = _
    rw [spec_energy (by unfold prof profR; fun_prop), mass_int]
  have hs_eq : (∫ x, x ^ 2 * KP η x) = 2 * π * (π ^ 2 / 4) * (1 + 9 * η ^ 2) := by
    have hp (x : ℝ) : x ^ 2 * KP η x = ‖spec (slop η) x‖ ^ 2 := by
      rw [spec_derivP, norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, KP]
    simp_rw [hp]
    rw [spec_energy (by unfold slop slopR; fun_prop), slop_int]
    ring
  have hm_pos : 0 < ∫ x, KP η x := by rw [hm_eq]; positivity
  have hs_pos : 0 < ∫ x, x ^ 2 * KP η x := by rw [hs_eq]; positivity
  have hc : Continuous (waveP η) := spec_cont (g := prof η) (by unfold prof profR; fun_prop)
  have heven : sym (KP η) := by
    intro x
    have hx : waveP η (-x) = conj (waveP η x) := by
      rw [waveP, waveP, spec, spec, ← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      simp only [prof, Complex.ofReal_neg, map_mul, ← Complex.exp_conj, Complex.conj_ofReal,
        Complex.conj_I, mul_neg, neg_mul]
    rw [KP, KP, hx, RCLike.norm_conj]
  have hbd : ∀ x, KP η x ≤ 16 := by
    intro x
    have hw : ‖waveP η x‖ ≤ 4 := by
      unfold waveP spec
      refine (norm_setIntegral_le_of_norm_le_const (C := 2)
        measure_Ioc_lt_top (fun t _ => ?_)).trans ?_
      · rw [norm_mul, Complex.norm_exp, prof, Complex.norm_real, Real.norm_eq_abs]
        simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, mul_zero, sub_zero, Real.exp_zero, mul_one]
        exact profR_abs_le η t hη0 hη1
      · norm_num [Real.volume_real_Ioc]
    unfold KP
    nlinarith [norm_nonneg (waveP η x)]
  exact ⟨hc.norm.pow 2, fun _ => sq_nonneg _, heven, hbd,
    Integrable.of_integral_ne_zero hm_pos.ne', Integrable.of_integral_ne_zero hs_pos.ne',
    hm_eq, hs_eq⟩

lemma excess_bound (x : ℝ) :
    (Real.cosh (x / 2) - 1) * Real.exp (-(x ^ 2)) ≤ x ^ 2 / 8 := by
  calc
    _ ≤ (Real.exp (x ^ 2 / 8) - 1) * Real.exp (-(x ^ 2)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      refine sub_le_sub ?_ le_rfl
      refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_)
      linarith
    _ ≤ (Real.exp (x ^ 2 / 8) - 1) * Real.exp (-(x ^ 2 / 8)) := by
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith))
        (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by positivity)))
    _ = 1 - Real.exp (-(x ^ 2 / 8)) := by
      rw [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := by linarith [Real.add_one_le_exp (-(x ^ 2 / 8))]

lemma scaleP (η a : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ha : 0 < a) :
    fast 4 (rawP η a) ∧ sym (rawP η a) ∧ (∀ x, 0 ≤ rawP η a x) ∧
    (∫ x, rawP η a x) ≤ (∫ x, KP η x) / a ∧
    (∫ x, KP η x) / a - (∫ x, x ^ 2 * KP η x) / a ^ 3 ≤ (∫ x, rawP η a x) ∧
    cost (rawP η a) - (∫ x, rawP η a x) ≤ (1 / 8) * ((∫ x, x ^ 2 * KP η x) / a ^ 3) ∧
    ∀ u : ℝ, |(∫ x, Real.cos (u * x) * rawP η a x) - (∫ x, Real.cos (u * x) * KP η (a * x))| ≤
      (∫ x, x ^ 2 * KP η x) / a ^ 3 := by
  obtain ⟨hc, hn, hs, hmax, hi, hj, _, _⟩ := modeP η hη0 hη1
  have hn' (x : ℝ) : 0 ≤ rawP η a x := mul_nonneg (Real.exp_pos _).le (hn _)
  have hf : fast 4 (rawP η a) := by
    refine ⟨by unfold rawP; fun_prop, 16 * Real.exp 4, by positivity, fun x => ?_⟩
    rw [abs_of_nonneg (hn' _), rawP, mul_comm, mul_assoc 16, ← Real.exp_add]
    exact mul_le_mul (hmax _) (Real.exp_le_exp.mpr (by
      nlinarith [sq_abs x, sq_nonneg (|x| - 2)])) (Real.exp_pos _).le (by norm_num)
  have hsym : sym (rawP η a) := fun x => by rw [rawP, rawP, neg_sq, mul_neg, hs]
  have h2 := nSlow (by norm_num : (2 : ℝ) ≤ 4) hf
  have hi' : Integrable (fun x => KP η (a * x)) := hi.comp_mul_left' ha.ne'
  have hj' : Integrable (fun x => x ^ 2 * KP η (a * x)) := by
    convert (hj.comp_mul_left' ha.ne').const_mul (a ^ 2)⁻¹ using 1
    ext x
    field_simp
  have h0 : (∫ x, KP η (a * x)) = (∫ x, KP η x) / a := by
    rw [Measure.integral_comp_mul_left (KP η), abs_of_pos (by positivity), smul_eq_mul,
      div_eq_inv_mul]
  have hm : (∫ x : ℝ, x ^ 2 * KP η (a * x)) = (∫ x, x ^ 2 * KP η x) / a ^ 3 := by
    calc
      _ = (a ^ 2)⁻¹ * (∫ x : ℝ, (a * x) ^ 2 * KP η (a * x)) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        field_simp
      _ = _ := by
        rw [Measure.integral_comp_mul_left (fun x => x ^ 2 * KP η x),
          abs_of_pos (by positivity), smul_eq_mul]
        field_simp
  have hup_m : (∫ x, rawP η a x) ≤ (∫ x, KP η x) / a := by
    rw [← h0]
    exact integral_mono (nInt h2) hi' (fun x => by
      change Real.exp (-(x ^ 2)) * KP η (a * x) ≤ KP η (a * x)
      exact mul_le_of_le_one_left (hn _) (Real.exp_le_one_iff.mpr (by nlinarith)))
  have hlo_m : (∫ x, KP η x) / a - (∫ x, x ^ 2 * KP η x) / a ^ 3 ≤ (∫ x, rawP η a x) := by
    have h := integral_mono (hi'.sub hj') (nInt h2) (fun x => by
      change KP η (a * x) - x ^ 2 * KP η (a * x) ≤ Real.exp (-(x ^ 2)) * KP η (a * x)
      rw [← one_sub_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(x ^ 2))]) (hn _))
    simp only [Pi.sub_apply] at h
    rw [integral_sub hi' hj', h0, hm] at h
    exact h
  have hcost : cost (rawP η a) - (∫ x, rawP η a x) ≤
      (1 / 8) * ((∫ x, x ^ 2 * KP η x) / a ^ 3) := by
    have h := integral_mono ((nCostInt h2).sub (nInt h2)) (hj'.const_mul (1 / 8)) (fun x => by
      change Real.cosh (x / 2) * rawP η a x - rawP η a x ≤ 1 / 8 * (x ^ 2 * KP η (a * x))
      rw [← sub_one_mul, rawP, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [excess_bound x]) (hn _))
    simp only [Pi.sub_apply] at h
    rw [integral_sub (nCostInt h2) (nInt h2), integral_const_mul, hm] at h
    exact h
  have hcos : ∀ u : ℝ, |(∫ x, Real.cos (u * x) * rawP η a x) -
      (∫ x, Real.cos (u * x) * KP η (a * x))| ≤ (∫ x, x ^ 2 * KP η x) / a ^ 3 := by
    intro u
    have hc1 : Integrable (fun x => Real.cos (u * x) * rawP η a x) :=
      (nInt h2).mono' ((Continuous.mul (by fun_prop) hf.1).aestronglyMeasurable)
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn' x)]
          exact mul_le_of_le_one_left (hn' x) (Real.abs_cos_le_one _))
    have hc2 : Integrable (fun x => Real.cos (u * x) * KP η (a * x)) :=
      hi'.mono' ((Continuous.mul (by fun_prop) (hc.comp (continuous_const.mul continuous_id'))).aestronglyMeasurable)
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn _)]
          exact mul_le_of_le_one_left (hn _) (Real.abs_cos_le_one _))
    rw [← integral_sub hc1 hc2, ← hm]
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans ?_
    refine integral_mono (hc1.sub hc2).norm hj' (fun x => ?_)
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, rawP]
    have hdiff : |Real.exp (-(x ^ 2)) * KP η (a * x) - KP η (a * x)| ≤ x ^ 2 * KP η (a * x) := by
      rw [show Real.exp (-(x ^ 2)) * KP η (a * x) - KP η (a * x) =
        -(1 - Real.exp (-(x ^ 2))) * KP η (a * x) by ring, abs_mul, abs_neg,
        abs_of_nonneg (hn _),
        abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(x ^ 2))]) (hn _)
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans hdiff
  exact ⟨hf, hsym, hn', hup_m, hlo_m, hcost, hcos⟩

abbrev bandP := Ioc (-1 : ℝ) 1
abbrev boxMeasureP := (volume.restrict bandP).prod (volume.restrict bandP)

def ampP (η : ℝ) (p : ℝ × ℝ) : ℂ := prof η p.1 * prof η p.2

def shiftP (a : ℝ) (p : ℝ × ℝ) (z : ℂ) : ℂ := z + ↑(a * (p.1 - p.2)) * Complex.I

def gaussP (z : ℂ) (x : ℝ) : ℂ := Complex.exp (-1 * (x : ℂ) ^ 2 + z * x + 0)

lemma ampP_le (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (p : ℝ × ℝ) : ‖ampP η p‖ ≤ 4 := by
  simp only [ampP, prof, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hm := mul_le_mul (profR_abs_le η p.1 hη0 hη1) (profR_abs_le η p.2 hη0 hη1)
    (abs_nonneg _) (by norm_num)
  linarith

lemma gaussP_norm (a : ℝ) (p : ℝ × ℝ) (z : ℂ) (x : ℝ) :
    ‖gaussP (shiftP a p z) x‖ = ‖gaussP z x‖ := by
  simp [gaussP, shiftP, Complex.norm_exp, Complex.mul_re]

lemma expand_rawP (η a : ℝ) (z : ℂ) (x : ℝ) :
    Complex.exp (z * x) * (rawP η a x : ℂ) =
      ∫ p, ampP η p * gaussP (shiftP a p z) x ∂boxMeasureP := by
  unfold rawP KP
  rw [Complex.ofReal_mul, Complex.sq_norm, ← Complex.mul_conj]
  unfold waveP spec
  rw [← integral_conj, ← integral_prod_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards with p
  simp only [prof, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_exp, ampP, gaussP, shiftP]
  push_cast
  rw [show ∀ u v w t c d : ℂ, Complex.exp u * (Complex.exp v *
      (c * Complex.exp w * (d * Complex.exp t))) =
      c * d * Complex.exp (u + v + w + t) by
        intros; simp only [Complex.exp_add]; ring]
  ring_nf

lemma lap_rawP (η a : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (z : ℂ) :
    lap (rawP η a) z = ∫ p, ampP η p * (∫ x, gaussP (shiftP a p z) x) ∂boxMeasureP := by
  unfold lap
  simp_rw [expand_rawP, ← integral_const_mul]
  rw [integral_integral_swap]
  have hi := ((integrable_cexp_quadratic' (by norm_num : (-1 : ℂ).re < 0) z 0).comp_fst
    boxMeasureP).const_mul 4
  refine hi.mono ?_ ?_
  · apply Continuous.aestronglyMeasurable
    change Continuous (fun p : ℝ × ℝ × ℝ => ampP η p.2 * gaussP (shiftP a p.2 z) p.1)
    unfold ampP prof profR gaussP shiftP
    fun_prop
  filter_upwards with p
  simp only [Function.uncurry, norm_mul, gaussP_norm, Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_right (ampP_le η hη0 hη1 p.2) (norm_nonneg _)

def scaleKP : ℝ := ‖(↑π / -(-1 : ℂ)) ^ (1 / 2 : ℂ)‖

lemma g_boundP (z : ℂ) (hz : |z.re| ≤ 2) (w : ℝ) (hw : 0 ≤ w) (hi : w ≤ |z.im|) :
    ‖∫ x, gaussP z x‖ ≤ scaleKP * Real.exp (1 - w ^ 2 / 4) := by
  unfold gaussP
  rw [integral_cexp_quadratic (by norm_num : (-1 : ℂ).re < 0), norm_mul, Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hsq' := pow_le_pow_left₀ hw hi 2
  rw [sq_abs] at hsq hsq'
  rw [show (0 : ℂ) - z ^ 2 / (4 * -1) = z * z / ↑(4 : ℝ) by push_cast; ring,
    Complex.div_ofReal_re, Complex.mul_re]
  linarith

def BP : ℝ := 16 * scaleKP * Real.exp 1

lemma spread_boundP {η a : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ha : 0 ≤ a)
    (z : ℂ) (hz : |z.re| ≤ 2) (w : ℝ) (hw : 0 ≤ w) (hi : w = 0 ∨ w + 2 * a ≤ |z.im|) :
    ‖lap (rawP η a) z‖ ≤ BP / Real.exp (w ^ 2 / 4) := by
  have h : ∀ᵐ p ∂boxMeasureP, ‖ampP η p * (∫ x, gaussP (shiftP a p z) x)‖ ≤
      4 * scaleKP * Real.exp (1 - w ^ 2 / 4) := by
    unfold boxMeasureP
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    rw [norm_mul]
    have hg := g_boundP (shiftP a p z) (by simpa [shiftP]) w hw (by
      rcases hi with h0 | h1
      · rw [h0]; exact abs_nonneg _
      simp only [shiftP, Complex.add_im, Complex.mul_I_im, Complex.ofReal_re]
      have hd : |p.1 - p.2| ≤ 2 := by
        have h1' : -1 < p.1 ∧ p.1 ≤ 1 := hp.1
        have h2' : -1 < p.2 ∧ p.2 ≤ 1 := hp.2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have ht := mul_le_mul_of_nonneg_left hd ha
      have hh := abs_sub (z.im + a * (p.1 - p.2)) (a * (p.1 - p.2))
      rw [add_sub_cancel_right, abs_mul, abs_of_nonneg ha] at hh
      linarith)
    have hm := mul_le_mul (ampP_le η hη0 hη1 p) hg (norm_nonneg _) (by norm_num)
    linarith
  have hh := norm_integral_le_of_norm_le_const h
  rw [lap_rawP η a hη0 hη1]
  have hvol : boxMeasureP.real univ = 4 := by
    unfold boxMeasureP Measure.real bandP
    rw [Measure.prod_restrict, Measure.restrict_apply_univ, Measure.prod_prod]
    norm_num [Real.volume_Ioc]
  rw [hvol, Real.exp_sub] at hh
  unfold BP
  convert hh using 1
  ring

lemma absorbP {d w T y : ℝ} (hd : 0 < d) (ht : 2 ≤ T)
    (htw : T ≤ w / d) (hyw : |y| ≤ w / d) :
    T ^ 4 * (1 + y ^ 2) ≤ 768 / d ^ 6 * Real.exp (w ^ 2 / 4) := by
  have hy := pow_le_pow_left₀ (abs_nonneg _) hyw 2
  rw [sq_abs] at hy
  have hu := one_le_pow₀ (by linarith : 1 ≤ w / d) (n := 2)
  have he := Real.pow_div_factorial_le_exp (w ^ 2 / 4) (by positivity) 3
  norm_num [Nat.factorial] at he
  calc
    _ ≤ (w / d) ^ 4 * (2 * (w / d) ^ 2) :=
      mul_le_mul (pow_le_pow_left₀ (by linarith) htw 4) (by linarith)
        (by positivity) (by positivity)
    _ = 768 / d ^ 6 * ((w ^ 2 / 4) ^ 3 / 6) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

lemma spreadP (η b r : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hb : 0 < b) (hbr : 2 * b < r) (hr : r < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ z : ℂ, |z.re| ≤ 2 →
    ‖lap (rawP η (b * T)) z‖ ≤ C ∧
    (r * T ≤ |z.im| → ‖lap (rawP η (b * T)) z‖ ≤ C / T ^ 4 / (1 + z.im ^ 2)) := by
  let d := r - 2 * b
  have hd : 0 < d := sub_pos.mpr hbr
  have hB : 0 ≤ BP := by unfold BP scaleKP; positivity
  refine ⟨1 + BP + BP * (768 / d ^ 6), by positivity, ?_⟩
  intro T hT z hz
  have ht : 0 < T := by linarith
  have ha : 0 ≤ b * T := by positivity
  constructor
  · have h := spread_boundP hη0 hη1 ha z hz 0 le_rfl (.inl rfl)
    norm_num at h
    exact h.trans (by linarith [show 0 ≤ BP * (768 / d ^ 6) by positivity])
  intro hi
  let w := |z.im| - 2 * (b * T)
  have htw : T ≤ w / d := by
    rw [le_div_iff₀ hd]
    unfold w d
    linarith
  have hwd : 0 ≤ w / d := ht.le.trans htw
  have hw : 0 ≤ w := by simpa [hd.ne'] using mul_nonneg hwd hd.le
  have hyw : |z.im| ≤ w / d := calc
    _ = w + 2 * b * T := by unfold w; ring
    _ ≤ w + 2 * b * (w / d) := by gcongr
    _ = r * (w / d) := by
      have hdw : d * (w / d) = w := mul_div_cancel₀ _ hd.ne'
      unfold d at hdw
      linarith
    _ ≤ w / d := mul_le_of_le_one_left hwd hr.le
  have hs := spread_boundP hη0 hη1 ha z hz w hw (.inr (by unfold w; linarith))
  rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity), mul_assoc,
    mul_comm (1 + z.im ^ 2)]
  calc
    _ ≤ BP / Real.exp (w ^ 2 / 4) * (768 / d ^ 6 * Real.exp (w ^ 2 / 4)) :=
      mul_le_mul hs (absorbP hd hT htw hyw) (by positivity) (by positivity)
    _ = BP * (768 / d ^ 6) := by field_simp
    _ ≤ _ := by linarith

lemma unit_costP {f : ℝ → ℝ} (hf : fast 2 f) (hp : prob f) : 1 ≤ cost f := by
  refine hp.2.2.symm.le.trans (integral_mono hp.2.1 (nCostInt hf) ?_)
  intro x
  exact le_mul_of_one_le_left (hp.1 x) (Real.one_le_cosh _)

lemma integral_cos_div_two (T : ℝ) (g : ℝ → ℝ) :
    (∫ x : ℝ, Real.cos (T * x / 2) * g x) = ∫ x : ℝ, Real.cos ((T / 2) * x) * g x := by
  have heq : (fun x : ℝ => Real.cos (T * x / 2) * g x) =
      (fun x : ℝ => Real.cos ((T / 2) * x) * g x) := by
    funext x
    rw [show T * x / 2 = (T / 2) * x by ring]
  rw [heq]

lemma cos_mul_int {f : ℝ → ℝ} (hf : fast 2 f) (w : ℝ) :
    Integrable (fun x => Real.cos (w * x) * f x) := by
  have hi := nInt hf
  have hc : Continuous (fun x => Real.cos (w * x) * f x) :=
    (Continuous.mul (by fun_prop) hf.1)
  refine hi.norm.mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

lemma lift_cos (D : ℝ) (hD : 0 < D) :
    ∃ H₁ H₂ : ℝ, 0 < H₁ ∧ 0 < H₂ ∧ ∀ T : ℝ, 2 ≤ T → ∀ f g : ℝ → ℝ,
    fast 4 f → sym f → (∀ x, 0 ≤ f x) → 0 < (∫ x, f x) →
    fast 2 g → sym g → (∀ x, |g x| ≤ (D / T ^ 4) * Real.exp (-(2 * |x|))) →
    (∀ s : ℂ, zero s → T < |s.im| → kills (fun x => f x + g x) s) →
    ∃ k : ℝ → ℝ, Tail T k ∧
    (cost k - 1) * (∫ x, f x) ≤ cost f - (∫ x, f x) + H₁ / T ^ 4 ∧
    |(∫ x, Real.cos (T * x / 2) * k x) - (∫ x, Real.cos (T * x / 2) * f x) / (∫ x, f x)| ≤
      H₂ / (T ^ 4 * (∫ x, f x)) := by
  obtain ⟨q, _, hq, hsq, hpq, hvq, c, hc, hl⟩ := ZE.filler
  have hqcost : 0 < cost q := lt_of_lt_of_le zero_lt_one (unit_costP hq hpq)
  refine ⟨2 * (D / c) * cost q, 4 * (D / c), by positivity, by positivity, ?_⟩
  intro T hT f g hf hsf hpf hmf hg hsg hgb hv
  have ht : 0 < T := by linarith
  let a := (D / c) / T ^ 4
  have ha : 0 < a := by unfold a; positivity
  have hgq (x : ℝ) : |g x| ≤ a * q x := by
    refine (hgb x).trans ?_
    rw [show D / T ^ 4 = a * c by unfold a; field_simp, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl x) ha.le
  let h := fun x => (f x + g x) + a * q x
  have hf' : fast 2 f := nSlow (by norm_num) hf
  have hfg := nSum hf' hg
  have haq := nMul ha hq
  have hh : fast 2 h := nSum hfg haq
  have hfh (x : ℝ) : f x ≤ h x := by
    unfold h
    linarith [neg_le_abs (g x), hgq x]
  have hh0 (x : ℝ) : 0 ≤ h x := (hpf x).trans (hfh x)
  have hle (x : ℝ) : h x ≤ f x + 2 * a * q x := by
    unfold h
    linarith [le_abs_self (g x), hgq x]
  let m := ∫ x : ℝ, h x
  have hm : (∫ x, f x) ≤ m := integral_mono (nInt hf') (nInt hh) hfh
  have hm_up : m ≤ (∫ x, f x) + 2 * a := by
    have hu := integral_mono (nInt hh) ((nInt hf').add ((nInt hq).const_mul (2 * a))) hle
    simp only [Pi.add_apply] at hu
    rw [integral_add (nInt hf') ((nInt hq).const_mul (2 * a)), integral_const_mul, hpq.2.2,
      mul_one] at hu
    exact hu
  have hm0 : 0 < m := hmf.trans_le hm
  have hi : 0 < m⁻¹ := by positivity
  let k := fun x => m⁻¹ * h x
  have hk : fast 2 k := nMul hi hh
  have hpk : prob k := by
    refine ⟨fun x => mul_nonneg hi.le (hh0 x), nInt hk, ?_⟩
    unfold k
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hm0.ne'
  refine ⟨k, ⟨hk, hpk, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    simp only [k, h, hsf x, hsg x, hsq x]
  · intro s hs hTs
    obtain ⟨ho, hv'⟩ := hv s hs hTs
    refine ⟨ho, fun j hj => ?_⟩
    unfold k h
    rw [nJmul, nJsum hfg haq hs, nJmul, hv' j hj, (hvq s hs).2 j hj]
    ring
  · have hcst : cost k * m = cost h := by
      unfold cost k
      rw [← integral_mul_const]
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      dsimp only
      field_simp
    refine (mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr (unit_costP hk hpk))).trans ?_
    rw [sub_mul, one_mul, hcst]
    have hub := nCostBound hh hf' hq (2 * a) hle
    exact (sub_le_sub hub hm).trans_eq (by unfold a; ring)
  · set If := ∫ x, Real.cos (T * x / 2) * f x
    set Ih := ∫ x, Real.cos (T * x / 2) * h x
    set mf := ∫ x, f x
    have hIk : (∫ x, Real.cos (T * x / 2) * k x) = Ih / m := by
      change (∫ x, Real.cos (T * x / 2) * (m⁻¹ * h x)) = Ih / m
      rw [div_eq_inv_mul, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      ring
    have hIf_bd : |If| ≤ mf := by
      have hc_f := cos_mul_int hf' (T / 2)
      have h_eq : If = ∫ x, Real.cos ((T / 2) * x) * f x := integral_cos_div_two T f
      rw [h_eq]
      calc
        |∫ x, Real.cos ((T / 2) * x) * f x| = ‖∫ x, Real.cos ((T / 2) * x) * f x‖ :=
          (Real.norm_eq_abs _).symm
        _ ≤ ∫ x, ‖Real.cos ((T / 2) * x) * f x‖ := norm_integral_le_integral_norm _
        _ ≤ mf := integral_mono hc_f.norm (nInt hf') (fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpf x)]
          exact mul_le_of_le_one_left (hpf x) (Real.abs_cos_le_one _))
    have hIh_diff : |Ih - If| ≤ 2 * a := by
      have hc_h := cos_mul_int hh (T / 2)
      have hc_f := cos_mul_int hf' (T / 2)
      have h_eq1 : Ih = ∫ x, Real.cos ((T / 2) * x) * h x := integral_cos_div_two T h
      have h_eq2 : If = ∫ x, Real.cos ((T / 2) * x) * f x := integral_cos_div_two T f
      rw [h_eq1, h_eq2, ← integral_sub hc_h hc_f]
      have hq_int : Integrable (fun x => 2 * a * q x) := (nInt hq).const_mul (2 * a)
      have hle_i : (∫ x, ‖Real.cos (T / 2 * x) * h x - Real.cos (T / 2 * x) * f x‖) ≤
          ∫ x, 2 * a * q x :=
        integral_mono (hc_h.sub hc_f).norm hq_int (fun x => by
          rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hfh x))]
          exact (mul_le_of_le_one_left (sub_nonneg.mpr (hfh x)) (Real.abs_cos_le_one _)).trans
            (by linarith [hle x]))
      rw [integral_const_mul, hpq.2.2, mul_one] at hle_i
      calc
        |∫ x, Real.cos (T / 2 * x) * h x - Real.cos (T / 2 * x) * f x|
            = ‖∫ x, Real.cos (T / 2 * x) * h x - Real.cos (T / 2 * x) * f x‖ :=
          (Real.norm_eq_abs _).symm
        _ ≤ ∫ x, ‖Real.cos (T / 2 * x) * h x - Real.cos (T / 2 * x) * f x‖ :=
          norm_integral_le_integral_norm _
        _ ≤ 2 * a := hle_i
    rw [hIk]
    have halg : Ih / m - If / mf = ((Ih - If) * mf + If * (mf - m)) / (m * mf) := by
      field_simp
      ring
    rw [halg, abs_div, abs_of_pos (mul_pos hm0 hmf), div_le_div_iff₀ (mul_pos hm0 hmf) (by positivity)]
    have hnum : |(Ih - If) * mf + If * (mf - m)| ≤ 4 * a * mf := by
      have h1 : |(Ih - If) * mf| ≤ 2 * a * mf := by
        rw [abs_mul, abs_of_pos hmf]
        exact mul_le_mul_of_nonneg_right hIh_diff hmf.le
      have h2 : |If * (mf - m)| ≤ mf * (2 * a) := by
        rw [abs_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hm)]
        exact mul_le_mul hIf_bd (by linarith [hm_up]) (sub_nonneg.mpr hm) hmf.le
      linarith [abs_add_le ((Ih - If) * mf) (If * (mf - m))]
    have h4a : 4 * (D / c) = 4 * a * T ^ 4 := by unfold a; field_simp
    rw [h4a]
    have hstep1 := mul_le_mul_of_nonneg_right hnum (mul_pos (by positivity : (0 : ℝ) < T ^ 4) hmf).le
    have hstep2 : 4 * a * mf * (T ^ 4 * mf) ≤ 4 * a * T ^ 4 * (m * mf) := by
      have hle_m := mul_le_mul_of_nonneg_left hm (show 0 ≤ 4 * a * T ^ 4 * mf by positivity)
      linarith
    exact hstep1.trans hstep2

lemma param_bounds (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let η := Real.sqrt ε / 8
    let b := 1 / 2 - ε / 20000
    let u := 1 / (2 * b)
    0 < η ∧ η ≤ 1 / 8 ∧ 0 < b ∧ 2 * b < 1 ∧ 1 ≤ u ∧ u ≤ 3 / 2 ∧
    (π ^ 2 / 4) * (1 + 9 * η ^ 2) / (8 * b ^ 2) < (π ^ 2 / 8 + ε / 2) * (1 + η ^ 2) ∧
    η / (2 * π) ≤ 1 / π - (∫ t in (u - 1)..1, profR η (t - u) * profR η t) / (1 + η ^ 2) := by
  intro η b u
  have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsq_le : Real.sqrt ε ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hε1
  have hη_pos : 0 < η := by unfold η; positivity
  have hη_le : η ≤ 1 / 8 := by unfold η; linarith
  have hη_sq : η ^ 2 = ε / 64 := by unfold η; rw [div_pow, hsq]; norm_num
  have hb_pos : 0 < b := by unfold b; linarith
  have hb_lt : 2 * b < 1 := by unfold b; linarith
  have hu_ge : 1 ≤ u := by
    unfold u
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hu_le : u ≤ 3 / 2 := by
    unfold u
    rw [div_le_iff₀ (by positivity)]
    unfold b
    linarith
  have hpi4 : π < 4 := Real.pi_lt_four
  have hpi_pos : 0 < π := Real.pi_pos
  have hpi_sq : π ^ 2 < 16 := by nlinarith
  have hE : (π ^ 2 / 4) * (1 + 9 * η ^ 2) / (8 * b ^ 2) < (π ^ 2 / 8 + ε / 2) * (1 + η ^ 2) := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (π ^ 2 / 4) * (1 + 9 * η ^ 2) ≤ (π ^ 2 / 4 + ε / 2) * (1 + η ^ 2) := by
      have hdiff : (π ^ 2 / 4 + ε / 2) * (1 + η ^ 2) - (π ^ 2 / 4) * (1 + 9 * η ^ 2) =
          (ε / 2 - 2 * π ^ 2 * η ^ 2) + (ε / 2) * η ^ 2 := by ring
      have hpos1 : 0 ≤ ε / 2 - 2 * π ^ 2 * η ^ 2 := by
        rw [hη_sq]
        nlinarith
      have hpos2 : 0 ≤ (ε / 2) * η ^ 2 := by positivity
      linarith
    have hb2 : 1 - 4 * (ε / 20000) ≤ 4 * b ^ 2 := by
      unfold b
      nlinarith [sq_nonneg (ε / 20000)]
    have h2 : (π ^ 2 / 4 + ε / 2) < (π ^ 2 / 4 + ε) * (4 * b ^ 2) := by
      have hstep : (π ^ 2 / 4 + ε) * (1 - 4 * (ε / 20000)) ≤ (π ^ 2 / 4 + ε) * (4 * b ^ 2) :=
        mul_le_mul_of_nonneg_left hb2 (by positivity)
      have hstrict : π ^ 2 / 4 + ε / 2 < (π ^ 2 / 4 + ε) * (1 - 4 * (ε / 20000)) := by
        nlinarith
      linarith
    have h3 : (π ^ 2 / 4 + ε / 2) * (1 + η ^ 2) < (π ^ 2 / 4 + ε) * (4 * b ^ 2) * (1 + η ^ 2) :=
      mul_lt_mul_of_pos_right h2 (by positivity)
    linarith
  have hC : η / (2 * π) ≤ 1 / π - (∫ t in (u - 1)..1, profR η (t - u) * profR η t) / (1 + η ^ 2) := by
    have hlip := corr_lip η u hη_pos.le (by linarith) hu_ge hu_le
    have h1 := corr_at_one η
    have hub : (∫ t in (u - 1)..1, profR η (t - u) * profR η t) ≤
        1 / π - 2 * η / π - η ^ 2 / (3 * π) + 20 * (u - 1) := by
      linarith [(abs_le.mp hlip).2]
    have hu_sub : u - 1 ≤ ε / 5000 := by
      have h2b_ne : 2 * b ≠ 0 := by positivity
      have heq : u - 1 = (ε / 10000) / (2 * b) := by
        unfold u
        rw [div_sub_one h2b_ne]
        congr 1
        unfold b
        ring
      rw [heq, div_le_iff₀ (by positivity)]
      unfold b
      nlinarith
    have hε_le_8η : ε ≤ 8 * η := by
      unfold η
      nlinarith [hsq, hsq_le]
    have h20 : 20 * (u - 1) ≤ η / π := by
      have h20a : 20 * (u - 1) ≤ η / 4 := by linarith
      have h20b : η / 4 ≤ η / π := by
        rw [div_le_div_iff₀ (by norm_num) hpi_pos]
        nlinarith
      linarith
    have hden_pos : 0 < 1 + η ^ 2 := by positivity
    have hden_le : 1 + η ^ 2 ≤ 2 := by nlinarith
    have hmul : (1 / π - η / (2 * π)) * (1 + η ^ 2) =
        1 / π - η / (2 * π) * (1 + η ^ 2) + η ^ 2 / π := by ring
    have hstep : η / (2 * π) * (1 + η ^ 2) ≤ η / π := by
      have h0 : 0 ≤ η / (2 * π) := by positivity
      have hm := mul_le_mul_of_nonneg_left hden_le h0
      have h2pi : η / (2 * π) * 2 = η / π := by field_simp
      linarith
    have hstep2 : 0 ≤ η ^ 2 / π := by positivity
    have hstep3 : 0 ≤ η ^ 2 / (3 * π) := by positivity
    have h2eta : 2 * η / π = 2 * (η / π) := by ring
    have hfin : (∫ t in (u - 1)..1, profR η (t - u) * profR η t) ≤
        (1 / π - η / (2 * π)) * (1 + η ^ 2) := by
      linarith
    have hdiv := (div_le_iff₀ hden_pos).mpr hfin
    linarith
  exact ⟨hη_pos, hη_le, hb_pos, hb_lt, hu_ge, hu_le, hE, hC⟩

lemma scale_cos_KP (η a u : ℝ) (ha : 0 < a) :
    (∫ x : ℝ, Real.cos (u * x) * KP η (a * x)) =
      (∫ y : ℝ, Real.cos ((u / a) * y) * KP η y) / a := by
  have heq : (fun x : ℝ => Real.cos (u * x) * KP η (a * x)) =
      (fun x : ℝ => Real.cos ((u / a) * (a * x)) * KP η (a * x)) := by
    ext x
    congr 2
    field_simp
  rw [heq, Measure.integral_comp_mul_left (fun y => Real.cos ((u / a) * y) * KP η y),
    abs_of_pos (by positivity), smul_eq_mul, inv_mul_eq_div]

lemma cos_step_bound {ε η b u T H₂ M E m₀ : ℝ} {k : ℝ → ℝ}
    (hε : 0 < ε) (hη_def : η = Real.sqrt ε / 8) (hη_pos : 0 < η) (hη1 : η ≤ 1)
    (hb_pos : 0 < b) (hu_def : u = 1 / (2 * b)) (hu_ge : 1 ≤ u) (hu_le : u ≤ 3 / 2)
    (hT_pos : 0 < T)
    (hM_eq : M = 2 * π * (1 + η ^ 2)) (hM_pos : 0 < M) (hE_pos : 0 < E)
    (hm₀_def : m₀ = ∫ x, rawP η (b * T) x)
    (hraw_m_up : m₀ ≤ M / (b * T)) (hraw_m_lo : M / (b * T) - E / (b * T) ^ 3 ≤ m₀)
    (hm₀_lo2 : M / (2 * b * T) ≤ m₀) (hm₀_pos : 0 < m₀)
    (hraw_cos : |(∫ x, Real.cos ((T / 2) * x) * rawP η (b * T) x) -
      (∫ x, Real.cos ((T / 2) * x) * KP η ((b * T) * x))| ≤ E / (b * T) ^ 3)
    (hk_cos : |(∫ x, Real.cos (T * x / 2) * k x) -
      (∫ x, Real.cos (T * x / 2) * rawP η (b * T) x) / m₀| ≤ H₂ / (T ^ 4 * m₀))
    (hH₂ : 0 < H₂)
    (hC_gap : η / (2 * π) ≤ 1 / π - (∫ t in (u - 1)..1, profR η (t - u) * profR η t) / (1 + η ^ 2))
    (hTc : (2 * H₂ * b / M) * (T⁻¹) ^ 3 + (4 * E / (M * b ^ 2)) * (T⁻¹) ^ 2 ≤ η / (4 * π)) :
    (1 / 128) * Real.sqrt ε ≤ |(∫ x : ℝ, Real.cos (T * x / 2) * k x) - 1 / π| := by
  have ha_pos : 0 < b * T := mul_pos hb_pos hT_pos
  obtain ⟨hKP_cont, hKP_nn, _, _, hKP_int, _, hM_int, _⟩ := modeP η hη_pos.le hη1
  set Ik := ∫ x, Real.cos (T * x / 2) * k x
  set Iraw := ∫ x, Real.cos (T * x / 2) * rawP η (b * T) x
  set IK := ∫ x, Real.cos (T * x / 2) * KP η (b * T * x)
  set mK := M / (b * T)
  have hmK_pos : 0 < mK := by positivity
  have hIK_eq : IK / mK = (∫ t in (u - 1)..1, profR η (t - u) * profR η t) / (1 + η ^ 2) := by
    have heq1 : IK = ∫ x, Real.cos ((T / 2) * x) * KP η ((b * T) * x) :=
      integral_cos_div_two T (fun x => KP η ((b * T) * x))
    rw [heq1, scale_cos_KP η (b * T) (T / 2) ha_pos]
    have hdiv : (T / 2) / (b * T) = u := by rw [hu_def]; field_simp
    rw [hdiv, spec_cos η u (by linarith) (by linarith)]
    have hmK_val : mK = 2 * π * (1 + η ^ 2) / (b * T) := by simp only [mK, hM_eq]
    rw [hmK_val]
    have hpi_ne : (2 * π : ℝ) ≠ 0 := by positivity
    have hbt_ne : (b * T : ℝ) ≠ 0 := ha_pos.ne'
    have hη_ne : (1 + η ^ 2 : ℝ) ≠ 0 := by positivity
    field_simp
  have hIK_abs : |IK| ≤ mK := by
    have hi_bt : Integrable (fun x => KP η (b * T * x)) := hKP_int.comp_mul_left' ha_pos.ne'
    have h0_bt : (∫ x, KP η (b * T * x)) = mK := by
      rw [Measure.integral_comp_mul_left (KP η), abs_of_pos (by positivity),
        smul_eq_mul, inv_mul_eq_div, hM_int, ← hM_eq]
    have hc_bt : Integrable (fun x => Real.cos (T * x / 2) * KP η (b * T * x)) := by
      have hcos_c : Continuous (fun x : ℝ => Real.cos (T * x / 2)) :=
        Real.continuous_cos.comp ((continuous_const.mul continuous_id').div_const 2)
      have hcont : Continuous (fun x => Real.cos (T * x / 2) * KP η (b * T * x)) :=
        hcos_c.mul (hKP_cont.comp (continuous_const.mul continuous_id'))
      exact hi_bt.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKP_nn _)]
        exact mul_le_of_le_one_left (hKP_nn _) (Real.abs_cos_le_one _))
    dsimp only [IK]
    calc
      |∫ x, Real.cos (T * x / 2) * KP η (b * T * x)|
          = ‖∫ x, Real.cos (T * x / 2) * KP η (b * T * x)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖Real.cos (T * x / 2) * KP η (b * T * x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, KP η (b * T * x) := integral_mono hc_bt.norm hi_bt (fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hKP_nn _)]
        exact mul_le_of_le_one_left (hKP_nn _) (Real.abs_cos_le_one _))
      _ = mK := h0_bt
  have hdiff_raw : |Iraw - IK| ≤ E / (b * T) ^ 3 := by
    have he1 : Iraw = ∫ x, Real.cos ((T / 2) * x) * rawP η (b * T) x :=
      integral_cos_div_two T (rawP η (b * T))
    have he2 : IK = ∫ x, Real.cos ((T / 2) * x) * KP η ((b * T) * x) :=
      integral_cos_div_two T (fun x => KP η ((b * T) * x))
    rw [he1, he2]
    exact hraw_cos
  have herr1 : |Ik - Iraw / m₀| ≤ (2 * H₂ * b / M) * (T⁻¹) ^ 3 := by
    refine hk_cos.trans ?_
    have hden : T ^ 4 * (M / (2 * b * T)) ≤ T ^ 4 * m₀ :=
      mul_le_mul_of_nonneg_left hm₀_lo2 (by positivity)
    refine (div_le_div_of_nonneg_left hH₂.le (by positivity) hden).trans_eq ?_
    field_simp
  have herr2 : |Iraw / m₀ - IK / mK| ≤ (4 * E / (M * b ^ 2)) * (T⁻¹) ^ 2 := by
    have halg : Iraw / m₀ - IK / mK = ((Iraw - IK) * mK + IK * (mK - m₀)) / (m₀ * mK) := by
      field_simp
      ring
    rw [halg, abs_div, abs_of_pos (mul_pos hm₀_pos hmK_pos)]
    have hnum : |(Iraw - IK) * mK + IK * (mK - m₀)| ≤ 2 * (E / (b * T) ^ 3) * mK := by
      have h1 : |(Iraw - IK) * mK| ≤ (E / (b * T) ^ 3) * mK := by
        rw [abs_mul, abs_of_pos hmK_pos]
        exact mul_le_mul_of_nonneg_right hdiff_raw hmK_pos.le
      have h2 : |IK * (mK - m₀)| ≤ mK * (E / (b * T) ^ 3) := by
        have hmK_lo : mK - m₀ ≤ E / (b * T) ^ 3 := by linarith
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hraw_m_up)]
        exact mul_le_mul hIK_abs hmK_lo (sub_nonneg.mpr hraw_m_up) hmK_pos.le
      linarith [abs_add_le ((Iraw - IK) * mK) (IK * (mK - m₀))]
    have hstep1 : |(Iraw - IK) * mK + IK * (mK - m₀)| / (m₀ * mK) ≤
        (2 * (E / (b * T) ^ 3) * mK) / (m₀ * mK) :=
      div_le_div_of_nonneg_right hnum (mul_pos hm₀_pos hmK_pos).le
    have hstep2 : (2 * (E / (b * T) ^ 3) * mK) / (m₀ * mK) = 2 * (E / (b * T) ^ 3) / m₀ := by
      field_simp
    have hstep3 : 2 * (E / (b * T) ^ 3) / m₀ ≤ 2 * (E / (b * T) ^ 3) / (M / (2 * b * T)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hm₀_lo2
    have hstep4 : 2 * (E / (b * T) ^ 3) / (M / (2 * b * T)) =
        (4 * E / (M * b ^ 2)) * (T⁻¹) ^ 2 := by
      field_simp
      ring
    linarith
  have htri : |Ik - IK / mK| ≤ η / (4 * π) := by
    have h1 : Ik - IK / mK = (Ik - Iraw / m₀) + (Iraw / m₀ - IK / mK) := by ring
    rw [h1]
    linarith [abs_add_le (Ik - Iraw / m₀) (Iraw / m₀ - IK / mK)]
  have hgap_k : η / (4 * π) ≤ 1 / π - Ik := by
    rw [hIK_eq] at htri
    have hhalf : η / (2 * π) = 2 * (η / (4 * π)) := by field_simp; ring
    linarith [(abs_le.mp htri).2]
  have hfinal_num : (1 / 128) * Real.sqrt ε ≤ η / (4 * π) := by
    rw [hη_def]
    have hpi4 : π < 4 := Real.pi_lt_four
    have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    rw [div_div, le_div_iff₀ (by positivity)]
    nlinarith
  have habs_ge : 1 / π - Ik ≤ |Ik - 1 / π| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  linarith

lemma zn02_exists (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (H : ℝ) :
    ∃ T : ℝ, max 2 H < T ∧
    ∃ b : ℝ, (SharpZ.levels T).Nonempty ∧ IsGLB (SharpZ.levels T) b ∧
    ∃ f, SharpZ.Tail T f ∧ SharpZ.Y T f ≤ b + ε ∧
    (1 / 128) * Real.sqrt ε ≤ |(∫ x : ℝ, Real.cos (T * x / 2) * f x) - 1 / π| := by
  set η := Real.sqrt ε / 8 with hη_def
  set b := 1 / 2 - ε / 20000 with hb_def
  set u := 1 / (2 * b) with hu_def
  have hpb := param_bounds ε hε hε1
  dsimp only at hpb
  rw [← hη_def, ← hb_def, ← hu_def] at hpb
  obtain ⟨hη_pos, hη_le, hb_pos, hb_lt, hu_ge, hu_le, hE_strict, hC_gap⟩ := hpb
  have hη1 : η ≤ 1 := by linarith
  set r := (1 + 2 * b) / 2 with hr_def
  have hr_pos : 0 < r := by rw [hr_def]; positivity
  have hbr : 2 * b < r := by rw [hr_def]; linarith
  have hr1 : r < 1 := by rw [hr_def]; linarith
  obtain ⟨C, hC, hspread⟩ := spreadP η b r hη_pos.le hη1 hb_pos hbr hr1
  obtain ⟨D, hD, hrep⟩ := SharpZ.repair r hr_pos hr1 C hC
  obtain ⟨H₁, H₂, hH₁, hH₂, hlift⟩ := lift_cos D hD
  obtain ⟨_, _, _, _, _, _, hM_eq, hE_eq⟩ := modeP η hη_pos.le hη1
  set M := ∫ x, KP η x
  set E := ∫ x, x ^ 2 * KP η x
  have hM_pos : 0 < M := by rw [hM_eq]; positivity
  have hE_pos : 0 < E := by rw [hE_eq]; positivity
  have hlim_E : E / (8 * b ^ 2) < (π ^ 2 / 8 + 3 * ε / 4) * M := by
    rw [hM_eq, hE_eq]
    have hstep : (2 * π * (π ^ 2 / 4) * (1 + 9 * η ^ 2)) / (8 * b ^ 2) =
        2 * π * ((π ^ 2 / 4) * (1 + 9 * η ^ 2) / (8 * b ^ 2)) := by ring
    rw [hstep]
    have h1 := mul_lt_mul_of_pos_left hE_strict (by positivity : (0 : ℝ) < 2 * π)
    have h2 : 0 < 2 * π * (ε / 4) * (1 + η ^ 2) := by positivity
    linarith
  have hi_t : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hT_mass : ∀ᶠ T : ℝ in atTop, E / (b * T) ^ 2 ≤ M / 2 := by
    have hlim : Tendsto (fun T : ℝ => (E / b ^ 2) * (T⁻¹) ^ 2) atTop (𝓝 0) := by
      simpa using (hi_t.pow 2).const_mul (E / b ^ 2)
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < M / 2))] with T hT hlt
    have heq : E / (b * T) ^ 2 = (E / b ^ 2) * (T⁻¹) ^ 2 := by field_simp
    rw [heq]
    exact hlt.le
  have hT_eng : ∀ᶠ T : ℝ in atTop,
      E / (8 * b ^ 2) + H₁ * b / T ≤ (π ^ 2 / 8 + 3 * ε / 4) * (M - E / (b * T) ^ 2) := by
    have hL : Tendsto (fun T : ℝ => E / (8 * b ^ 2) + (H₁ * b) * T⁻¹) atTop (𝓝 (E / (8 * b ^ 2))) := by
      simpa using (hi_t.const_mul (H₁ * b)).const_add (E / (8 * b ^ 2))
    have hR : Tendsto (fun T : ℝ => (π ^ 2 / 8 + 3 * ε / 4) * (M - (E / b ^ 2) * (T⁻¹) ^ 2))
        atTop (𝓝 ((π ^ 2 / 8 + 3 * ε / 4) * M)) := by
      simpa using ((tendsto_const_nhds (x := M)).sub ((hi_t.pow 2).const_mul (E / b ^ 2))).const_mul
        (π ^ 2 / 8 + 3 * ε / 4)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hL.eventually_lt hR hlim_E] with T hT hlt
    have heq1 : H₁ * b / T = (H₁ * b) * T⁻¹ := by ring
    have heq2 : E / (b * T) ^ 2 = (E / b ^ 2) * (T⁻¹) ^ 2 := by field_simp
    rw [heq1, heq2]
    exact hlt.le
  have hT_cos : ∀ᶠ T : ℝ in atTop,
      (2 * H₂ * b / M) * (T⁻¹) ^ 3 + (4 * E / (M * b ^ 2)) * (T⁻¹) ^ 2 ≤ η / (4 * π) := by
    have hlim : Tendsto (fun T : ℝ => (2 * H₂ * b / M) * (T⁻¹) ^ 3 + (4 * E / (M * b ^ 2)) * (T⁻¹) ^ 2)
        atTop (𝓝 0) := by
      simpa using ((hi_t.pow 3).const_mul (2 * H₂ * b / M)).add
        ((hi_t.pow 2).const_mul (4 * E / (M * b ^ 2)))
    filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < η / (4 * π)))] with T hlt
    exact hlt.le
  have hall := (((eventually_gt_atTop (max 2 H)).and (SharpZ.lower (ε / 4) (by positivity))).and
    ((hT_mass.and hT_eng).and hT_cos))
  obtain ⟨T, ⟨⟨hT_gt, hlow⟩, ⟨⟨hTm, hTe⟩, hTc⟩⟩⟩ := hall.exists
  have hT2 : 2 ≤ T := le_of_lt ((le_max_left 2 H).trans_lt hT_gt)
  have hT_pos : 0 < T := by linarith
  have ha_pos : 0 < b * T := mul_pos hb_pos hT_pos
  obtain ⟨hraw_fast, hraw_sym, hraw_nn, hraw_m_up, hraw_m_lo, hraw_cost, hraw_cos⟩ :=
    scaleP η (b * T) hη_pos.le hη1 ha_pos
  set m₀ := ∫ x, rawP η (b * T) x with hm₀_def
  have hm₀_lo2 : M / (2 * b * T) ≤ m₀ := by
    have h1 : M / (b * T) - E / (b * T) ^ 3 = (M - E / (b * T) ^ 2) / (b * T) := by
      have hb_ne : b ≠ 0 := hb_pos.ne'
      have hT_ne : T ≠ 0 := hT_pos.ne'
      field_simp
    have h2 : M / 2 ≤ M - E / (b * T) ^ 2 := by linarith
    have h3 : (M / 2) / (b * T) ≤ (M - E / (b * T) ^ 2) / (b * T) :=
      div_le_div_of_nonneg_right h2 ha_pos.le
    have h4 : (M / 2) / (b * T) = M / (2 * b * T) := by ring
    linarith
  have hm₀_pos : 0 < m₀ := lt_of_lt_of_le (by positivity) hm₀_lo2
  obtain ⟨g, hg_fast, hg_sym, hg_abs, hg_kill⟩ :=
    hrep T hT2 _ hraw_fast hraw_sym (hspread T hT2)
  obtain ⟨k, hk_tail, hk_cost, hk_cos⟩ :=
    hlift T hT2 _ _ hraw_fast hraw_sym hraw_nn hm₀_pos hg_fast hg_sym hg_abs hg_kill
  have hy_mem : SharpZ.Y T k ∈ SharpZ.levels T := ⟨k, hk_tail, rfl⟩
  have hnonempty : (SharpZ.levels T).Nonempty := ⟨_, hy_mem⟩
  have hbdd : BddBelow (SharpZ.levels T) := ⟨π ^ 2 / 8 - ε / 4, fun _ ha => hlow _ ha⟩
  have hglb : IsGLB (SharpZ.levels T) (sInf (SharpZ.levels T)) := isGLB_csInf hnonempty hbdd
  have hb_lo : π ^ 2 / 8 - ε / 4 ≤ sInf (SharpZ.levels T) :=
    hglb.2 (show π ^ 2 / 8 - ε / 4 ∈ lowerBounds (SharpZ.levels T) from fun _ ha => hlow _ ha)
  have hYk_le : SharpZ.Y T k ≤ π ^ 2 / 8 + 3 * ε / 4 := by
    unfold SharpZ.Y
    refine (mul_le_mul_iff_left₀ hm₀_pos).mp ?_
    have h1 : T ^ 2 * (cost k - 1) * m₀ = T ^ 2 * ((cost k - 1) * m₀) := mul_assoc _ _ _
    rw [h1]
    have h2 : (cost k - 1) * m₀ ≤ (1 / 8) * (E / (b * T) ^ 3) + H₁ / T ^ 4 := by linarith
    have h3 : T ^ 2 * ((cost k - 1) * m₀) ≤ (E / (8 * b ^ 2) + H₁ * b / T) / (b * T) := by
      have hmul := mul_le_mul_of_nonneg_left h2 (sq_nonneg T)
      have heq : T ^ 2 * ((1 / 8) * (E / (b * T) ^ 3) + H₁ / T ^ 4) =
          (E / (8 * b ^ 2) + H₁ * b / T) / (b * T) := by field_simp
      linarith
    have h4 : (E / (8 * b ^ 2) + H₁ * b / T) / (b * T) ≤
        (π ^ 2 / 8 + 3 * ε / 4) * ((M - E / (b * T) ^ 2) / (b * T)) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hTe ha_pos.le
    have h5 : (M - E / (b * T) ^ 2) / (b * T) ≤ m₀ := by
      have hb_ne : b ≠ 0 := hb_pos.ne'
      have hT_ne : T ≠ 0 := hT_pos.ne'
      have heq : (M - E / (b * T) ^ 2) / (b * T) = M / (b * T) - E / (b * T) ^ 3 := by field_simp
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ π ^ 2 / 8 + 3 * ε / 4 by positivity)
    linarith
  have hcos_final : (1 / 128) * Real.sqrt ε ≤ |(∫ x : ℝ, Real.cos (T * x / 2) * k x) - 1 / π| :=
    cos_step_bound hε hη_def hη_pos hη1 hb_pos hu_def hu_ge hu_le hT_pos hM_eq hM_pos hE_pos
      hm₀_def hraw_m_up hraw_m_lo hm₀_lo2 hm₀_pos (hraw_cos (T / 2)) hk_cos hH₂ hC_gap hTc
  exact ⟨T, hT_gt, sInf (SharpZ.levels T), hnonempty, hglb, k, hk_tail, by linarith, hcos_final⟩

end Zn02Aux

theorem Conjectures.TriangleLogSaving.Zn02 : (open scoped Classical in
let zero := fun s : ℂ => 0 < s.re ∧ s.re < 1 ∧ riemannZeta s = 0
let J := fun (f : ℝ → ℝ) (s : ℂ) (j : ℕ) =>
  ∫ x : ℝ, (x:ℂ)^j * Complex.exp ((s-1/2)*x) * f x
let kill := fun (f : ℝ → ℝ) (s : ℂ) =>
 0 < analyticOrderNatAt riemannZeta s ∧
 ∀ j : ℕ, j < analyticOrderNatAt riemannZeta s → J f s j = 0
let sym := fun f : ℝ → ℝ => ∀ x, f (-x) = f x
let prob := fun f : ℝ → ℝ =>
  (∀ x, 0 ≤ f x) ∧ MeasureTheory.Integrable f ∧ (∫ x : ℝ, f x) = 1
let fast := fun f : ℝ → ℝ =>
 Continuous f ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |f x| ≤ C * Real.exp (-(2*|x|))
let V := fun f : ℝ → ℝ => ∫ x : ℝ, Real.cosh (x/2) * f x
let tail := fun (T : ℝ) f =>
 fast f ∧ prob f ∧ sym f ∧ ∀ s, zero s → T < |s.im| → kill f s
let Y := fun (T : ℝ) f => T^2*(V f - 1)
let levels := fun T : ℝ => {y : ℝ | ∃ f, tail T f ∧ Y T f = y}
∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ H : ℝ, ∃ T : ℝ, max 2 H < T ∧
∃ b : ℝ, (levels T).Nonempty ∧ IsGLB (levels T) b ∧
∃ f, tail T f ∧ Y T f ≤ b + ε ∧
 c*Real.sqrt ε ≤ |(∫ x : ℝ, Real.cos (T*x/2) * f x) - 1/Real.pi|) := by
  classical
  intro zero J kill sym prob fast V tail Y levels
  refine ⟨1 / 128, 1, by norm_num, by norm_num, le_rfl, ?_⟩
  intro ε hε hε1 H
  exact Zn02Aux.zn02_exists ε hε hε1 H
