import Conjectures.TriangleLogSaving.Wp01.Defs

noncomputable section
open MeasureTheory Filter AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.KernExplicit
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper
open scoped Real Topology ArithmeticFunction.vonMangoldt
namespace StepZ

open FourierTransform
open scoped ComplexConjugate ContDiff

/- Fourier comparison and Plancherel adapted from Zk01.Mode by allezgavin. -/
private lemma ft_ae {f : ℝ → ℂ} (hi : Integrable f) (h2 : MemLp f 2) :
    ∀ᵐ x, (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) x = 𝓕 f x := by
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hi
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ))).locallyIntegrable (by norm_num)) hc.locallyIntegrable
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

private lemma lp_energy (u : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ x, ‖u x‖ ^ 2) = ‖u‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_pow]
  have h := L2.inner_def (𝕜 := ℂ) u u
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  simpa using h.symm

private lemma plancherel {f : ℝ → ℂ} (hi : Integrable f) (h2 : MemLp f 2) :
    (∫ x, ‖𝓕 f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  calc
    _ = ∫ x, ‖(𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) x‖ ^ 2 :=
      integral_congr_ae ((ft_ae hi h2).mono fun x hx => by simp only [hx])
    _ = ∫ x, ‖(h2.toLp f) x‖ ^ 2 := by rw [lp_energy, lp_energy, Lp.norm_fourier_eq]
    _ = _ := integral_congr_ae (h2.coeFn_toLp.mono fun x hx => by simp only [hx])

theorem four_int (L h : ℝ) (hg : Integrable (G 4 L h)) (hi : Integrable (fun t : ℝ => (f L h t : ℂ))) :
    Integrable (fun w : ℝ => ‖four L h w‖^2) ∧
    (∫ w : ℝ, ‖four L h w‖^2) ≤ 8 * (∫ t : ℝ, G 4 L h t) := by
  let a : ℝ → ℂ := fun t => (f L h t : ℂ)
  have hs : (fun t => ‖a t‖^2) = G 4 L h := by
    funext t
    dsimp [a,f,G]
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,pow_two (Real.exp _),← Real.exp_add]
    ring_nf
  have h2 : MemLp a 2 := by
    rw [memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable, hs]
    exact hg
  have hft : MemLp (𝓕 a) 2 :=
    (Lp.memLp (𝓕 (h2.toLp a) : Lp ℂ 2 (volume : Measure ℝ))).ae_eq (ft_ae hi h2)
  have hftint := (memLp_two_iff_integrable_sq_norm hft.aestronglyMeasurable).mp hft
  have e : four L h = fun x => 𝓕 a ((2*π)⁻¹*x) := by
    funext x
    rw [four,Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only [a,ph,smul_eq_mul]
    rw [show -2*π*t*((2*π)⁻¹*x) = -(x*t) by field_simp]
  rw [e]
  refine ⟨hftint.comp_mul_left' (R := (2*π)⁻¹) (by positivity), ?_⟩
  rw [Measure.integral_comp_inv_mul_left (fun w => ‖𝓕 a w‖^2) (2*π),
    abs_of_pos (by positivity), smul_eq_mul, plancherel hi h2, hs]
  apply mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four])
  exact integral_nonneg fun t => by unfold G; positivity

end StepZ
