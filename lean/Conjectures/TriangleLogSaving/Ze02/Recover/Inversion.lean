import Conjectures.TriangleLogSaving.Ze02.Recover.Transform

noncomputable section
open MeasureTheory Set Filter
open scoped Real FourierTransform Topology
namespace GridStability.Recover

/- The Fourier transforms here use 2π, while spectrum uses π. -/
private lemma inverse_scaled (F : ℝ → ℂ) (u : ℝ) :
    𝓕⁻ (fun x : ℝ => (2:ℂ) * F (-2*x)) u = spectrum F u := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  let g (x : ℝ) := Complex.exp (-(π:ℂ)*Complex.I*u*x) * F x
  calc
    _ = ∫ x : ℝ, (2:ℂ) * g (-2*x) := by
      apply integral_congr_ae
      refine ae_of_all _ fun x => ?_
      have he : (↑(-2*π*x*(-u) : ℝ) : ℂ) * Complex.I =
          -(π:ℂ)*Complex.I*u*↑(-2*x : ℝ) := by
        push_cast
        ring
      dsimp only [g]
      rw [smul_eq_mul, he]
      ring
    _ = spectrum F u := by
      rw [integral_const_mul, Measure.integral_comp_mul_left g (-2),
        Complex.real_smul, ← mul_assoc,
        show (2:ℂ) * ↑|(-2 : ℝ)⁻¹| = 1 by norm_num, one_mul]
      rfl

theorem invert_increment {W : ℝ → ℝ} (hw : Continuous W)
    (hs : ∀ x, Integrable (signal W x)) (hi : Integrable (deriv (profile W)))
    (hft : ∀ a b : ℝ, (∫ x in a..b, deriv (profile W) x) = profile W b - profile W a)
    {h u : ℝ} (hh : 0 ≤ h) (hu : u ≠ 0) :
    ((Complex.exp ((π:ℂ)*Complex.I*u*h) - 1) / ((π:ℂ)*Complex.I*u)) *
      spectrum (deriv (profile W)) u = density (signal W h) u := by
  have hf : Integrable (𝓕 (density (signal W h))) := by
    rw [transform_density hs h]
    have hd := increment_integrable hi hft hh
    exact ((integrable_comp_mul_left_iff _ (show (-2:ℝ) ≠ 0 by norm_num)).mpr hd).const_mul 2
  have hinv := (density_integrable (hs h)).fourierInv_fourier_eq hf
    (density_continuousAt (signal_continuous hw h) hu)
  rw [transform_density hs h, inverse_scaled, increment_spectrum hi hft hh hu] at hinv
  exact hinv

end GridStability.Recover
