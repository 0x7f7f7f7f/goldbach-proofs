import Conjectures.TriangleLogSaving.Ze02.Recover.Increment
import Conjectures.TriangleLogSaving.Ze02.Recover.Density

noncomputable section
open MeasureTheory Set Filter
open scoped Real FourierTransform Topology
namespace GridStability.Recover

def signal (W : ℝ → ℝ) (x r : ℝ) : ℂ :=
  (Real.exp (r/2) : ℂ) * W r *
    (Complex.exp (π*Complex.I*(x:ℂ)*Real.exp (2*r)) - 1)

theorem signal_continuous {W : ℝ → ℝ} (hw : Continuous W) (x : ℝ) :
    Continuous (signal W x) := by
  unfold signal
  fun_prop

private lemma modulate (W : ℝ → ℝ) (h x r : ℝ) :
    Complex.exp (↑(-2 * π * Real.exp (2*r) * x : ℝ) * Complex.I) * signal W h r =
      signal W (h + -2*x) r - signal W (-2*x) r := by
  have he : (↑(-2 * π * Real.exp (2*r) * x : ℝ) : ℂ) * Complex.I =
      π * Complex.I * (↑(-2*x : ℝ) : ℂ) * Real.exp (2*r) := by
    push_cast
    ring
  have hs : π * Complex.I * (↑(h + -2*x : ℝ) : ℂ) * Real.exp (2*r) =
      π * Complex.I * (↑(-2*x : ℝ) : ℂ) * Real.exp (2*r) +
      π * Complex.I * (h : ℂ) * Real.exp (2*r) := by
    rw [Complex.ofReal_add]
    ring
  unfold signal
  rw [he, hs, Complex.exp_add]
  ring

theorem transform_density {W : ℝ → ℝ} (hi : ∀ x, Integrable (signal W x)) (h : ℝ) :
    𝓕 (density (signal W h)) =
      fun x : ℝ => 2 * increment (profile W) h (-2*x) := by
  funext x
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp_rw [smul_eq_mul]
  rw [density_mul (signal W h) (fun u : ℝ =>
    Complex.exp (↑(-2 * π * u * x : ℝ) * Complex.I)), density_integral]
  simp_rw [modulate]
  rw [integral_sub (hi _) (hi _)]
  rfl

end GridStability.Recover
