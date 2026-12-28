import Conjectures.Cuts.Refutebb822231d341657de2999f20.Base
import Conjectures.Cuts.Refutebb822231d341657de2999f20.Line

/- Axis and pulse conventions from xiao-qiu-qiu's ZE02. -/
noncomputable section
open MeasureTheory GridStability
open scoped Real
namespace OneSide

theorem axis_formula (w : ℝ → ℝ) (x : ℝ) :
    axis w x = (Real.exp (x/2) : ℂ) * (G (dens w) (Real.exp (2*x)) : ℂ) := by
  rw [axis, pulse, G, ← integral_complex_ofReal]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun r => ?_
  have h2 : Real.exp (2*r) = (Real.exp r)^2 := by
    rw [two_mul, Real.exp_add, sq]
  have hI : (π : ℂ) * Complex.I * (Complex.I * ↑(Real.exp (2*x))) =
      -(π : ℂ) * ↑(Real.exp (2*x)) := by
    rw [← mul_assoc, mul_assoc (π : ℂ), Complex.I_mul_I, mul_neg_one]
  dsimp only
  rw [hI, h2]
  simp only [dens, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_exp,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]

theorem gauss_flip {w v : ℝ → ℝ} (he : ∀ x : ℝ, axis v (-x) = axis w x) :
    ∀ s : ℝ, 0 < s → G (dens w) (1/s) = Real.sqrt s * G (dens v) s := by
  intro s hs
  let x := -(Real.log s / 2)
  have hx : Real.exp (2*x) = 1/s := by
    rw [show 2*x = -Real.log s by unfold x; ring, Real.exp_neg, Real.exp_log hs, one_div]
  have hy : Real.exp (2*(-x)) = s := by
    rw [show 2*(-x) = Real.log s by unfold x; ring, Real.exp_log hs]
  have hr : Real.exp (x/2) * Real.sqrt s = Real.exp (-x/2) := by
    rw [← show Real.exp (Real.log s/2) = Real.sqrt s by rw [Real.exp_half, Real.exp_log hs],
      ← Real.exp_add]
    congr 1
    unfold x
    ring
  have h := he x
  rw [axis_formula, axis_formula, hx, hy, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at h
  apply mul_left_cancel₀ (Real.exp_pos (x/2)).ne'
  rw [← mul_assoc, hr]
  exact Complex.ofReal_injective h.symm

theorem axis_null {w : ℝ → ℝ} (he : ∀ t : ℝ, 0 < t → G (dens w) t = 0) : axis w = 0 := by
  funext x
  rw [axis_formula, he _ (Real.exp_pos _), Complex.ofReal_zero, mul_zero]
  rfl

end OneSide
