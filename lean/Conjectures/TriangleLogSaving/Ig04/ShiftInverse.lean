import Conjectures.TriangleLogSaving.Ig04.ShiftBase

noncomputable section
namespace Ig04Core.Mell
open MeasureTheory Complex Set Filter GoldbachR581
open scoped Topology FourierTransform

variable {a : ℝ} {g : ℝ → ℝ} {A : ℝ → ℂ}

def rate : ℂ := (↑(2 * Real.pi) : ℂ)⁻¹
def edge (x : ℝ) (s : ℂ) : ℂ := Complex.exp (s * (x : ℂ)) / s

/-- Inversion for a compactly supported continuous profile with an integrable
transform on the line of inversion. -/
lemma inversion (hg : Continuous g) (hk : HasCompactSupport g)
    (hA : Integrable A)
    (he : ∀ t, laplaceTransform g (-verticalPoint a t) = A t) (y : ℝ) :
    (g y : ℂ) = rate * ∫ t, A t * Complex.exp (verticalPoint a t * y) := by
  let h (x : ℝ) := (g x : ℂ) * Complex.exp (-(a : ℂ) * x)
  have hh : Continuous h := by unfold h; fun_prop
  have hh' : HasCompactSupport h :=
    (hk.comp_left (g := Complex.ofReal) Complex.ofReal_zero).mul_right
  have hhi : Integrable h := hh.integrable_of_hasCompactSupport hh'
  have hpos : 0 < 2 * Real.pi := by positivity
  have hf (w : ℝ) : 𝓕 h w = A (2 * Real.pi * w) := by
    rw [← he, Real.fourier_real_eq_integral_exp_smul, laplaceTransform]
    congr 1
    ext x : 1
    simp only [h, smul_eq_mul]
    rw [show -verticalPoint a (2 * Real.pi * w) * x = -(a : ℂ) * (x : ℂ) +
        (↑(-2 * Real.pi * x * w) : ℂ) * I by unfold verticalPoint; push_cast; ring,
      Complex.exp_add]
    ring
  have hfi : Integrable (𝓕 h) := by
    rw [funext hf]
    exact (integrable_comp_smul_iff volume A (R := 2 * Real.pi) hpos.ne').mpr hA
  have hinv := congrFun (hh.fourierInv_fourier_eq hhi hfi) y
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at hinv
  let F (t : ℝ) := A t * Complex.exp (verticalPoint a t * y)
  calc
    _ = Complex.exp ((a : ℂ) * y) * h y := by
      unfold h
      rw [neg_mul, Complex.exp_neg]
      have := Complex.exp_ne_zero ((a : ℂ) * y)
      field_simp
    _ = ∫ t : ℝ, F (2 * Real.pi * t) := by
      rw [← hinv, ← integral_const_mul]
      congr 1
      ext t : 1
      simp only [F, hf, smul_eq_mul]
      rw [show verticalPoint a (2 * Real.pi * t) * y = (a : ℂ) * (y : ℂ) +
          (↑(-2 * Real.pi * t * -y) : ℂ) * I by unfold verticalPoint; push_cast; ring,
        Complex.exp_add]
      ring
    _ = _ := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hpos),
        Complex.real_smul, Complex.ofReal_inv]
      rfl

lemma cumulative (ha : 0 < a) (hg : Continuous g) (hk : HasCompactSupport g)
    (hA : Integrable A) (hAc : Continuous A)
    (he : ∀ t, laplaceTransform g (-verticalPoint a t) = A t) (x : ℝ) :
    ((∫ y in Iic x, g y : ℝ) : ℂ) =
      rate * ∫ t, A t * edge x (verticalPoint a t) := by
  have hF : Integrable (fun p : ℝ × ℝ => A p.2 *
      Complex.exp (verticalPoint a p.2 * p.1)) ((volume.restrict (Iic x)).prod volume) := by
    refine ((integrableOn_exp_mul_Iic ha x).mul_prod hA.norm).mono' ?_ ?_
    · exact (show Continuous (fun p : ℝ × ℝ => A p.2 *
        Complex.exp (verticalPoint a p.2 * p.1)) by unfold verticalPoint; fun_prop).aestronglyMeasurable
    · filter_upwards with p
      simp [norm_exp, mul_comm]
  rw [← integral_complex_ofReal]
  simp_rw [inversion hg hk hA he]
  rw [integral_const_mul, integral_integral_swap hF]
  congr 2
  ext t : 1
  rw [integral_const_mul, integral_exp_mul_complex_Iic (by simpa using ha :
    0 < (verticalPoint a t).re)]
  rfl

end Ig04Core.Mell
