import Conjectures.TriangleLogSaving.Zd04.WaveMellin.Axis

noncomputable section
open MeasureTheory ZetaWindow
namespace HalfLog.WaveMellin

def WaveBound : Prop := ∀ n : ℕ, 1 ≤ n → ∃ C : ℝ, 0 < C ∧
  ∀ z : ℂ, 0 < z.im → ∀ x : ℝ, ‖wave z x‖ * (z.im * Real.exp (2*x))^n ≤ C

def Strip (s : ℂ) : Prop := 3 < s.re ∧ s.re < 5

lemma exp_tail : Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_comp_abs (f := fun x => Real.exp (-x)), integral_exp_neg_Ioi_zero, mul_one]
  norm_num

private lemma scale_estimate {s z w : ℂ} {x A C : ℝ} {n : ℕ}
    (hA : 0 ≤ A)
    (hw : ‖wave z x‖ * (z.im * Real.exp (2*x))^n ≤ C)
    (hc : ‖w‖ ≤ A * z.im ^ n)
    (hx : s.re * x - n * (2*x) ≤ -|x|) :
    ‖w * scaled s z x‖ ≤ A * C * Real.exp (-|x|) := by
  have hs : ‖Complex.exp (s * x)‖ = Real.exp (s.re * x) := by
    simp [Complex.norm_exp, Complex.mul_re]
  rw [scaled, norm_mul, norm_mul, hs]
  rw [mul_pow, ← Real.exp_nat_mul] at hw
  have ht : Real.exp (s.re * x) ≤ Real.exp ((n : ℝ) * (2*x)) * Real.exp (-|x|) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ (A * z.im ^ n) * ((Real.exp ((n : ℝ) * (2*x)) * Real.exp (-|x|)) *
        ‖wave z x‖) := mul_le_mul hc (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
          (by positivity) ((norm_nonneg _).trans hc)
    _ = A * (‖wave z x‖ * (z.im ^ n * Real.exp ((n : ℝ) * (2*x)))) * Real.exp (-|x|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hA) (Real.exp_pos _).le

/- On the open strip, powers one and three control the two tails. -/
theorem scaled_bound (hw : WaveBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, Strip s → ∀ z : ℂ, 0 < z.im →
    ∀ w : ℂ, ∀ A : ℝ, 0 ≤ A → ‖w‖ ≤ A * z.im → ‖w‖ ≤ A * z.im ^ 3 →
    ∀ x : ℝ, ‖w * scaled s z x‖ ≤ A * C * Real.exp (-|x|) := by
  obtain ⟨C₁, h₁, hb₁⟩ := hw 1 le_rfl
  obtain ⟨C₃, h₃, hb₃⟩ := hw 3 (by norm_num)
  refine ⟨C₁ + C₃, by positivity, ?_⟩
  rintro s ⟨hs, hs'⟩ z hz w A hA hw₁ hw₃ x
  rcases le_total x 0 with hx | hx
  · refine scale_estimate (n := 1) hA
      ((hb₁ z hz x).trans (le_add_of_nonneg_right h₃.le)) (by simpa using hw₁) ?_
    rw [abs_of_nonpos hx, Nat.cast_one]
    linarith [mul_le_mul_of_nonpos_right hs.le hx]
  · refine scale_estimate (n := 3) hA
      ((hb₃ z hz x).trans (le_add_of_nonneg_left h₁.le)) hw₃ ?_
    rw [abs_of_nonneg hx]
    push_cast
    linarith [mul_le_mul_of_nonneg_right hs'.le hx]

lemma scaled_cont (s : ℂ) {z : ℂ} (hz : 0 < z.im) : Continuous (scaled s z) := by
  unfold scaled wave
  refine Continuous.mul (by fun_prop) (Continuous.sub ?_ continuous_const)
  refine continuous_iff_continuousAt.mpr fun x => ?_
  apply ContinuousAt.comp (f := fun x : ℝ => z * Real.exp (2*x))
    (continuousAt_jacobiTheta ?_) (by fun_prop)
  simp only [Complex.mul_im, Complex.ofReal_im, mul_zero, Complex.ofReal_re, zero_add]
  exact mul_pos hz (Real.exp_pos _)

lemma scaled_diff (s : ℂ) {z : ℂ} (hz : 0 < z.im) (x : ℝ) :
    DifferentiableAt ℂ (fun w => scaled s w x) z := by
  have hp : 0 < (z * Real.exp (2*x) : ℂ).im := by
    simpa only [Complex.mul_im, Complex.ofReal_im, mul_zero, Complex.ofReal_re, zero_add]
      using mul_pos hz (Real.exp_pos (2*x))
  have hd : DifferentiableAt ℂ (fun w : ℂ => w * (Real.exp (2*x) : ℂ)) z :=
    differentiableAt_id.mul_const _
  have hj : DifferentiableAt ℂ (fun w : ℂ => jacobiTheta (w * (Real.exp (2*x) : ℂ))) z :=
    (differentiableAt_jacobiTheta hp).comp (f := fun w : ℂ => w * (Real.exp (2*x) : ℂ)) z hd
  unfold scaled wave
  exact (hj.sub_const 1).const_mul (Complex.exp (s*x))

end HalfLog.WaveMellin
