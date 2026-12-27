import Conjectures.TriangleLogSaving.Za01.Basic
import Conjectures.TriangleLogSaving.Za01.Gamma.Result
import Conjectures.TriangleLogSaving.Za01.Laplace.Result
import Conjectures.TriangleLogSaving.Za01.Zeros.Result

noncomputable section
open MeasureTheory
namespace ZetaWindow
namespace Comparison

private def weight (u x : ℝ) := Real.exp ((u - 1 / 2) * x) * phi x

private lemma weight_complex (u x : ℝ) :
    (weight u x : ℂ) = Complex.exp (((u : ℂ) - 1 / 2) * x) * phi x := by
  unfold weight
  push_cast
  rfl

private lemma weight_integrable (hp : Continuous phi) (hp0 : env 0 phi) (u : ℝ) :
    Integrable (weight u) := by
  have hi : Integrable (fun x : ℝ => (weight u x : ℂ)) := by
    simp_rw [weight_complex]
    simpa only [pow_zero, one_mul] using decay_integrable hp hp0 (u : ℂ) 0
  have hr : Integrable (fun x : ℝ => (weight u x : ℂ).re) := hi.re
  simpa only [Complex.ofReal_re] using hr

private lemma weight_integral_le (u : ℝ) :
    (∫ x, weight u x) ≤ ‖trans phi (u : ℂ)‖ := by
  unfold trans
  simp_rw [← weight_complex]
  rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact le_abs_self _

private lemma exp_pair (σ d x : ℝ) (hσ : 1 / 2 ≤ σ) :
    Real.exp ((σ - 1 / 2) * x + d * |x|) ≤
      Real.exp ((σ + d - 1 / 2) * x) + Real.exp ((σ + d - 1 / 2) * (-x)) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
  · rw [abs_of_nonpos hx]
    refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hσ) hx]

private lemma weight_pair (hs : sym phi)
    (hl : ∀ x : ℝ, Real.exp (9 / 2 * |x| - Real.pi * Real.exp (2 * |x|)) ≤ phi x)
    (σ d x : ℝ) (hσ : 1 / 2 ≤ σ) :
    Real.exp ((σ - 1 / 2) * x) * Real.exp ((9 / 2 + d) * |x| - Real.pi * Real.exp (2 * |x|)) ≤
      weight (σ + d) x + weight (σ + d) (-x) := by
  unfold weight
  rw [hs x, ← add_mul]
  refine le_trans ?_ (mul_le_mul (exp_pair σ d x hσ) (hl x) (Real.exp_pos _).le (by positivity))
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  exact le_of_eq (by ring)

/- Compare with the transform on the real axis using both signs of x. -/
theorem trans_bound (hs : sym phi)
    (hl : ∀ x : ℝ, Real.exp (9 / 2 * |x| - Real.pi * Real.exp (2 * |x|)) ≤ phi x)
    (hp : Continuous phi) (hp0 : env 0 phi)
    {m : ℕ} {f : ℝ → ℝ} (hc : Continuous f) (he : env m f) :
    ∃ A : ℝ, 0 < A ∧ ∀ s : ℂ, 1 / 2 ≤ s.re →
      ‖trans f s‖ ≤ A * ‖trans phi ((s.re : ℂ) + 4 * (m : ℂ))‖ := by
  have hi (s : ℂ) : Integrable (fun x : ℝ => Complex.exp ((s - 1 / 2) * x) * f x) := by
    simpa only [pow_zero, one_mul] using decay_integrable hc he s 0
  obtain ⟨A, hA, hf⟩ := he
  refine ⟨2 * A, by positivity, fun s hσ => ?_⟩
  let u := s.re + 4 * (m : ℝ)
  have hw := weight_integrable hp hp0 u
  have hu : (s.re : ℂ) + 4 * (m : ℂ) = (u : ℂ) := by
    unfold u
    push_cast
    rfl
  rw [hu, trans]
  calc
    _ ≤ ∫ x : ℝ, ‖Complex.exp ((s - 1 / 2) * x) * f x‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, A * (weight u x + weight u (-x)) := by
      refine integral_mono (hi s).norm ((hw.add hw.comp_neg).const_mul A) ?_
      intro x
      simp only [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]
      refine (mul_le_mul_of_nonneg_left (hf x) (Real.exp_pos _).le).trans ?_
      rw [mul_left_comm _ A]
      exact mul_le_mul_of_nonneg_left (weight_pair hs hl s.re (4 * m) x hσ) hA.le
    _ = 2 * A * ∫ x, weight u x := by
      rw [integral_const_mul, integral_add hw hw.comp_neg, integral_neg_eq_self]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (weight_integral_le u) (by positivity)

end Comparison

theorem quotient_bound (hs : sym phi)
    (hl : ∀ x : ℝ, Real.exp (9 / 2 * |x| - Real.pi * Real.exp (2 * |x|)) ≤ phi x)
    (hp : Continuous phi) (hp0 : env 0 phi) (ht : trans phi = xi)
    {m : ℕ} {f : ℝ → ℝ} {Q : ℂ → ℂ}
    (hc : Continuous f) (he : env m f) (hq : ∀ s, trans f s = Q s * xi s) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 4 ≤ s.re →
      ‖Q s‖ ≤ C * (1 + ‖s‖) ^ (2 * m) * Real.exp (4 * s.im ^ 2 / s.re) := by
  obtain ⟨A, hA, hf⟩ := Comparison.trans_bound hs hl hp hp0 hc he
  obtain ⟨B, hB, hxi⟩ := xi_ratio m
  refine ⟨A * B, by positivity, fun s hσ => ?_⟩
  have h := hf s (by linarith)
  rw [hq s, norm_mul, ht] at h
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (xi_ne (s := s) (by linarith)))
  exact (h.trans (mul_le_mul_of_nonneg_left (hxi s hσ) hA.le)).trans_eq (by ring)

end ZetaWindow
