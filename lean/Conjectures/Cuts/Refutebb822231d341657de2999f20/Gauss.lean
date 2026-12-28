import Conjectures.Cuts.Refutebb822231d341657de2999f20.Base

noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology
namespace OneSide

private theorem cos_gaussian {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (∫ u : ℝ, Real.cos (2 * π * u * x) * Real.exp (-π * s * u^2)) =
      (Real.sqrt s)⁻¹ * Real.exp (-π * (1/s) * x^2) := by
  have hb : 0 < (↑(π * s) : ℂ).re := by
    rw [Complex.ofReal_re]
    positivity
  let F : ℝ → ℂ := fun u => Complex.exp (Complex.I * ↑(2 * π * x) * u) *
    Complex.exp (-↑(π * s) * (u : ℂ)^2)
  have hi : Integrable F := by
    have ht := integrable_cexp_quadratic hb (Complex.I * ↑(2 * π * x)) 0
    simpa only [F, add_zero, Complex.exp_add, mul_comm] using ht
  have hr (u : ℝ) : RCLike.re (F u) =
      Real.cos (2 * π * u * x) * Real.exp (-π * s * u^2) := by
    change (F u).re = _
    dsimp [F]
    rw [← Complex.exp_add, Complex.exp_re]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.add_im, ← Complex.ofReal_pow]
    ring_nf
  have he : (∫ u : ℝ, F u) =
      ↑((Real.sqrt s)⁻¹ * Real.exp (-π * (1/s) * x^2)) := by
    dsimp [F]
    rw [fourierIntegral_gaussian hb, Complex.ofReal_mul (Real.sqrt s)⁻¹, ← Real.sqrt_inv,
      Real.sqrt_eq_rpow, Complex.ofReal_cpow (show 0 ≤ s⁻¹ by positivity), Complex.ofReal_exp]
    congr 1
    · push_cast
      rw [div_mul_eq_div_div, div_self (by exact_mod_cast Real.pi_ne_zero), one_div]
    · congr 1
      push_cast
      have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      field_simp
      ring
  simp_rw [← hr]
  rw [integral_re hi, he]
  exact Complex.ofReal_re _

private theorem gauss_diff {s : ℝ} (hs : 0 < s) (x : ℝ) :
    (∫ u : ℝ, (Real.cos (2 * π * u * x) - 1) * Real.exp (-π * s * u^2)) =
      (Real.sqrt s)⁻¹ * (Real.exp (-π * (1/s) * x^2) - 1) := by
  have h : Integrable (fun u : ℝ => Real.exp (-π * s * u^2)) := by
    simpa only [neg_mul] using integrable_exp_neg_mul_sq (mul_pos Real.pi_pos hs)
  have h' : Integrable (fun u : ℝ => Real.cos (2 * π * u * x) *
      Real.exp (-π * s * u^2)) := by
    refine h.mono' (by fun_prop) (ae_of_all _ fun u => ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have h0 := cos_gaussian hs 0
  simp only [mul_zero, Real.cos_zero, one_mul, zero_pow (by decide : 2 ≠ 0), Real.exp_zero,
    mul_one] at h0
  simp_rw [sub_mul, one_mul]
  rw [integral_sub h' h, cos_gaussian hs x, h0, mul_sub, mul_one]

private theorem int_weight {g : ℝ → ℝ} (hg : Good g) :
    Integrable (fun r => g r * Real.exp r) := by
  obtain ⟨hc, a, ha, h⟩ := hg
  refine h.mono (by fun_prop) (ae_of_all _ fun r => ?_)
  rw [norm_mul (g r * Real.exp r), Real.norm_of_nonneg (Real.exp_pos _).le]
  exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))

theorem gauss_cos {g : ℝ → ℝ} (hg : Good g) : ∀ s : ℝ, 0 < s →
       Integrable (fun u : ℝ => C g u * Real.exp (-Real.pi * s * u^2)) ∧
       G g (1/s) = Real.sqrt s * Phi (C g) s := by
  intro s hs
  let F : ℝ → ℝ → ℝ := fun u r =>
    g r * (Real.cos (2 * π * u * Real.exp r) - 1) * Real.exp (-π * s * u^2)
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hu : Integrable (fun u : ℝ => u * Real.exp (-π * s * u^2)) := by
      simpa only [neg_mul] using integrable_mul_exp_neg_mul_sq (mul_pos Real.pi_pos hs)
    have hc := hg.1
    refine ((hu.const_mul (2 * π)).mul_prod (int_weight hg)).mono
      (by unfold Function.uncurry F; fun_prop) (ae_of_all _ ?_)
    rintro ⟨u, r⟩
    have hb : |Real.cos (2 * π * u * Real.exp r) - 1| ≤ |2 * π * u * Real.exp r| := by
      simpa using Real.abs_cos_sub_cos_le (2 * π * u * Real.exp r) 0
    simp only [Function.uncurry, F, Real.norm_eq_abs, abs_mul] at hb ⊢
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (abs_nonneg (g r)))
      (abs_nonneg (Real.exp (-π * s * u^2)))).trans_eq (by ring)
  have hleft (u : ℝ) : (∫ r : ℝ, F u r) = C g u * Real.exp (-π * s * u^2) := by
    unfold F C
    rw [integral_mul_const]
  have hright (r : ℝ) : (∫ u : ℝ, F u r) =
      (Real.sqrt s)⁻¹ * (g r * (Real.exp (-π * (1/s) * (Real.exp r)^2) - 1)) := by
    dsimp [F]
    simp_rw [mul_assoc (g r)]
    rw [integral_const_mul, gauss_diff hs]
    ring
  constructor
  · simp_rw [← hleft]
    exact hi.integral_prod_left
  · unfold Phi
    simp_rw [← hleft]
    rw [integral_integral_swap hi]
    simp_rw [hright]
    rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hs).ne', one_mul]
    rfl

end OneSide
