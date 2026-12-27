import Conjectures.TriangleLogSaving.Ze02.Basic

noncomputable section
open MeasureTheory Set Filter
open scoped Real FourierTransform Topology
namespace GridStability.Recover

/- Integrating a translate of an L¹ derivative gives the first difference.
   We retain the phase during the exchange of the two integrals. -/
def increment (H : ℝ → ℂ) (h x : ℝ) : ℂ := H (h+x) - H x

private lemma shifted_integrable {D : ℝ → ℂ} (hi : Integrable D) (h : ℝ) :
    Integrable (Function.uncurry fun t x : ℝ => D (t+x))
      ((volume.restrict (Ioc (0 : ℝ) h)).prod volume) := by
  refine (integrable_prod_iff (hi.aestronglyMeasurable.comp_quasiMeasurePreserving
    (quasiMeasurePreserving_add _ _))).mpr ⟨Eventually.of_forall hi.comp_add_left, ?_⟩
  simp only [Function.comp_apply]
  simp_rw [integral_add_left_eq_self (fun x => ‖D x‖)]
  exact integrable_const _

private lemma increment_eq {H D : ℝ → ℂ}
    (hft : ∀ a b : ℝ, (∫ x in a..b, D x) = H b - H a)
    {h : ℝ} (hh : 0 ≤ h) (x : ℝ) :
    increment H h x = ∫ t in Ioc (0 : ℝ) h, D (t+x) := by
  rw [← intervalIntegral.integral_of_le hh, intervalIntegral.integral_comp_add_right,
    zero_add, hft, increment]

theorem increment_integrable {H D : ℝ → ℂ} (hi : Integrable D)
    (hft : ∀ a b : ℝ, (∫ x in a..b, D x) = H b - H a)
    {h : ℝ} (hh : 0 ≤ h) : Integrable (increment H h) := by
  rw [funext (increment_eq hft hh)]
  exact (shifted_integrable hi h).integral_prod_right

private lemma shifted_spectrum (D : ℝ → ℂ) (u t : ℝ) :
    (∫ x : ℝ, Complex.exp (-(π:ℂ)*Complex.I*u*x) * D (t+x)) =
      Complex.exp ((π:ℂ)*Complex.I*u*t) * spectrum D u := by
  rw [spectrum, ← integral_add_left_eq_self
    (fun x : ℝ => Complex.exp (-(π:ℂ)*Complex.I*u*x) * D x) t,
    ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [← mul_assoc, ← Complex.exp_add, Complex.ofReal_add]
  congr 2
  ring

private lemma phase_norm (u x : ℝ) :
    ‖Complex.exp (-(π:ℂ)*Complex.I*u*x)‖ = 1 := by
  rw [show -(π:ℂ)*Complex.I*u*x = (↑(-π*u*x : ℝ) : ℂ)*Complex.I by
    push_cast
    ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem increment_spectrum {H D : ℝ → ℂ} (hi : Integrable D)
    (hft : ∀ a b : ℝ, (∫ x in a..b, D x) = H b - H a)
    {h : ℝ} (hh : 0 ≤ h) {u : ℝ} (hu : u ≠ 0) :
    spectrum (increment H h) u =
      ((Complex.exp ((π:ℂ)*Complex.I*u*h) - 1) / ((π:ℂ)*Complex.I*u)) *
        spectrum D u := by
  have hprod : Integrable (Function.uncurry fun t x : ℝ =>
      Complex.exp (-(π:ℂ)*Complex.I*u*x) * D (t+x))
      ((volume.restrict (Ioc (0 : ℝ) h)).prod volume) := by
    exact (shifted_integrable hi h).bdd_mul
      (f := fun p : ℝ × ℝ => Complex.exp (-(π:ℂ)*Complex.I*u*p.2))
      (by fun_prop) (ae_of_all _ fun p => (phase_norm u p.2).le)
  have hne : (π:ℂ)*Complex.I*u ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hu)
  rw [spectrum]
  simp_rw [increment_eq hft hh, ← integral_const_mul]
  rw [← integral_integral_swap hprod]
  simp_rw [shifted_spectrum]
  rw [← intervalIntegral.integral_of_le hh, intervalIntegral.integral_mul_const,
    integral_exp_mul_complex hne, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

end GridStability.Recover
