import Conjectures.TriangleLogSaving.Ze02.Recover.Inversion

noncomputable section
open MeasureTheory
open scoped Real
namespace GridStability

open Recover

/- A half-period step keeps the multiplier nonzero on either half-axis. -/
private lemma half_period {u : ℝ} (hu : u ≠ 0) :
    ∃ h : ℝ, 0 ≤ h ∧ Complex.exp ((π:ℂ)*Complex.I*u*h) = -1 := by
  have hne := Complex.ofReal_ne_zero.mpr hu
  rcases lt_or_gt_of_ne hu with hn | hp
  · refine ⟨-u⁻¹, neg_nonneg.mpr (inv_nonpos.mpr hn.le), ?_⟩
    rw [Complex.ofReal_neg, Complex.ofReal_inv, mul_neg, mul_inv_cancel_right₀ hne,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  · refine ⟨u⁻¹, inv_nonneg.mpr hp.le, ?_⟩
    rw [Complex.ofReal_inv, mul_inv_cancel_right₀ hne, Complex.exp_pi_mul_I]

private lemma step_ne_zero {u : ℝ} (hu : u ≠ 0) :
    ((-1:ℂ) - 1) / ((π:ℂ)*Complex.I*u) ≠ 0 := by
  exact div_ne_zero (by norm_num)
    (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hu))

theorem read_spectrum {W : ℝ → ℝ} (hw : Continuous W)
    (hs : ∀ x : ℝ, Integrable (signal W x))
    (hi : Integrable (deriv (profile W)))
    (hft : ∀ a b : ℝ, (∫ x in a..b, deriv (profile W) x) = profile W b - profile W a) :
    (∀ u : ℝ, u < 0 → spectrum (deriv (profile W)) u = 0) ∧
    (∀ r : ℝ, spectrum (deriv (profile W)) (Real.exp (2*r)) =
       (π:ℂ)*Complex.I*Real.exp (r/2) * W r) := by
  constructor
  · intro u hu
    obtain ⟨h, hh, he⟩ := half_period hu.ne
    have heq := invert_increment hw hs hi hft hh hu.ne
    rw [he, density_neg _ hu] at heq
    exact (mul_eq_zero.mp heq).resolve_left (step_ne_zero hu.ne)
  · intro r
    have hu := (Real.exp_pos (2*r)).ne'
    obtain ⟨h, hh, he⟩ := half_period hu
    have heq := invert_increment hw hs hi hft hh hu
    rw [he, density_exp, signal,
      show (π:ℂ)*Complex.I*h*Real.exp (2*r) = π*Complex.I*Real.exp (2*r)*h by ring,
      he] at heq
    apply mul_left_cancel₀ (step_ne_zero hu)
    rw [heq]
    have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hx := Complex.ofReal_ne_zero.mpr hu
    field_simp

end GridStability
