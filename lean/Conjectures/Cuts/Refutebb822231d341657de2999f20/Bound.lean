import Conjectures.Cuts.Refutebb822231d341657de2999f20.Quot

noncomputable section
open MeasureTheory GridStability ZetaWindow
namespace OneSide

theorem positivity_trans {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hm : (∫ x : ℝ, f x) = 1) (hi : Integrable (weight f (5/4))) :
    trans f (5/4) ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h
    simp [h] at hm
  have hc : Continuous (weight f (5/4)) := by unfold weight; fun_prop
  have hx' : weight f (5/4) x ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr hx)
  have hp := integral_pos_of_integrable_nonneg_ne_zero hc.norm hi.norm
    (fun _ => norm_nonneg _) (norm_ne_zero_iff.mpr hx')
  have he (t : ℝ) : weight f (5/4) t = (↑‖weight f (5/4) t‖ : ℂ) := by
    have ht : weight f (5/4) t = ↑(Real.exp ((5/4-1/2)*t) * f t) := by
      unfold weight
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
      push_cast
      rfl
    rw [ht, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (hn t))]
  change (∫ t, weight f (5/4) t) ≠ 0
  rw [integral_congr_ae (ae_of_all _ he), integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.mpr hp.ne'

theorem decay_bound {f : ℝ → ℝ} {K a : ℝ} (hk : 0 < K) (ha : 0 < a)
    (hs : ∀ x, x < 0 → f x = 0) (hb : ∀ x, |f x| ≤ K * Real.exp (-a * Real.exp x)) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, |f x| ≤ B * Real.exp (-|x|) := by
  refine ⟨K/a, by positivity, fun x => ?_⟩
  rcases lt_or_ge x 0 with hx | hx
  · rw [hs x hx, abs_zero]
    positivity
  refine (hb x).trans ?_
  rw [abs_of_nonneg hx, neg_mul, Real.exp_neg, Real.exp_neg, ← div_eq_mul_inv,
    ← div_eq_mul_inv, div_div]
  exact div_le_div_of_nonneg_left hk.le (by positivity)
    (by linarith [Real.add_one_le_exp (a * Real.exp x)])

end OneSide
