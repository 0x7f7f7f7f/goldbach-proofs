import Conjectures.TriangleLogSaving.Ze02.Axis.Gaussian

/- Shifting away from the poles gives two factors in a fixed right half-plane. -/
noncomputable section
open Set ZetaWindow
open scoped Real
namespace GridStability
namespace Axis

theorem line_ne_one {s : ℂ} (hs : line s) : s ≠ 1 := by
  apply ne_of_apply_ne Complex.re
  rw [Complex.one_re, show s.re = 5/4 from hs]
  norm_num

theorem xi_shifted {s : ℂ} (hs : line s) :
    xi s = (π : ℂ) * (s-1) * Complex.Gammaℝ (s+2) * riemannZeta s := by
  have hr : 0 < s.re := by rw [show s.re = 5/4 from hs]; norm_num
  have h0 := Complex.ne_zero_of_re_pos hr
  have h1 := sub_ne_zero.mpr (line_ne_one hs).symm
  have hg := Complex.Gammaℝ_ne_zero_of_re_pos hr
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [xi, riemannZeta_def_of_ne_zero h0, completedRiemannZeta_eq, Complex.Gammaℝ_add_two h0]
  field_simp
  ring

theorem pair_identity (s : ℂ) (hs : line s) :
    -(π:ℂ)^2 * Complex.Gammaℝ (s+2) * Complex.Gammaℝ (3-s) * riemannZeta s =
      xi s * (Complex.Gammaℝ (1-s) / 2) := by
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [xi_shifted hs, show 3-s = 1-s+2 by ring,
    Complex.Gammaℝ_add_two (sub_ne_zero.mpr (line_ne_one hs).symm)]
  field_simp
  ring

private theorem gamma_analytic {s : ℂ} (hs : 0 < s.re) : AnalyticAt ℂ Complex.Gammaℝ s := by
  simpa only [inv_inv] using (Complex.differentiable_Gammaℝ_inv.analyticAt s).fun_inv
    (inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos hs))

theorem pair_analytic :
    AnalyticOnNhd ℂ (fun s => -(π:ℂ)^2 * Complex.Gammaℝ (s+2) * Complex.Gammaℝ (3-s)) band := by
  intro s hs
  obtain ⟨hl, hr⟩ := abs_lt.mp (show |s.re-1/2| < 1 from hs)
  have h1 : 0 < (s+2).re := by norm_num; linarith
  have h2 : 0 < (3-s).re := by norm_num; linarith
  have ha : AnalyticAt ℂ (fun z : ℂ => z + 2) s := by fun_prop
  have hb : AnalyticAt ℂ (fun z : ℂ => 3 - z) s := by fun_prop
  have hc : AnalyticAt ℂ (fun _ : ℂ => -(π:ℂ)^2) s := analyticAt_const
  have hga := (gamma_analytic h1).fun_comp (f := fun z : ℂ => z + 2) (x := s) ha
  have hgb := (gamma_analytic h2).fun_comp (f := fun z : ℂ => 3 - z) (x := s) hb
  exact (hc.mul hga).mul hgb

private theorem gamma_uniform :
    ∃ D : ℝ, 0 < D ∧ ∀ z : ℂ, z.re ∈ Icc (1 : ℝ) 4 → ‖Complex.Gammaℝ z‖ ≤ D := by
  have hc : ContinuousOn (fun t : ℝ => Complex.Gammaℝ t) (Icc (1 : ℝ) 4) := by
    intro t ht
    have ht' : 0 < (t : ℂ).re := zero_lt_one.trans_le ht.1
    exact ((gamma_analytic ht').continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max D 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun z hz => ?_⟩
  exact (norm_gamma_le_real (zero_lt_one.trans_le hz.1)).trans
    ((hD z.re hz).trans (le_max_left _ _))

theorem pair_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, |s.re-1/2| ≤ 3/4 →
      ‖-(π:ℂ)^2 * Complex.Gammaℝ (s+2) * Complex.Gammaℝ (3-s)‖ ≤ B := by
  obtain ⟨D, hd, hb⟩ := gamma_uniform
  refine ⟨π^2 * D * D, by positivity, fun s hs => ?_⟩
  obtain ⟨hl, hr⟩ := abs_le.mp hs
  have ha := hb (s+2) (by norm_num; constructor <;> linarith)
  have hc := hb (3-s) (by norm_num; constructor <;> linarith)
  rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_of_nonneg Real.pi_pos.le]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ha (sq_nonneg _)) hc
    (norm_nonneg _) (by positivity)

end Axis
end GridStability
