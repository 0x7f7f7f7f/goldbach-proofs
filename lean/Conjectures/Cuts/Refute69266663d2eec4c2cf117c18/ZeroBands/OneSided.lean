import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.ZeroBands.Windows
import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.ZeroBands.Ordinates
import Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper

/- Montgomery's bound reaches the center of the band. A unit interval
beyond the center can be included by positivity of the Poisson weight. -/

namespace ZeroWindows
open AM110Seed
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper
open MeasureTheory Filter
noncomputable section

lemma error_terms {T H u : ℝ} (hT : 4 ≤ T) (hH : T ≤ H) (hH' : H ≤ 2*T)
    (hu : Real.log T / 2 ≤ u) (hu' : u ≤ Real.log T) :
    H*u + H * Real.log (H+3)^2 / Real.exp u + Real.log (H+3)^2 ≤
      22 * T * Real.log T := by
  have hp : 0 < T := by linarith
  have hl := Real.log_pos (by linarith : 1 < T)
  have he : Real.log T ≤ 2 * Real.exp u := by linarith [Real.add_one_le_exp u]
  have hs : Real.log (H+3) ≤ 2*Real.log T := by
    rw [two_mul,← Real.log_mul hp.ne' hp.ne']
    exact Real.log_le_log (by linarith) (by nlinarith)
  have hsq : Real.log (H+3)^2 ≤ 4*Real.log T^2 := by
    nlinarith [Real.log_nonneg (by linarith : 1 ≤ H+3)]
  have h₁ := mul_le_mul hH' hu' (by linarith) (by positivity)
  have h₂ : H * Real.log (H+3)^2 / Real.exp u ≤ 16*T*Real.log T := by
    rw [div_le_iff₀ (Real.exp_pos u)]
    calc
      _ ≤ 2*T * (4*Real.log T^2) := mul_le_mul hH' hsq (sq_nonneg _) (by positivity)
      _ = (8*T*Real.log T) * Real.log T := by ring
      _ ≤ (8*T*Real.log T) * (2*Real.exp u) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  have h₃ := mul_le_mul_of_nonneg_right (Real.log_le_self hp.le) hl.le
  nlinarith only [h₁,h₂,h₃,hsq]

theorem left_poisson (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop, ∀ u ∈ Set.Icc (Real.log T/2) (Real.log T),
      poisson (band hRH T) u ≤ C*T*Real.log T := by
  obtain ⟨C,hc,h⟩ := montgomery_F_upper_general hRH
  refine ⟨88*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 4, Real.tendsto_log_atTop.eventually_ge_atTop 4]
    with T hT hl
  intro u hu
  have hp : 0 < T := by linarith
  have h1 : 2 ≤ Real.exp u := by linarith [Real.add_one_le_exp u,hu.1]
  have h2 : Real.exp u ≤ T := (Real.exp_le_exp.mpr hu.2).trans (Real.exp_log hp).le
  have hlim (H : ℝ) (hh : T ≤ H) (hh' : H ≤ 2*T) :
      poisson (positiveOrdinates hRH H) u ≤ C * (22*T*Real.log T) := by
    have hm := h (Real.exp u) H h1 (h2.trans hh) _ (positiveOrdinates_spec hRH H)
    rw [Real.log_exp] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left (error_terms hT hh hh' hu.1 hu.2) hc.le)
  refine (band_poisson hRH hp.le u).trans ?_
  linarith only [hlim T le_rfl (by linarith),hlim (2*T) (by linarith) le_rfl]

theorem left_window (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
      ∀ s : ℝ, 1 ≤ s → s ≤ Real.log T / 4 →
      window (band hRH T) (Real.log T - s) (Real.log T + 1) ≤ C * scale T * s := by
  obtain ⟨C,hc,h⟩ := left_poisson hRH
  refine ⟨12*Real.pi*Real.exp 2*C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with T ht hp
  intro s hs hu
  have hl := Real.log_pos hp
  have h0 : 0 < T := by linarith
  have hsub : ∀ u ∈ Set.Icc (Real.log T - 2*s) (Real.log T),
      poisson (band hRH T) u ≤ C*T*Real.log T :=
    fun u h => ht u ⟨by linarith [h.1],h.2⟩
  refine (window_interval _ hs (by positivity) hsub).trans ?_
  unfold scale
  have := Real.pi_pos
  exact le_of_eq (by field_simp; ring)

end
end ZeroWindows
