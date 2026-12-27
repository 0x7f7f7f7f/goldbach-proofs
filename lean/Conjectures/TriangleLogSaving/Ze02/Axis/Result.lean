import Conjectures.TriangleLogSaving.Ze02.Axis.Convolution
import Conjectures.TriangleLogSaving.Ze02.Axis.Floor

noncomputable section
open MeasureTheory ZetaWindow
open scoped Real
namespace GridStability

open Axis in
theorem axis_transform {W : ℝ → ℝ} (hw : Continuous W)
    {s : ℂ} (hs : line s) (hi : Integrable (weight W s)) :
    Integrable (lap (axis W) s) ∧
    (∫ x : ℝ, lap (axis W) s x) = (∫ r : ℝ, weight W s r) * (Complex.Gammaℝ (1-s) / 2) := by
  have hr : (1-s).re = -(1/4 : ℝ) := by
    rw [Complex.sub_re, Complex.one_re, show s.re = 5/4 from hs]
    norm_num
  have hl : 0 < (1-s).re + 2 := by linarith
  have hn : (1-s).re < 0 := by linarith
  have hp := integrable_product hw hi (integrable_subtracted hl hn)
  have he : lap (axis W) s =
      fun x => ∫ r : ℝ, weight W s r * subtracted (1-s) (r+x) := funext (lap_axis W s)
  rw [he]
  refine ⟨hp.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hp]
  simp_rw [integral_const_mul, integral_add_left_eq_self (subtracted (1-s)),
    integral_subtracted hl hn, integral_mul_const]

theorem gamma_pair :
    (AnalyticOnNhd ℂ (fun s => -(π:ℂ)^2 * Complex.Gammaℝ (s+2) * Complex.Gammaℝ (3-s)) band) ∧
    (∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, |s.re-1/2| ≤ 3/4 →
      ‖-(π:ℂ)^2 * Complex.Gammaℝ (s+2) * Complex.Gammaℝ (3-s)‖ ≤ B) ∧
    (∀ s : ℂ, line s → -(π:ℂ)^2 * Complex.Gammaℝ (s+2) * Complex.Gammaℝ (3-s) * riemannZeta s =
      xi s * (Complex.Gammaℝ (1-s) / 2)) :=
  ⟨Axis.pair_analytic, Axis.pair_bound, Axis.pair_identity⟩

theorem xi_floor (hz : ∃ c : ℝ, 0 < c ∧ ∀ s : ℂ, line s → c ≤ ‖riemannZeta s‖) :
    ∃ A : ℝ, 0 < A ∧ ∀ z : ℂ, line z → Real.exp (-A*(1+z.im^2)) ≤ ‖xi z‖ := by
  obtain ⟨c, hc, h⟩ := hz
  let d := π * (1/4) * ‖Complex.Gammaℝ (13/4)‖ * c
  have hg : 0 < ‖Complex.Gammaℝ (13/4)‖ :=
    norm_pos_iff.mpr (Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num))
  have hd : 0 < d := by unfold d; positivity
  refine ⟨1 + |Real.log d|, by positivity, fun z hz => ?_⟩
  exact le_of_mul_le_mul_left
    ((Axis.absorb_constant hd z.im).trans (Axis.xi_scaled hc hz (h z hz))) (Real.exp_pos _)

end GridStability
