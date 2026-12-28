import Conjectures.Cuts.Refutebb822231d341657de2999f20.Base
import Conjectures.Cuts.Refutebb822231d341657de2999f20.Line

noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology
namespace OneSide
open GridStability

private theorem axis_kernel {x b : ℝ} (hx : x ≤ b) (r : ℝ) :
    |Real.exp (-(π * Real.exp (2*x) * Real.exp (2*r))) - 1| ≤
      (1 + π * Real.exp (2*b)) * Real.exp r := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity))))]
  have ha : 0 < π * Real.exp (2*b) := by positivity
  rcases le_total r 0 with hr | hr
  · refine le_trans ?_ (mul_le_mul (show π * Real.exp (2*x) ≤ 1 + π * Real.exp (2*b) from
      (mul_le_mul_of_nonneg_left (Real.exp_monotone (by linarith : 2*x ≤ 2*b))
        Real.pi_pos.le).trans (le_add_of_nonneg_left zero_le_one))
      (Real.exp_monotone (by linarith : 2*r ≤ r)) (Real.exp_pos _).le (by positivity))
    linarith [Real.add_one_le_exp (-(π * Real.exp (2*x) * Real.exp (2*r)))]
  · refine le_trans ?_ (one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp hr))
    linarith [Real.exp_pos (-(π * Real.exp (2*x) * Real.exp (2*r)))]

theorem axis_cont {w : ℝ → ℝ} (hw : Continuous w)
    (hi : Integrable (fun r : ℝ => dens w r * Real.exp r)) : Continuous (axis w) := by
  let F : ℝ → ℝ → ℂ := fun x r => ↑(dens w r *
    (Real.exp (-(π * Real.exp (2*x) * Real.exp (2*r))) - 1))
  have h (x : ℝ) : pulse w (Complex.I * ↑(Real.exp (2*x))) = ∫ r : ℝ, F x r := by
    unfold pulse
    apply integral_congr_ae
    refine ae_of_all _ fun r => ?_
    dsimp [F, dens]
    push_cast
    rw [← mul_assoc _ Complex.I, mul_assoc _ Complex.I Complex.I, Complex.I_mul_I]
    ring_nf
  unfold axis
  simp_rw [h]
  refine Continuous.mul (by fun_prop) (continuous_iff_continuousAt.mpr fun x => ?_)
  refine continuousAt_of_dominated (F := F) ?_ ?_
    (hi.norm.const_mul (1 + π * Real.exp (2*(x+1)))) ?_
  · exact Eventually.of_forall fun y => Continuous.aestronglyMeasurable
      (by unfold F dens; fun_prop)
  · filter_upwards [gt_mem_nhds (by linarith : x < x+1)] with y hy
    refine ae_of_all _ fun r => ?_
    simp only [F, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos r)]
    exact (mul_le_mul_of_nonneg_left (axis_kernel (le_of_lt hy) r)
      (abs_nonneg (dens w r))).trans_eq (by ring)
  · exact ae_of_all _ fun r => by unfold F; fun_prop

theorem good_int {g : ℝ → ℝ} (hg : Good g) :
    Integrable (fun r => g r * Real.exp r) := by
  obtain ⟨hc, a, ha, h⟩ := hg
  refine h.mono (by fun_prop) (ae_of_all _ fun r => ?_)
  rw [norm_mul (g r * Real.exp r), Real.norm_of_nonneg (Real.exp_pos _).le]
  exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (by positivity))

end OneSide
