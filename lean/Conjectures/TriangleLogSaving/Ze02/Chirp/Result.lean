import Conjectures.TriangleLogSaving.Ze02.Chirp.Pulse
import Conjectures.TriangleLogSaving.Ze02.Chirp.Derivative

noncomputable section
open MeasureTheory
open scoped Real
namespace GridStability
open Chirp

theorem chirp_bounds : ∀ C : ℝ, 0 < C → ∃ B : ℝ, 0 < B ∧
    ∀ W, envelope W C → Arch (profile W) B := by
  intro C hC
  have hc := cost_pos hC
  refine ⟨2 * cost C, by positivity, ?_⟩
  intro W hw
  obtain ⟨h, g⟩ := step_data hw
  have bound {V : ℝ → ℝ} (hv : Control V C) {x : ℝ} (hx : x ≠ 0) :
      ‖profile V x‖ ≤ 2 * cost C * |x| ^ ((1:ℝ)/4) :=
    (profile_bound hC hv hx).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  refine ⟨profile_cont hC h.base, profile_zero W, profile_refl W,
    fun _ hx => (profile_deriv hC h hx).differentiableAt,
    fun _ hx => (profile_second hC h g hx).differentiableAt, ?_, ?_, fun _ hx => bound h.base hx⟩
  · intro x hx
    rw [(profile_deriv hC h hx).deriv, norm_div, Complex.norm_real, Real.norm_eq_abs,
      show -(3:ℝ)/4 = 1/4 - 1 by norm_num, Real.rpow_sub_one (abs_ne_zero.mpr hx),
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (bound g.base hx) (abs_nonneg _)
  · intro x hx
    rw [(profile_second hC h g hx).deriv, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      show -(7:ℝ)/4 = 1/4 - ((2:ℕ):ℝ) by norm_num, Real.rpow_sub (abs_pos.mpr hx),
      Real.rpow_natCast, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [mul_assoc, two_mul]
    exact add_le_add (profile_bound hC g.next hx) (profile_bound hC g.base hx)

end GridStability
