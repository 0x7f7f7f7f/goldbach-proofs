import Conjectures.TriangleLogSaving.Ig04.ShiftMove
import Conjectures.TriangleLogSaving.Ig04.ShiftSum

noncomputable section
namespace Ig04Core
open Mell Shape Weave Complex
open scoped ComplexConjugate

private lemma edge_pair {N : ℕ} (hn : 1 ≤ N) (z : ℂ) :
    edge (Real.log N) z + edge (Real.log N) (conj z) =
      ((2 * (((N : ℂ) ^ z / z).re) : ℝ) : ℂ) := by
  have he : edge (Real.log N) (conj z) = conj (edge (Real.log N) z) := by
    rw [edge, edge, map_div₀, ← Complex.exp_conj, map_mul, conj_ofReal]
  rw [he, Complex.add_conj]
  have hn' : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [edge, Complex.ofReal_log (Nat.cast_nonneg N), ofReal_natCast,
    Complex.cpow_def_of_ne_zero hn', mul_comm z]

theorem shifted {K : ℕ} {a c : ℝ} {z : ℂ} (hK : Weave.Strong K)
    (hs : Weave.sizeW K = scaled (Shape.blockL K))
    (hp : Spectrum (Shape.blockL K) a c z) : ContinuousBound K a c z := by
  have hT := block_pos hK
  have hc : 0 < c := by linarith only [hp.hc]
  have hr : ‖(-1:ℂ)‖ = 1 := by simp
  obtain ⟨B,hB⟩ := integralJ_bound hT hr hc (safe_left hp)
  obtain ⟨D,hD⟩ := integralJ_bound hT (parity_norm false) (right_pos hp)
    (safe_right hp (parity_norm false))
  refine ⟨max 1 (max B D), le_max_left _ _, fun N hn => ?_⟩
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hn'
  have hrpow (b : ℝ) : Real.exp (b * Real.log N) = (N : ℝ) ^ b := by
    rw [Real.rpow_def_of_pos hn0, mul_comm]
  constructor
  · have h := shift_eq hT hp (Real.log_nonneg hn')
    have hw := model_formula hK hs hp hn true
    change (model K N true : ℂ) = integralJ (blockL K) a (Real.log N) (-1) at hw
    rw [← hw, edge_pair hn, ← ofReal_add] at h
    have h' := hB (Real.log N)
    rw [← h, norm_real, Real.norm_eq_abs, hrpow] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right
      ((le_max_left B D).trans (le_max_right _ _)) (by positivity))
  · have h := hD (Real.log N)
    rw [← model_formula hK hs hp hn false, norm_real, Real.norm_eq_abs, hrpow] at h
    exact ((le_abs_self _).trans h).trans (mul_le_mul_of_nonneg_right
      ((le_max_right B D).trans (le_max_right _ _)) (by positivity))

end Ig04Core
