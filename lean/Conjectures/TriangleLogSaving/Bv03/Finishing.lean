import Conjectures.TriangleLogSaving.Bv03.Synthesis
import Conjectures.TriangleLogSaving.Bv03.Window
import Conjectures.TriangleLogSaving.Bv03.Mass

open Finset
noncomputable section
namespace BG3

theorem weight_sum (k : ℝ → ℝ) (hk : ∀ j : ℕ, ContDiff ℝ j k) (hs : HasCompactSupport k) :
    ∃ L : ℝ, 0 < L ∧ ∀ {r : ℕ} (l : Fin r → ℕ) (m : Fin r → ℝ → ℕ) (A : ℝ),
      (∀ i, 0 < l i) → 1 ≤ A → mass l m A → ∀ (v : ℝ) (U : Finset ℝ),
      (∑ i, ∑ u ∈ U, weight m k v i u) ≤ L * (A * Real.log (T v)) := by
  obtain ⟨B, hB, hw⟩ := window k hk hs
  obtain ⟨K, hK, hsum⟩ := shape_sum
  refine ⟨B*K, by positivity, ?_⟩
  intro r l m A hl hA hm v U
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsum l m A hl hA hm v U) hB.le)
  simp only [mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun u _ => ?_
  unfold weight coeff
  rw [mul_assoc, mul_left_comm B]
  exact mul_le_mul_of_nonneg_left (hw v u) (by positivity)

theorem resolve_bound (k : ℝ → ℝ) (hθ : ∀ w, 0 < theta k w) (d : ℕ) (hd : 0 < d)
    (P : ℝ) (hP : 0 < P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η A v R : ℝ), 0 ≤ η → 1 ≤ A → 0 < R →
      ∀ (m : ℕ) (z : ℂ), ‖z - (m:ℂ)*(win k v v : ℂ)^2‖ ≤
          (P*R) * (A*Real.log (T v)) + 2*d*η →
      ‖z / (win k v v : ℂ)^2 - (m:ℂ)‖ ≤ C * (η + A*Real.log (T v)*R) := by
  have h0 : 0 < theta k 0 / 2 := half_pos (hθ 0)
  refine ⟨(P + 2*d) / (theta k 0 / 2)^2, by positivity, ?_⟩
  intro η A v R hη hA hR m z hz
  have hw : theta k 0 / 2 ≤ win k v v := by
    unfold win
    rw [sub_self]
    linarith [hθ v, hθ (v+v)]
  have hw' := h0.trans_le hw
  have hn : (win k v v : ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hw'.ne')
  have hlog : 0 ≤ Real.log (T v) :=
    Real.log_nonneg (by unfold T; linarith [abs_nonneg v])
  have ha : 0 < A := by linarith
  have hsq := pow_le_pow_left₀ h0.le hw 2
  rw [div_sub' hn, mul_comm _ (m : ℂ), norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hw'.le,
    div_mul_eq_mul_div]
  refine div_le_div₀ (by positivity) ?_ (by positivity) hsq
  refine hz.trans ?_
  linarith [mul_nonneg hP.le hη,
    show 0 ≤ 2 * (d : ℝ) * (A * Real.log (T v) * R) by positivity]

end BG3
