import Conjectures.TriangleLogSaving.Ze02.Fold.Terms

noncomputable section
open MeasureTheory Set

namespace GridStability

/-- Compare any retained sum with the full periodization, charging only
the positive tail for the difference. -/
private theorem retained_norm {D : ℝ → ℂ} (hi : Integrable D)
    (he : ∀ x : ℝ, D (-x) = -star (D x)) {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℂ}
    (hf : ∀ x ∈ Ioo (0:ℝ) 1, Fold.retained D L x = f x) :
    (∫ x in Icc (0:ℝ) 1, ‖f x‖) ≤ (∫ x in Icc (0:ℝ) 1, ‖wrap D x‖) +
      (∫ x in Ioi L, ‖D x‖) := by
  have hD := wrap_int hi
  have hE := wrap_int (Fold.outside_integrable hi L)
  calc
    _ = ∫ x in Icc (0:ℝ) 1, ‖wrap D x - wrap (Fold.outside D L) x‖ := by
      apply integral_congr_ae
      filter_upwards [Fold.retained_ae hi hf] with x hx
      exact congrArg norm hx
    _ ≤ ∫ x in Icc (0:ℝ) 1, ‖wrap D x‖ + ‖wrap (Fold.outside D L) x‖ :=
      integral_mono (hD.sub hE).norm (hD.norm.add hE.norm) (fun x => norm_sub_le _ _)
    _ ≤ _ := by
      rw [integral_add hD.norm hE.norm]
      exact add_le_add_right (Fold.outside_bound hi he hL) _

/-- The two cutoffs retain respectively the central sample and the pair
of adjacent samples. -/
theorem folding {D : ℝ → ℂ} (hi : Integrable D) (he : ∀ x : ℝ, D (-x) = -star (D x)) :
    (∫ x in Icc (0:ℝ) 1, ‖D x‖) ≤ (∫ x in Icc (0:ℝ) 1, ‖wrap D x‖) +
        (∫ x in Ioi (1:ℝ), ‖D x‖) ∧
    ‖∫ x in Icc (0:ℝ) 1, (D x + D (x-2))‖ ≤ (∫ x in Icc (0:ℝ) 1, ‖wrap D x‖) +
        (∫ x in Ioi (2:ℝ), ‖D x‖) := by
  refine ⟨retained_norm hi he zero_le_one (fun _ hx => Fold.one_term D hx), ?_⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  exact retained_norm hi he (by norm_num : (0:ℝ) ≤ 2) (fun _ hx => Fold.two_terms D hx)

end GridStability
