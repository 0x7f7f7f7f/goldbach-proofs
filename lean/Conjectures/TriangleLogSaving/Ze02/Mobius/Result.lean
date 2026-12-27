import Conjectures.TriangleLogSaving.Ze02.Mobius.Zeta
import Conjectures.TriangleLogSaving.Ze02.Mobius.Sample
import Conjectures.TriangleLogSaving.Ze02.Mobius.Reverse
import Conjectures.TriangleLogSaving.Ze02.Mobius.Transform

noncomputable section
open MeasureTheory ZetaWindow HalfLog
namespace GridStability
open Mobius

theorem arithmetic_reduction : ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ), ker f → bounded f →
    ∃ W : ℝ → ℝ, envelope W C ∧
    (∀ s : ℂ, line s → Integrable (weight W s) ∧
      trans f s = riemannZeta s * (∫ r : ℝ, weight W s r)) ∧
    (∀ δ : ℝ, 0 < δ → samples f δ → ∀ n : ℕ, 1 ≤ n →
      |W (node n)| ≤ C * δ ^ ((1:ℝ)/4)) ∧
    (∀ E : ℝ, 0 < E → (∀ r : ℝ, 0 ≤ r → Real.exp (r/2) * |W r| ≤ E) →
      (∫ x : ℝ, |f x|) ≤ C * Real.sqrt E) := by
  let K := 8/3 * cost (5/4) * Real.sqrt (cost (3/2))
  let C := max (max 1 (cost (3/2))) (max (cost (5/4)) K)
  have hc : 0 < C := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hd : cost (3/2) ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hs : cost (5/4) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hk : K ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hc, fun f hf hb => ?_⟩
  have hw := series_envelope hf hb
  refine ⟨W f, ⟨hw.1, ?_⟩, fun s h => ⟨series_weight_integrable hf hb h,
    series_transform hf hb h⟩, ?_, ?_⟩
  · exact fun j hj r => (hw.2 j hj r).trans
      (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le)
  · exact fun δ hδ h n hn => (series_samples hb hδ h hn).trans
      (mul_le_mul_of_nonneg_right hs (by positivity))
  · exact fun E hE he => (integral_recovery hf hb hw hE he).trans
      (mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg _))

end GridStability

