import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem av_fortune {u v : ℝ} :
    (u + v) * (u - v) = u * u - v * v ∧ (u + v) - (u - v) = 2 * v ∧ 0 ≤ (u + v) * (u + v) ∧ (u - v) + (v - u) = 0 := by
  refine ⟨by ring, by ring, mul_self_nonneg _, by ring⟩

private theorem av_values :
    (121 : ℝ) * 4 = 484 ∧ (484 : ℝ) / 121 = 4 ∧ (484 : ℝ) - 4 = 480 ∧ (4 : ℝ) ≤ 484 := by
  norm_num
private theorem av_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 115 * (a + b) = 115 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem av_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (619 * x) / w = 619 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelFortuneSweepApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {u v : ℝ}, (u + v) * (u - v) = u * u - v * v ∧ (u + v) - (u - v) = 2 * v ∧ 0 ≤ (u + v) * (u + v) ∧ (u - v) + (v - u) = 0) ∧ ((121 : ℝ) * 4 = 484 ∧ (484 : ℝ) / 121 = 4 ∧ (484 : ℝ) - 4 = 480 ∧ (4 : ℝ) ≤ 484) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 115 * (a + b) = 115 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (619 * x) / w = 619 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v; exact @av_fortune u v
  · exact av_values
  · intro a b n ha hb h; exact @av_split a b n ha hb h
  · intro x w hw; exact @av_scale x w hw
