import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem av_interior {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    t * t ≤ t ∧ 0 ≤ t * (1 - t) ∧ t + (1 - t) = 1 ∧ t / 2 ≤ 1 / 2 := by
  refine ⟨by nlinarith [mul_nonneg ht (sub_nonneg.mpr ht1)], mul_nonneg ht (by linarith), by ring, by linarith⟩

private theorem av_values :
    (127 : ℝ) * 4 = 508 ∧ (508 : ℝ) / 127 = 4 ∧ (508 : ℝ) - 4 = 504 ∧ (4 : ℝ) ≤ 508 := by
  norm_num
private theorem av_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 121 * (a + b) = 121 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem av_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (659 * x) / w = 659 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelInteriorPointApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → t * t ≤ t ∧ 0 ≤ t * (1 - t) ∧ t + (1 - t) = 1 ∧ t / 2 ≤ 1 / 2) ∧ ((127 : ℝ) * 4 = 508 ∧ (508 : ℝ) / 127 = 4 ∧ (508 : ℝ) - 4 = 504 ∧ (4 : ℝ) ≤ 508) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 121 * (a + b) = 121 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (659 * x) / w = 659 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht ht1; exact @av_interior t ht ht1
  · exact av_values
  · intro a b n ha hb h; exact @av_split a b n ha hb h
  · intro x w hw; exact @av_scale x w hw
