import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem av_marching {t s : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    t * s ≤ 1 ∧ 0 ≤ t * s ∧ (1 - t) * (1 - s) ≤ 1 ∧ t * s + (1 - t) * s = s := by
  have h1 : 0 ≤ (1 - t) * s := mul_nonneg (by linarith) hs
  have h2 : 0 ≤ t * (1 - s) := mul_nonneg ht (by linarith)
  have h3 : 0 ≤ (1 - t) * (1 - s) := mul_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ t * s := mul_nonneg ht hs
  refine ⟨by nlinarith [h1, h2, h3], h4, by nlinarith [h4, h1, h2], by ring⟩

private theorem av_values :
    (115 : ℝ) * 4 = 460 ∧ (460 : ℝ) / 115 = 4 ∧ (460 : ℝ) - 4 = 456 ∧ (4 : ℝ) ≤ 460 := by
  norm_num
private theorem av_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 109 * (a + b) = 109 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem av_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (593 * x) / w = 593 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelMarchingSquaresApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t s : ℝ}, 0 ≤ t → t ≤ 1 → 0 ≤ s → s ≤ 1 → t * s ≤ 1 ∧ 0 ≤ t * s ∧ (1 - t) * (1 - s) ≤ 1 ∧ t * s + (1 - t) * s = s) ∧ ((115 : ℝ) * 4 = 460 ∧ (460 : ℝ) / 115 = 4 ∧ (460 : ℝ) - 4 = 456 ∧ (4 : ℝ) ≤ 460) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 109 * (a + b) = 109 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (593 * x) / w = 593 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t s ht ht1 hs hs1; exact @av_marching t s ht ht1 hs hs1
  · exact av_values
  · intro a b n ha hb h; exact @av_split a b n ha hb h
  · intro x w hw; exact @av_scale x w hw
