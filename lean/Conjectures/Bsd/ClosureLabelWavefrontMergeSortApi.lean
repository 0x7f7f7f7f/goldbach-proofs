import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem gq_wavefront {d : ℝ} (hd : 0 ≤ d) (hdM : d ≤ 39) :
    d / 40 ≤ 1 ∧ 0 ≤ d / 40 ∧ d ≤ 40 ∧ 0 ≤ 39 - d := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem gq_values :
    (258 : ℝ) * 3 = 774 ∧ (774 : ℝ) / 258 = 3 ∧ (774 : ℝ) - 3 = 771 ∧ (3 : ℝ) ≤ 774 := by
  norm_num
private theorem gq_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 252 * (a + b) = 252 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem gq_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1597 * x) / w = 1597 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelWavefrontMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 39 → d / 40 ≤ 1 ∧ 0 ≤ d / 40 ∧ d ≤ 40 ∧ 0 ≤ 39 - d) ∧ ((258 : ℝ) * 3 = 774 ∧ (774 : ℝ) / 258 = 3 ∧ (774 : ℝ) - 3 = 771 ∧ (3 : ℝ) ≤ 774) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 252 * (a + b) = 252 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1597 * x) / w = 1597 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hdM; exact @gq_wavefront d hd hdM
  · exact gq_values
  · intro a b n ha hb h; exact @gq_split a b n ha hb h
  · intro x w hw; exact @gq_scale x w hw
