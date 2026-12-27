import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hr_recorded {d : ℝ} (hd : 0 ≤ d) (hdM : d ≤ 69) :
    d / 70 ≤ 1 ∧ 0 ≤ d / 70 ∧ d ≤ 70 ∧ 0 ≤ 69 - d := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem hr_values :
    (348 : ℝ) * 3 = 1044 ∧ (1044 : ℝ) / 348 = 3 ∧ (1044 : ℝ) - 3 = 1041 ∧ (3 : ℝ) ≤ 1044 := by
  norm_num
private theorem hr_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 342 * (a + b) = 342 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hr_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2281 * x) / w = 2281 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelRecordedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 69 → d / 70 ≤ 1 ∧ 0 ≤ d / 70 ∧ d ≤ 70 ∧ 0 ≤ 69 - d) ∧ ((348 : ℝ) * 3 = 1044 ∧ (1044 : ℝ) / 348 = 3 ∧ (1044 : ℝ) - 3 = 1041 ∧ (3 : ℝ) ≤ 1044) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 342 * (a + b) = 342 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2281 * x) / w = 2281 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hdM; exact @hr_recorded d hd hdM
  · exact hr_values
  · intro a b n ha hb h; exact @hr_split a b n ha hb h
  · intro x w hw; exact @hr_scale x w hw
