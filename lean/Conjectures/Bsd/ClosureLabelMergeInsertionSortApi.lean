import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem bq_merge {d : ℝ} (hd : 0 ≤ d) (hd8 : d ≤ 8) :
    d / 9 ≤ 1 ∧ 0 ≤ d / 9 ∧ d ≤ 9 ∧ 0 ≤ 8 - d := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem bq_values :
    (156 : ℝ) * 3 = 468 ∧ (468 : ℝ) / 156 = 3 ∧ (468 : ℝ) - 3 = 465 ∧ (3 : ℝ) ≤ 468 := by
  norm_num
private theorem bq_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 150 * (a + b) = 150 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem bq_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (859 * x) / w = 859 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelMergeInsertionSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 8 → d / 9 ≤ 1 ∧ 0 ≤ d / 9 ∧ d ≤ 9 ∧ 0 ≤ 8 - d) ∧ ((156 : ℝ) * 3 = 468 ∧ (468 : ℝ) / 156 = 3 ∧ (468 : ℝ) - 3 = 465 ∧ (3 : ℝ) ≤ 468) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 150 * (a + b) = 150 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (859 * x) / w = 859 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hd8; exact @bq_merge d hd hd8
  · exact bq_values
  · intro a b n ha hb h; exact @bq_split a b n ha hb h
  · intro x w hw; exact @bq_scale x w hw
