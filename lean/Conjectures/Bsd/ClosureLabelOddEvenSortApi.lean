import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem ar_odd {d : ℝ} (hd : 0 ≤ d) (hd9 : d ≤ 9) :
    d / 10 ≤ 1 ∧ 0 ≤ d / 10 ∧ d ≤ 10 ∧ 0 ≤ 9 - d := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem ar_values :
    (145 : ℝ) * 4 = 580 ∧ (580 : ℝ) / 145 = 4 ∧ (580 : ℝ) - 4 = 576 ∧ (4 : ℝ) ≤ 580 := by
  norm_num
private theorem ar_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 139 * (a + b) = 139 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem ar_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (787 * x) / w = 787 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelOddEvenSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {d : ℝ}, 0 ≤ d → d ≤ 9 → d / 10 ≤ 1 ∧ 0 ≤ d / 10 ∧ d ≤ 10 ∧ 0 ≤ 9 - d) ∧ ((145 : ℝ) * 4 = 580 ∧ (580 : ℝ) / 145 = 4 ∧ (580 : ℝ) - 4 = 576 ∧ (4 : ℝ) ≤ 580) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 139 * (a + b) = 139 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (787 * x) / w = 787 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd hd9; exact @ar_odd d hd hd9
  · exact ar_values
  · intro a b n ha hb h; exact @ar_split a b n ha hb h
  · intro x w hw; exact @ar_scale x w hw
