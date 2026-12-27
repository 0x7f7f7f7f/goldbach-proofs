import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem er_inplace {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 8 ≤ b / 8 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 8 * a ≤ a + 7 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem er_values :
    (194 : ℝ) * 3 = 582 ∧ (582 : ℝ) / 194 = 3 ∧ (582 : ℝ) - 3 = 579 ∧ (3 : ℝ) ≤ 582 := by
  norm_num
private theorem er_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 188 * (a + b) = 188 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem er_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1117 * x) / w = 1117 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelInplaceMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 8 ≤ b / 8 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 8 * a ≤ a + 7 * b) ∧ ((194 : ℝ) * 3 = 582 ∧ (582 : ℝ) / 194 = 3 ∧ (582 : ℝ) - 3 = 579 ∧ (3 : ℝ) ≤ 582) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 188 * (a + b) = 188 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1117 * x) / w = 1117 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @er_inplace a b ha hab
  · exact er_values
  · intro a b n ha hb h; exact @er_split a b n ha hb h
  · intro x w hw; exact @er_scale x w hw
