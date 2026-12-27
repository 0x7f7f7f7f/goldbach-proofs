import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem cm_selection {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 4 ≤ b / 4 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 4 * a ≤ a + 3 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem cm_values :
    (164 : ℝ) * 3 = 492 ∧ (492 : ℝ) / 164 = 3 ∧ (492 : ℝ) - 3 = 489 ∧ (3 : ℝ) ≤ 492 := by
  norm_num
private theorem cm_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 158 * (a + b) = 158 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem cm_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (919 * x) / w = 919 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelSelectionSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 4 ≤ b / 4 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 4 * a ≤ a + 3 * b) ∧ ((164 : ℝ) * 3 = 492 ∧ (492 : ℝ) / 164 = 3 ∧ (492 : ℝ) - 3 = 489 ∧ (3 : ℝ) ≤ 492) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 158 * (a + b) = 158 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (919 * x) / w = 919 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @cm_selection a b ha hab
  · exact cm_values
  · intro a b n ha hb h; exact @cm_split a b n ha hb h
  · intro x w hw; exact @cm_scale x w hw
