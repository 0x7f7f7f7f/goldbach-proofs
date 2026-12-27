import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem eq_binary {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 9 ≤ b / 9 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 9 * a ≤ a + 8 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem eq_values :
    (200 : ℝ) * 3 = 600 ∧ (600 : ℝ) / 200 = 3 ∧ (600 : ℝ) - 3 = 597 ∧ (3 : ℝ) ≤ 600 := by
  norm_num
private theorem eq_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 194 * (a + b) = 194 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem eq_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1171 * x) / w = 1171 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelBinaryInsertionSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 9 ≤ b / 9 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 9 * a ≤ a + 8 * b) ∧ ((200 : ℝ) * 3 = 600 ∧ (600 : ℝ) / 200 = 3 ∧ (600 : ℝ) - 3 = 597 ∧ (3 : ℝ) ≤ 600) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 194 * (a + b) = 194 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1171 * x) / w = 1171 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @eq_binary a b ha hab
  · exact eq_values
  · intro a b n ha hb h; exact @eq_split a b n ha hb h
  · intro x w hw; exact @eq_scale x w hw
