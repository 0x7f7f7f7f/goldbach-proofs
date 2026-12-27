import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem cm_patience {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 3 ≤ b / 3 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 3 * a ≤ a + 2 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem cm_values :
    (158 : ℝ) * 3 = 474 ∧ (474 : ℝ) / 158 = 3 ∧ (474 : ℝ) - 3 = 471 ∧ (3 : ℝ) ≤ 474 := by
  norm_num
private theorem cm_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 152 * (a + b) = 152 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem cm_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (877 * x) / w = 877 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelPatienceSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 3 ≤ b / 3 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 3 * a ≤ a + 2 * b) ∧ ((158 : ℝ) * 3 = 474 ∧ (474 : ℝ) / 158 = 3 ∧ (474 : ℝ) - 3 = 471 ∧ (3 : ℝ) ≤ 474) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 152 * (a + b) = 152 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (877 * x) / w = 877 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @cm_patience a b ha hab
  · exact cm_values
  · intro a b n ha hb h; exact @cm_split a b n ha hb h
  · intro x w hw; exact @cm_scale x w hw
