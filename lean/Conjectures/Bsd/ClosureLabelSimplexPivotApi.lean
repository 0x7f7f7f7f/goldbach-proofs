import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem au_simplex {a b : ℝ} (hb : 0 < b) (hab : a ≤ b) :
    a / b ≤ 1 ∧ (a / b) * b = a ∧ b - a ≥ 0 ∧ a / b - a / b = 0 := by
  refine ⟨by rw [div_le_one hb]; exact hab, by field_simp, by linarith, by ring⟩

private theorem au_values :
    (126 : ℝ) * 3 = 378 ∧ (378 : ℝ) / 126 = 3 ∧ (378 : ℝ) - 3 = 375 ∧ (3 : ℝ) ≤ 378 := by
  norm_num
private theorem au_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 120 * (a + b) = 120 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem au_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (653 * x) / w = 653 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelSimplexPivotApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 < b → a ≤ b → a / b ≤ 1 ∧ (a / b) * b = a ∧ b - a ≥ 0 ∧ a / b - a / b = 0) ∧ ((126 : ℝ) * 3 = 378 ∧ (378 : ℝ) / 126 = 3 ∧ (378 : ℝ) - 3 = 375 ∧ (3 : ℝ) ≤ 378) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 120 * (a + b) = 120 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (653 * x) / w = 653 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hb hab; exact @au_simplex a b hb hab
  · exact au_values
  · intro a b n ha hb h; exact @au_split a b n ha hb h
  · intro x w hw; exact @au_scale x w hw
