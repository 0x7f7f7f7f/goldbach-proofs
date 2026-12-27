import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem cm_pdqsort {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 5 ≤ b / 5 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 5 * a ≤ a + 4 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem cm_values :
    (170 : ℝ) * 3 = 510 ∧ (510 : ℝ) / 170 = 3 ∧ (510 : ℝ) - 3 = 507 ∧ (3 : ℝ) ≤ 510 := by
  norm_num
private theorem cm_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 164 * (a + b) = 164 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem cm_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (967 * x) / w = 967 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelPdqsortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 5 ≤ b / 5 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 5 * a ≤ a + 4 * b) ∧ ((170 : ℝ) * 3 = 510 ∧ (510 : ℝ) / 170 = 3 ∧ (510 : ℝ) - 3 = 507 ∧ (3 : ℝ) ≤ 510) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 164 * (a + b) = 164 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (967 * x) / w = 967 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @cm_pdqsort a b ha hab
  · exact cm_values
  · intro a b n ha hb h; exact @cm_split a b n ha hb h
  · intro x w hw; exact @cm_scale x w hw
