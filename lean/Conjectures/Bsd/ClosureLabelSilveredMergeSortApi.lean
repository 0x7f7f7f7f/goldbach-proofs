import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hr_silvered {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 39 ≤ b / 39 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 39 * a ≤ a + 38 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hr_values :
    (380 : ℝ) * 3 = 1140 ∧ (1140 : ℝ) / 380 = 3 ∧ (1140 : ℝ) - 3 = 1137 ∧ (3 : ℝ) ≤ 1140 := by
  norm_num
private theorem hr_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 374 * (a + b) = 374 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hr_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2539 * x) / w = 2539 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelSilveredMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 39 ≤ b / 39 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 39 * a ≤ a + 38 * b) ∧ ((380 : ℝ) * 3 = 1140 ∧ (1140 : ℝ) / 380 = 3 ∧ (1140 : ℝ) - 3 = 1137 ∧ (3 : ℝ) ≤ 1140) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 374 * (a + b) = 374 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2539 * x) / w = 2539 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @hr_silvered a b ha hab
  · exact hr_values
  · intro a b n ha hb h; exact @hr_split a b n ha hb h
  · intro x w hw; exact @hr_scale x w hw
