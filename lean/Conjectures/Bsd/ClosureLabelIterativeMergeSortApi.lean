import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem eh_iterative {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 13 ≤ b / 13 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 13 * a ≤ a + 12 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem eh_values :
    (224 : ℝ) * 3 = 672 ∧ (672 : ℝ) / 224 = 3 ∧ (672 : ℝ) - 3 = 669 ∧ (3 : ℝ) ≤ 672 := by
  norm_num
private theorem eh_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 218 * (a + b) = 218 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem eh_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1327 * x) / w = 1327 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelIterativeMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 13 ≤ b / 13 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 13 * a ≤ a + 12 * b) ∧ ((224 : ℝ) * 3 = 672 ∧ (672 : ℝ) / 224 = 3 ∧ (672 : ℝ) - 3 = 669 ∧ (3 : ℝ) ≤ 672) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 218 * (a + b) = 218 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1327 * x) / w = 1327 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @eh_iterative a b ha hab
  · exact eh_values
  · intro a b n ha hb h; exact @eh_split a b n ha hb h
  · intro x w hw; exact @eh_scale x w hw
