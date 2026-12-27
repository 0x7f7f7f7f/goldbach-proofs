import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem bg_cycle {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ b - a ∧ a + (b - a) = b ∧ a / 2 ≤ b / 2 ∧ 2 * a ≤ a + b := by
  refine ⟨by linarith, by ring, by linarith, by linarith⟩

private theorem bg_values :
    (146 : ℝ) * 3 = 438 ∧ (438 : ℝ) / 146 = 3 ∧ (438 : ℝ) - 3 = 435 ∧ (3 : ℝ) ≤ 438 := by
  norm_num
private theorem bg_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 140 * (a + b) = 140 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem bg_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (797 * x) / w = 797 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelCycleSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → 0 ≤ b - a ∧ a + (b - a) = b ∧ a / 2 ≤ b / 2 ∧ 2 * a ≤ a + b) ∧ ((146 : ℝ) * 3 = 438 ∧ (438 : ℝ) / 146 = 3 ∧ (438 : ℝ) - 3 = 435 ∧ (3 : ℝ) ≤ 438) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 140 * (a + b) = 140 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (797 * x) / w = 797 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @bg_cycle a b ha hab
  · exact bg_values
  · intro a b n ha hb h; exact @bg_split a b n ha hb h
  · intro x w hw; exact @bg_scale x w hw
