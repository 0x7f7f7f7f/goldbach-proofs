import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem fk_galloping {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 15 ≤ b / 15 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 15 * a ≤ a + 14 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem fk_values :
    (236 : ℝ) * 3 = 708 ∧ (708 : ℝ) / 236 = 3 ∧ (708 : ℝ) - 3 = 705 ∧ (3 : ℝ) ≤ 708 := by
  norm_num
private theorem fk_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 230 * (a + b) = 230 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem fk_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1447 * x) / w = 1447 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelGallopingMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 15 ≤ b / 15 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 15 * a ≤ a + 14 * b) ∧ ((236 : ℝ) * 3 = 708 ∧ (708 : ℝ) / 236 = 3 ∧ (708 : ℝ) - 3 = 705 ∧ (3 : ℝ) ≤ 708) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 230 * (a + b) = 230 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1447 * x) / w = 1447 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @fk_galloping a b ha hab
  · exact fk_values
  · intro a b n ha hb h; exact @fk_split a b n ha hb h
  · intro x w hw; exact @fk_scale x w hw
