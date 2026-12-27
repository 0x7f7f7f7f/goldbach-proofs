import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem el_spaghetti {t : ℝ} (ht : 0 ≤ t) (ht8 : t ≤ 8) :
    t / 8 ≤ 1 ∧ 0 ≤ t / 8 ∧ t + (8 - t) = 8 ∧ 0 ≤ 8 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem el_values :
    (195 : ℝ) * 4 = 780 ∧ (780 : ℝ) / 195 = 4 ∧ (780 : ℝ) - 4 = 776 ∧ (4 : ℝ) ≤ 780 := by
  norm_num
private theorem el_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 189 * (a + b) = 189 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem el_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1123 * x) / w = 1123 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelSpaghettiSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 8 → t / 8 ≤ 1 ∧ 0 ≤ t / 8 ∧ t + (8 - t) = 8 ∧ 0 ≤ 8 - t) ∧ ((195 : ℝ) * 4 = 780 ∧ (780 : ℝ) / 195 = 4 ∧ (780 : ℝ) - 4 = 776 ∧ (4 : ℝ) ≤ 780) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 189 * (a + b) = 189 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1123 * x) / w = 1123 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht ht8; exact @el_spaghetti t ht ht8
  · exact el_values
  · intro a b n ha hb h; exact @el_split a b n ha hb h
  · intro x w hw; exact @el_scale x w hw
