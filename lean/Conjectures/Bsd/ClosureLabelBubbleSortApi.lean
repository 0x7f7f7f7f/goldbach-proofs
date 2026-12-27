import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem cn_bubble {t : ℝ} (ht : 0 ≤ t) (ht3 : t ≤ 3) :
    t / 3 ≤ 1 ∧ 0 ≤ t / 3 ∧ t + (3 - t) = 3 ∧ 0 ≤ 3 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem cn_values :
    (165 : ℝ) * 4 = 660 ∧ (660 : ℝ) / 165 = 4 ∧ (660 : ℝ) - 4 = 656 ∧ (4 : ℝ) ≤ 660 := by
  norm_num
private theorem cn_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 159 * (a + b) = 159 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem cn_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (929 * x) / w = 929 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelBubbleSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 3 → t / 3 ≤ 1 ∧ 0 ≤ t / 3 ∧ t + (3 - t) = 3 ∧ 0 ≤ 3 - t) ∧ ((165 : ℝ) * 4 = 660 ∧ (660 : ℝ) / 165 = 4 ∧ (660 : ℝ) - 4 = 656 ∧ (4 : ℝ) ≤ 660) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 159 * (a + b) = 159 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (929 * x) / w = 929 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht ht3; exact @cn_bubble t ht ht3
  · exact cn_values
  · intro a b n ha hb h; exact @cn_split a b n ha hb h
  · intro x w hw; exact @cn_scale x w hw
