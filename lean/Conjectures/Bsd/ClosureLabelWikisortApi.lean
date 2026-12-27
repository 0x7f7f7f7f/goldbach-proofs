import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem dl_wikisort {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 6 ≤ b / 6 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 6 * a ≤ a + 5 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem dl_values :
    (176 : ℝ) * 3 = 528 ∧ (528 : ℝ) / 176 = 3 ∧ (528 : ℝ) - 3 = 525 ∧ (3 : ℝ) ≤ 528 := by
  norm_num
private theorem dl_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 170 * (a + b) = 170 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem dl_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1009 * x) / w = 1009 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelWikisortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 6 ≤ b / 6 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 6 * a ≤ a + 5 * b) ∧ ((176 : ℝ) * 3 = 528 ∧ (528 : ℝ) / 176 = 3 ∧ (528 : ℝ) - 3 = 525 ∧ (3 : ℝ) ≤ 528) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 170 * (a + b) = 170 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1009 * x) / w = 1009 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @dl_wikisort a b ha hab
  · exact dl_values
  · intro a b n ha hb h; exact @dl_split a b n ha hb h
  · intro x w hw; exact @dl_scale x w hw
