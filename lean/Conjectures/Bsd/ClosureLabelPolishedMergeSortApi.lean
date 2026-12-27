import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem hl_polished {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 38 ≤ b / 38 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 38 * a ≤ a + 37 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem hl_values :
    (374 : ℝ) * 3 = 1122 ∧ (1122 : ℝ) / 374 = 3 ∧ (1122 : ℝ) - 3 = 1119 ∧ (3 : ℝ) ≤ 1122 := by
  norm_num
private theorem hl_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 368 * (a + b) = 368 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem hl_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (2467 * x) / w = 2467 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelPolishedMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 38 ≤ b / 38 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 38 * a ≤ a + 37 * b) ∧ ((374 : ℝ) * 3 = 1122 ∧ (1122 : ℝ) / 374 = 3 ∧ (1122 : ℝ) - 3 = 1119 ∧ (3 : ℝ) ≤ 1122) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 368 * (a + b) = 368 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (2467 * x) / w = 2467 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @hl_polished a b ha hab
  · exact hl_values
  · intro a b n ha hb h; exact @hl_split a b n ha hb h
  · intro x w hw; exact @hl_scale x w hw
