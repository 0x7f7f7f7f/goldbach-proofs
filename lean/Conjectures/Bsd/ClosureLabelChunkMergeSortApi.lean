import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem en_chunk {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / 14 ≤ b / 14 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 14 * a ≤ a + 13 * b := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem en_values :
    (230 : ℝ) * 3 = 690 ∧ (690 : ℝ) / 230 = 3 ∧ (690 : ℝ) - 3 = 687 ∧ (3 : ℝ) ≤ 690 := by
  norm_num
private theorem en_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 224 * (a + b) = 224 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem en_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1409 * x) / w = 1409 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelChunkMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {a b : ℝ}, 0 ≤ a → a ≤ b → a / 14 ≤ b / 14 ∧ 0 ≤ b - a ∧ a + (b - a) = b ∧ 14 * a ≤ a + 13 * b) ∧ ((230 : ℝ) * 3 = 690 ∧ (690 : ℝ) / 230 = 3 ∧ (690 : ℝ) - 3 = 687 ∧ (3 : ℝ) ≤ 690) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 224 * (a + b) = 224 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1409 * x) / w = 1409 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b ha hab; exact @en_chunk a b ha hab
  · exact en_values
  · intro a b n ha hb h; exact @en_split a b n ha hb h
  · intro x w hw; exact @en_scale x w hw
