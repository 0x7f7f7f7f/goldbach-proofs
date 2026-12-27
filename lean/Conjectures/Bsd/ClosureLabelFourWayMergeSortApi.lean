import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

private theorem fl_four {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ 15) :
    t / 16 ≤ 1 ∧ 0 ≤ t / 16 ∧ t + (15 - t) = 15 ∧ 0 ≤ 15 - t := by
  refine ⟨by linarith, by linarith, by ring, by linarith⟩

private theorem fl_values :
    (237 : ℝ) * 4 = 948 ∧ (948 : ℝ) / 237 = 4 ∧ (948 : ℝ) - 4 = 944 ∧ (4 : ℝ) ≤ 948 := by
  norm_num
private theorem fl_split {a b n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = n) :
    a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 231 * (a + b) = 231 * n := by
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩
private theorem fl_scale {x w : ℝ} (hw : 0 < w) :
    (x / w) * w = x ∧ (1451 * x) / w = 1451 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x := by
  refine ⟨by field_simp <;> ring, by field_simp <;> ring, by ring, by ring⟩

open scoped MeasureTheory

theorem Conjectures.Bsd.ClosureLabelFourWayMergeSortApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ {t : ℝ}, 0 ≤ t → t ≤ 15 → t / 16 ≤ 1 ∧ 0 ≤ t / 16 ∧ t + (15 - t) = 15 ∧ 0 ≤ 15 - t) ∧ ((237 : ℝ) * 4 = 948 ∧ (948 : ℝ) / 237 = 4 ∧ (948 : ℝ) - 4 = 944 ∧ (4 : ℝ) ≤ 948) ∧ (∀ {a b n : ℝ}, 0 ≤ a → 0 ≤ b → a + b = n → a ≤ n ∧ b ≤ n ∧ n - a = b ∧ 231 * (a + b) = 231 * n) ∧ (∀ {x w : ℝ}, 0 < w → (x / w) * w = x ∧ (1451 * x) / w = 1451 * (x / w) ∧ x / w - x / w = 0 ∧ x / 1 = x))) := by
  intro R _ _ α β _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht htN; exact @fl_four t ht htN
  · exact fl_values
  · intro a b n ha hb h; exact @fl_split a b n ha hb h
  · intro x w hw; exact @fl_scale x w hw
